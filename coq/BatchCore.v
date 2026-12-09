(** BatchCore.v — 批次组装器与重放检查器的形式化核心。

  模型概要：
  - record A：带单调序号 rsn 与负载 rpayload 的记录。
  - batch A：一帧批次（起始号、记录列表、校验和）。
  - machine A：双槽流式组装机。m_cur 为正在组装的当前批（逆序存放，
    长度严格小于容量），m_staged 为已满、等待落盘的暂存批（至多一批）。
    任意时刻驻留记录数 <= 2 * 容量，即两批工作集。
  - 序号不匹配（重复 rsn < next，或跳号 rsn > next）的记录被拒绝，
    机器状态原样返回：有效前缀可恢复，下一批起始号不变。
  - check_batch / replay_stream：逐帧重放检查核，校验容量、起始号、
    序号连续性与校验和。 *)

Require Import Arith Lia List Nat Bool.
Import ListNotations.

Set Implicit Arguments.

(* ========== 数据模型 ========== *)

Record record (A : Type) : Type := mkRecord {
  rsn      : nat;
  rpayload : A
}.
Arguments mkRecord {A} _ _.

Record batch (A : Type) : Type := mkBatch {
  b_start    : nat;
  b_records  : list (record A);
  b_checksum : nat
}.
Arguments mkBatch {A} _ _ _.

(** 校验和：序号求和（与负载无关，可在任意实例 A 上计算）。 *)
Definition checksum {A} (rs : list (record A)) : nat :=
  fold_left (fun acc r => acc + rsn r) rs 0.

(** 从 expected 起，记录序号必须恰为 expected, expected+1, ... *)
Fixpoint valid_from {A} (expected : nat) (rs : list (record A)) : Prop :=
  match rs with
  | []      => True
  | r :: rest => rsn r = expected /\ valid_from (S expected) rest
  end.

(* ========== 单步组装核 ========== *)

Record assembler_state (A : Type) : Type := mkState {
  st_next    : nat;
  st_cap     : nat;
  st_cur_rev : list (record A)   (* 逆序累积，满批时 rev 发出 *)
}.
Arguments mkState {A} _ _ _.

Inductive step_result (A : Type) : Type :=
| Accepted : assembler_state A -> option (batch A) -> step_result A
| Rejected : assembler_state A -> step_result A.
Arguments Accepted {A} _ _.
Arguments Rejected {A} _.

(** 纯单步核：序号等于 st_next 才接受；满容量时发出一批并清空当前槽。
    满批的起始号为该批首记录序号：新的下一序号减去容量。 *)
Definition asm_step {A} (st : assembler_state A) (r : record A) : step_result A :=
  if rsn r =? st_next st then
    let cur' := r :: st_cur_rev st in
    let nxt  := S (st_next st) in
    if length cur' =? st_cap st then
      let rs := rev cur' in
      Accepted (mkState nxt (st_cap st) [])
               (Some (mkBatch (nxt - st_cap st) rs (checksum rs)))
    else
      Accepted (mkState nxt (st_cap st) cur') None
  else
    Rejected st.

(* ========== 双槽流式机器 ========== *)

Record machine (A : Type) : Type := mkMachine {
  m_next   : nat;
  m_cap    : nat;
  m_cur    : list (record A);        (* 逆序，length < m_cap *)
  m_staged : option (batch A)        (* None 或满批 *)
}.
Arguments mkMachine {A} _ _ _ _.

Definition init_machine {A} (cap start : nat) : machine A :=
  mkMachine start cap [] None.

(** 驻留记录数：当前槽 + 暂存槽。 *)
Definition m_size {A} (m : machine A) : nat :=
  length (m_cur m) +
  match m_staged m with Some b => length (b_records b) | None => 0 end.

Inductive mstep_result (A : Type) : Type :=
| MAccepted : machine A -> option (batch A) -> mstep_result A
| MRejected : machine A -> mstep_result A.
Arguments MAccepted {A} _ _.
Arguments MRejected {A} _.

(** 机器一步：
  - 序号不匹配：MRejected，机器原样返回（有效前缀与下一批起始号不变）。
  - 接受但未满：仅增长当前槽。
  - 接受且满批：新批进入暂存槽；若暂存槽原有一批，则该旧批作为
    落盘输出返回（模型中即“写盘后消失”）。 *)
Definition machine_step {A} (m : machine A) (r : record A) : mstep_result A :=
  let st := mkState (m_next m) (m_cap m) (m_cur m) in
  match asm_step st r with
  | Rejected _ => MRejected m
  | Accepted st' ob =>
      let base := mkMachine (st_next st') (m_cap m) (st_cur_rev st') (m_staged m) in
      match ob with
      | None => MAccepted base None
      | Some b =>
          match m_staged m with
          | None =>
              MAccepted (mkMachine (m_next base) (m_cap m) [] (Some b)) None
          | Some old =>
              MAccepted (mkMachine (m_next base) (m_cap m) [] (Some b)) (Some old)
          end
      end
  end.

(** 关闭：暂存批先落盘，当前槽余量打包为最后一帧（可为空）。 *)
Definition machine_close {A} (m : machine A) : machine A * list (batch A) :=
  let rs := rev (m_cur m) in
  let rem :=
    match rs with
    | [] => []
    | _  => [mkBatch (m_next m - length rs) rs (checksum rs)]
    end in
  let staged := match m_staged m with Some b => [b] | None => [] end in
  (mkMachine (m_next m) (m_cap m) [] None, staged ++ rem).

(** 机器不变量。emitted = 已经落盘的记录数；暂存批紧随其后。 *)
Record m_inv {A} (start emitted : nat) (m : machine A) : Prop := {
  mi_cap    : 0 < m_cap m;
  mi_cur    : length (m_cur m) < m_cap m;
  mi_staged :
    match m_staged m with
    | None => True
    | Some b =>
        length (b_records b) = m_cap m /\
        b_start b = start + emitted /\
        b_checksum b = checksum (b_records b)
    end;
  mi_next :
    m_next m = start + emitted + length (m_cur m)
             + match m_staged m with Some _ => m_cap m | None => 0 end;
  mi_order :
    valid_from
      (start + emitted
         + match m_staged m with Some _ => m_cap m | None => 0 end)
      (rev (m_cur m));
  mi_staged_order :
    match m_staged m with
    | None => True
    | Some b => valid_from (b_start b) (b_records b)
    end
}.

(* ========== 重放检查核 ========== *)

(** 逐记录核对序号连续性，成功返回新的期望序号。 *)
Fixpoint check_records {A} (expected : nat) (rs : list (record A)) : option nat :=
  match rs with
  | [] => Some expected
  | r :: rest =>
      if rsn r =? expected then check_records (S expected) rest else None
  end.

Definition size_ok (cap : nat) (is_last : bool) {A} (b : batch A) : bool :=
  (length (b_records b) <=? cap)
  && (if is_last then true else length (b_records b) =? cap).

(** 单帧检查：容量约束、校验和、起始号、帧内序号连续。 *)
Definition check_batch {A} (cap expected : nat) (is_last : bool)
           (b : batch A) : option nat :=
  let rs := b_records b in
  if size_ok cap is_last b && (b_checksum b =? checksum rs) then
    if b_start b =? expected then check_records expected rs
    else None
  else None.

(** 流式重放：对帧序列逐帧检查（驱动程序按完全相同的递归逐帧读盘）。 *)
Fixpoint replay_stream {A} (cap expected : nat) (bs : list (batch A))
  : option (list (record A)) :=
  match bs with
  | [] => Some []
  | b :: rest =>
      let is_last := match rest with [] => true | _ => false end in
      match check_batch cap expected is_last b with
      | None => None
      | Some expected' =>
          match replay_stream cap expected' rest with
          | None => None
          | Some rs => Some (b_records b ++ rs)
          end
      end
  end.

Fixpoint all_but_last_full {A} (cap : nat) (bs : list (batch A)) : Prop :=
  match bs with
  | []       => True
  | b :: rest =>
      match rest with
      | [] => length (b_records b) <= cap
      | _  => length (b_records b) = cap /\ all_but_last_full cap rest
      end
  end.

Fixpoint start_offsets (e : nat) (sizes : list nat) : list nat :=
  match sizes with
  | []         => []
  | n :: rest' => e :: start_offsets (e + n) rest'
  end.

(* ========== 通用引理 ========== *)

Lemma valid_snoc {A} : forall (e : nat) (l : list (record A)) r,
  valid_from e l -> rsn r = e + length l -> valid_from e (l ++ [r]).
Proof.
  intros e l r H Hsn. revert e r H Hsn.
  induction l as [| a l IHl]; intros e r H Hsn; simpl in *.
  - split; [lia|auto].
  - destruct H as [-> Hv]. split; [reflexivity|].
    rewrite Nat.add_succ_r in Hsn.
    apply (IHl (S e) r); auto.
Qed.

Lemma valid_from_app {A} : forall (e : nat) (l1 l2 : list (record A)),
  valid_from e (l1 ++ l2) <->
  valid_from e l1 /\ valid_from (e + length l1) l2.
Proof.
  intros e l1 l2. revert e l2.
  induction l1 as [| a l1 IHl1]; intros e l2; simpl.
  - split.
    + intros H. split; [exact I|]. rewrite Nat.add_0_r. exact H.
    + intros [_ H]. rewrite Nat.add_0_r in H. exact H.
  - split; intros.
    + destruct H as [He H].
      destruct (proj1 (IHl1 (S e) l2) H) as [H1 H2].
      split; [split; [exact He | exact H1] |].
      replace (e + S (length l1)) with (S e + length l1) by lia; exact H2.
    + destruct H as [H1 H2]. destruct H1 as [He H1].
      split; [exact He |].
      replace (e + S (length l1)) with (S e + length l1) in H2 by lia.
      exact (proj2 (IHl1 (S e) l2) (conj H1 H2)).
Qed.

Lemma valid_rev_cons {A} : forall (e : nat) (cur : list (record A)) r,
  valid_from e (rev cur) ->
  rsn r = e + length cur ->
  valid_from e (rev (r :: cur)).
Proof.
  intros. simpl.
  apply valid_snoc with (l := rev cur).
  - exact H.
  - rewrite rev_length. exact H0.
Qed.

Lemma fold_left_shift {A} : forall (acc : nat) (l : list (record A)),
  fold_left (fun a r => a + rsn r) l acc
  = acc + fold_left (fun a r => a + rsn r) l 0.
Proof.
  intros acc0 l. revert acc0.
  induction l as [| a l IHl]; intros acc; simpl; auto.
  rewrite IHl.
  set (F0 := fold_left (fun (a0 : nat) (r : record A) => a0 + rsn r) l 0).
  replace (fold_left (fun (a0 : nat) (r : record A) => a0 + rsn r) l (rsn a))
     with (rsn a + F0) by (symmetry; apply IHl).
  lia.
Qed.

Lemma checksum_app {A} : forall (xs ys : list (record A)),
  checksum (xs ++ ys) = checksum xs + checksum ys.
Proof.
  intros. unfold checksum. rewrite fold_left_app.
  rewrite fold_left_shift. lia.
Qed.

Lemma checksum_rev {A} : forall (l : list (record A)),
  checksum (rev l) = checksum l.
Proof.
  induction l as [| a l IHl]; intros; simpl; auto.
  unfold checksum in *. simpl.
  rewrite fold_left_app. simpl.
  replace (fold_left (fun (acc : nat) (r : record A) => acc + rsn r) l (rsn a))
     with (rsn a + fold_left (fun (acc : nat) (r : record A) => acc + rsn r) l 0)
       by (symmetry; apply fold_left_shift).
  rewrite IHl. apply Nat.add_comm.
Qed.

Lemma checksum_snoc {A} : forall (l : list (record A)) r,
  checksum (l ++ [r]) = checksum l + rsn r.
Proof.
  intros. rewrite checksum_app.
  unfold checksum. simpl. auto.
Qed.

Lemma check_records_ok {A} : forall (e : nat) (rs : list (record A)),
  valid_from e rs -> check_records e rs = Some (e + length rs).
Proof.
  intros e rs. revert e.
  induction rs as [| r rs IHrs]; intros e H.
  - simpl. f_equal. symmetry. apply Nat.add_0_r.
  - simpl in H. destruct H as [He Hv].
    simpl. rewrite He. rewrite Nat.eqb_refl.
    specialize (IHrs (S e) Hv).
    replace (e + S (length rs)) with (S (e + length rs)) by lia.
    exact IHrs.
Qed.

Lemma check_records_sound {A} : forall (e : nat) (rs : list (record A)) n,
  check_records e rs = Some n ->
  n = e + length rs /\ valid_from e rs.
Proof.
  intros e rs n. revert e n.
  induction rs as [| a rs IHrs]; intros e n H; simpl in *.
  - inversion H. subst. split; [symmetry; apply Nat.add_0_r| exact I].
  - destruct (rsn a =? e) eqn:E; try discriminate.
    apply Nat.eqb_eq in E.
    specialize (IHrs (S e) n H).
    destruct IHrs as [Hn Hv].
    split; [simpl; lia|]. split; auto.
Qed.

Lemma valid_first {A} : forall (e : nat) (rs : list (record A)) r,
  valid_from e rs -> nth_error rs 0 = Some r -> rsn r = e.
Proof.
  destruct rs; intros; try discriminate. simpl in H0. inversion H0. subst.
  simpl in H. exact (proj1 H).
Qed.

Lemma nth_at_app_boundary {A} : forall (pre rs : list (record A)) (r : record A),
  nth_error rs 0 = Some r ->
  nth_error (pre ++ rs) (length pre) = Some r.
Proof.
  induction pre as [| a pre IHpre]; intros rs r Hnth; simpl in *; auto.
Qed.

Lemma valid_concat_offset {A} :
  forall (e : nat) (bs : list (batch A)),
  valid_from e (concat (map (fun b => b_records b) bs)) ->
  forall (b : batch A) pre,
    concat (map (fun b0 => b_records b0) bs) = pre ++ b_records b ->
    (exists r0 : record A, nth_error (b_records b) 0 = Some r0
                         /\ rsn r0 = e + length pre)
    \/ b_records b = [].
Proof.
  intros e bs H b pre Heq.
  destruct (b_records b) eqn:BR.
  - right; auto.
  - left. remember (r :: l) as rs.
    assert (Hnth : nth_error rs 0 = Some r) by (subst; auto).
    assert (Hnth2 : nth_error (pre ++ rs) (length pre) = Some r)
      by (apply nth_at_app_boundary; exact Hnth).
    assert (Hv : valid_from e (pre ++ rs)).
    { replace (pre ++ rs) with (concat (map (fun b0 : batch A => b_records b0) bs))
        by (rewrite <- Heq; rewrite <- BR; auto).
      exact H. }
    rewrite valid_from_app in Hv.
    destruct Hv as [_ Hv].
    eexists. split; [exact Hnth|].
    exact (@valid_first A (e + length pre) rs r Hv Hnth).
Qed.

(* ========== asm_step 引理 ========== *)

Lemma succ_lt_weak : forall n cap, S n < cap -> n < cap.
Proof.
  intros n cap H. apply Nat.lt_trans with (m := S n); [apply Nat.lt_succ_diag_r| exact H].
Qed.

Lemma asm_reject {A} : forall (st : assembler_state A) r st',
  asm_step st r = Rejected st' ->
  st' = st /\ rsn r <> st_next st.
Proof.
  intros st r st' H.
  unfold asm_step in H.
  destruct (Nat.eqb_spec (rsn r) (st_next st)) as [E|E].
  - subst.
    destruct (length (r :: st_cur_rev st) =? st_cap st) eqn:F;
      discriminate H.
  - inversion H. subst. split; [reflexivity|]. exact E.
Qed.

Lemma asm_accept {A} : forall (st : assembler_state A) r st' ob,
  length (st_cur_rev st) < st_cap st ->
  asm_step st r = Accepted st' ob ->
  rsn r = st_next st /\
  st_next st' = S (st_next st) /\
  st_cap st' = st_cap st /\
  match ob with
  | None =>
      st_cur_rev st' = r :: st_cur_rev st
      /\ length (st_cur_rev st) < st_cap st
  | Some b =>
      st_cur_rev st' = []
      /\ b_records b = rev (r :: st_cur_rev st)
      /\ length (b_records b) = st_cap st
      /\ b_start b = S (st_next st) - st_cap st
      /\ b_checksum b = checksum (b_records b)
  end.
Proof.
  intros st r st' ob Hcap H.
  unfold asm_step in H.
  destruct (Nat.eqb_spec (rsn r) (st_next st)) as [E|E].
  2: discriminate H.
  subst.
  destruct (Nat.eqb_spec (length (r :: st_cur_rev st)) (st_cap st)) as [F|F].
  - (* 满批 *)
    inversion H. clear H.
    repeat split; simpl; auto; try reflexivity.
    rewrite app_length, rev_length. simpl.
    replace (length (st_cur_rev st) + 1) with (length (r :: st_cur_rev st))
      by (simpl; lia).
    exact F.
  - (* 未满：由前置 Hcap 直接得结论 *)
    inversion H. clear H.
    repeat split; simpl; auto; try reflexivity; try exact Hcap.
Qed.

(* ========== 机器不变量保持 ========== *)

Lemma init_inv {A} : forall cap start, 0 < cap ->
  m_inv start 0 (init_machine cap start : machine A).
Proof.
  intros; split; simpl; auto; lia.
Qed.

Lemma machine_step_reject {A} : forall (m : machine A) r m',
  machine_step m r = MRejected m' ->
  m' = m /\ rsn r <> m_next m.
Proof.
  intros m r m' H.
  unfold machine_step in H.
  destruct (asm_step (mkState (m_next m) (m_cap m) (m_cur m)) r) eqn:E.
  - simpl in H.
    destruct o; [destruct (m_staged m)|]; discriminate H.
  - apply asm_reject in E.
    inversion H. subst. tauto.
Qed.

Lemma succ_neq_lt : forall n cap, n < cap -> S n <> cap -> S n < cap.
Proof.
  intros n cap Hlt Hne.
  assert (Hle : S n <= cap) by lia.
  destruct (proj1 (Nat.lt_eq_cases (S n) cap) Hle) as [H | H]; auto.
  contradiction.
Qed.

(** 满批转移：asm_step 产出满批 b 时，新机器的暂存槽必定装入该 b。 *)
Lemma accept_flush_staged {A} : forall (m m0 : machine A) r out st' (b : batch A),
  asm_step (mkState (m_next m) (m_cap m) (m_cur m)) r
    = Accepted st' (Some b) ->
  machine_step m r = MAccepted m0 out ->
  m_staged m0 = Some b.
Proof.
  intros m m0 r out st' b EA H.
  unfold machine_step in H.
  rewrite EA in H.
  destruct (m_staged m); simpl in H; inversion H; subst; reflexivity.
Qed.

(** machine_step 落盘输出某批时，该批正是旧机器暂存槽中的那一批。 *)
Lemma output_is_old_staged {A} : forall (m m0 : machine A) (r : record A) (o : option (batch A)) (b : batch A),
  machine_step m r = MAccepted m0 o ->
  o = Some b ->
  m_staged m = Some b.
Proof.
  intros m m0 r o b H Ho.
  rewrite Ho in H.
  unfold machine_step in H.
  set (st := mkState (m_next m) (m_cap m) (m_cur m)) in H.
  destruct (asm_step st r) as [st' ob|] eqn:EA.
  2: discriminate H.
  destruct ob as [nb|] eqn:EO.
  - destruct (m_staged m) as [old|] eqn:SM.
    + cbn in H. injection H. intros Hout _. f_equal. exact Hout.
    + cbn in H. discriminate H.
  - cbn in H. discriminate H.
Qed.

(** 由机器不变量与“暂存槽 = 某批”提取该批记录的序号连续性。 *)
Lemma staged_order_extract {A} : forall start emitted (m : machine A) (b : batch A),
  m_inv start emitted m ->
  m_staged m = Some b ->
  valid_from (b_start b) (b_records b).
Proof.
  intros start emitted m b Hinv Hst.
  destruct m as [nx cap cur stg] eqn:HM.
  unfold m_staged in Hst.
  destruct stg as [b0|] eqn:HS.
  - injection Hst as ->.
    exact (mi_staged_order Hinv).
  - discriminate Hst.
Qed.

Lemma valid_from_eq_start {A} : forall (e1 e2 : nat) (rs : list (record A)),
  e1 = e2 -> valid_from e1 rs -> valid_from e2 rs.
Proof. intros; subst; auto. Qed.

Lemma grow_cur_bound : forall n cap, n < cap -> S n <> cap -> S n < cap.
Proof.
  intros n cap Hlt Hne.
  assert (Hle : S n <= cap) by lia.
  destruct (proj1 (Nat.lt_eq_cases (S n) cap) Hle) as [H | H]; auto.
  contradiction.
Qed.

(** 接受一步后，新机器的期望序号恰为旧机器的下一号加一。 *)
Lemma accept_step_next {A} : forall start emitted (m m' : machine A) r out,
  m_inv start emitted m ->
  machine_step m r = MAccepted m' out ->
  m_next m' = S (m_next m).
Proof.
  intros * Hinv Hstep.
  unfold machine_step in Hstep.
  set (st := mkState (m_next m) (m_cap m) (m_cur m)) in *.
  destruct (asm_step st r) as [st' ob|] eqn:Eraw; try discriminate.
  assert (Hcap : length (st_cur_rev st) < st_cap st) by exact (mi_cur Hinv).
  apply asm_accept in Eraw as (Hr & Hnxt & _ & _); [| exact Hcap].
  destruct ob as [b|].
  - destruct (m_staged m); inversion Hstep; subst; simpl; exact Hnxt.
  - inversion Hstep; subst; simpl; exact Hnxt.
Qed.

(** 序列首记录消费后，valid_from 起点整体后移一位。 *)
Lemma valid_from_tail {A} : forall (e : nat) (r : record A) rs,
  rsn r = e -> valid_from (S e) rs -> valid_from e (r :: rs).
Proof.
  intros e r rs Hr H.
  simpl. split; [exact Hr | exact H].
Qed.

(** 左前缀可消去：l ++ a = l ++ b -> a = b。 *)
Lemma app_cancel_l {A} : forall (l a b : list A),
  l ++ a = l ++ b -> a = b.
Proof.
  induction l as [| x l IH].
  - intros a b H. exact H.
  - intros a0 b0 Hcons.
    apply IH with (a := a0) (b := b0).
    apply (f_equal (@tl A)) in Hcons.
    exact Hcons.
Qed.



(** 满批且旧暂存槽有批时：输出即旧批；新机器清空当前槽，新批（由旧 cur 与
    r 组成）进入暂存槽，下一号递增。 *)
Lemma flush_slots {A} : forall start emitted (m m0 : machine A) r (old : batch A),
  m_inv start emitted m ->
  machine_step m r = MAccepted m0 (Some old) ->
  m_staged m = Some old ->
  m_cur m0 = [] /\
  (exists (b : batch A),
     m_staged m0 = Some b /\
     b_records b = rev (r :: m_cur m)) /\
  m_next m0 = S (m_next m).
Proof.
  intros * Hinv Hstep Hold.
  unfold machine_step in Hstep.
  set (st := mkState (m_next m) (m_cap m) (m_cur m)) in *.
  destruct (asm_step st r) as [st' ob|] eqn:Eraw; try discriminate.
  destruct ob as [b0|]; try discriminate.
  assert (Hcap : length (st_cur_rev st) < st_cap st) by exact (mi_cur Hinv).
  apply asm_accept in Eraw; [| exact Hcap].
  destruct Eraw as (_ & Hnxt & _ & Eob).
  destruct Eob as (_ & Hbr & _ & _).
  destruct (m_staged m) as [stg|] eqn:ST.
  - assert (Hstg_eq : stg = old) by congruence.
    subst stg.
    cbn in Hstep.
    inversion Hstep. subst.
    cbn.
    split; [reflexivity|].
    split.
    + exists b0. split; [reflexivity|]. exact Hbr.
    + exact Hnxt.
  - discriminate.
Qed.

(** 满批发出后，新机暂存批恰为旧当前槽逆序加上 r（旧暂存批已落盘输出）。 *)
Lemma flush_content_shift {A} : forall start emitted (m m0 : machine A) r (old : batch A),
  m_inv start emitted m ->
  machine_step m r = MAccepted m0 (Some old) ->
  m_staged m = Some old ->
  match m_staged m0 with Some bn => b_records bn | None => [] end
    = rev (m_cur m) ++ [r].
Proof.
  intros * Hinv Hstep Hold.
  destruct (@flush_slots A start emitted m m0 r old Hinv Hstep Hold)
    as (_ & Hex & _).
  destruct Hex as (bn & Hstg0 & Hbr).
  rewrite Hstg0. cbn.
  rewrite Hbr. simpl. reflexivity.
Qed.

(** 接受且无落盘输出、且当前槽确实增长（非满批路径）：暂存槽不变，
    当前槽在头部累积 r，下一号递增。由 machine_step 定义直接按构造分情形。 *)
Lemma grow_slots {A} : forall start emitted (m m0 : machine A) r,
  m_inv start emitted m ->
  machine_step m r = MAccepted m0 None ->
  m_staged m0 = m_staged m ->
  m_cur m0 = r :: m_cur m /\
  m_next m0 = S (m_next m).
Proof.
  intros * Hinv Hstep Hstg0.
  unfold machine_step in Hstep.
  set (st := mkState (m_next m) (m_cap m) (m_cur m)) in *.
  destruct (asm_step st r) as [st' ob|] eqn:Eraw; try discriminate.
  assert (Hcap : length (st_cur_rev st) < st_cap st) by exact (mi_cur Hinv).
  apply asm_accept in Eraw; [| exact Hcap].
  destruct Eraw as (_ & Hnxt & _ & Eob).
  destruct ob as [b|].
  - (* 满批路径：m0 暂存槽必为 Some b。前提 Hstg0 称 m0 暂存槽 = m 暂存槽，
      结合 Hstep 逐子情形导出矛盾。 *)
    cbn in Hstep. destruct (m_staged m) as [old|]; cbv zeta in Hstep; cbn in Hstep.
    + (* m 暂存=Some old：输出 Some old，与 Hstep 的 None 矛盾 *)
      injection Hstep as _ Hout. discriminate Hout.
    + (* m 暂存=None：m0 暂存=Some b，但 Hstg0 要求它等于 None，矛盾 *)
      injection Hstep as Hm'.
      rewrite <- Hm' in Hstg0. cbn in Hstg0.
      discriminate Hstg0.
  - inversion Hstep; subst. cbn.
    destruct Eob as (Hcur' & _).
    split; [exact Hcur'|]. exact Hnxt.
Qed.

(** 当前槽为空时，machine_close 只落盘暂存批（无残量帧）。 *)
Lemma close_empty_cur {A} : forall (m : machine A),
  m_cur m = [] ->
  let (_, bs) := machine_close m in
  bs = match m_staged m with Some b => [b] | None => [] end.
Proof.
  intros m Hcur.
  unfold machine_close.
  rewrite Hcur. cbn.
  destruct (m_staged m); reflexivity.
Qed.

Lemma machine_step_accept {A} : forall start emitted (m : machine A) r m' out,
  m_inv start emitted m ->
  machine_step m r = MAccepted m' out ->
  rsn r = m_next m /\
  let flushed := match out with Some b => length (b_records b) | None => 0 end in
  m_inv start (emitted + flushed) m' /\
  match out with
  | None => True
  | Some b => length (b_records b) = m_cap m
              /\ b_start b = start + emitted
              /\ b_checksum b = checksum (b_records b)
  end.
Proof.
  intros * Hinv Hstep.
  unfold machine_step in Hstep.
  set (st := mkState (m_next m) (m_cap m) (m_cur m)) in *.
  destruct (asm_step st r) as [a ob|] eqn:Eraw.
  - assert (Hcapst : length (m_cur m) < m_cap m) by exact (mi_cur Hinv).
    assert (E := Eraw).
    apply asm_accept in E; [| exact Hcapst].
    destruct E as (Hr & Hnxt & Hcap' & Eob).
    destruct Hinv as [Hpos Hcur Hstg Hnext Hord Hstgord].
    destruct ob as [b|].
    (* 满批发出 *)
    + destruct Eob as (Hempty & Hbr & Hlen & Hbstart & Hcs).
      destruct (m_staged m) as [old|] eqn:ST.
      * (* 暂存槽有旧批：旧批落盘，新批入暂存；emitted' = emitted + cap *)
        inversion Hstep. subst.
        split; [exact Hr|]. split.
        -- constructor; simpl.
           ++ exact Hpos.
           ++ exact Hpos.
           ++ split; [exact Hlen|].
              split.
              ** destruct Hstg as (Holen & Hobst & Hocs).
                 assert (Hfull : st_cap st = S (length (m_cur m))).
                 { rewrite <- Hlen, Hbr.
                   rewrite rev_length. simpl. reflexivity. }
                 assert (Hkey : S (st_next st) - st_cap st
                                = start + (emitted + length (b_records old))).
                 { assert (Hsnext : st_next st = m_next m) by reflexivity.
                   rewrite Hsnext, Hnext, Hfull. simpl.
                   assert (Hcapold : length (b_records old) = m_cap m)
                     by exact Holen.
                   rewrite <- Hcapold. lia. }
                 rewrite Hbstart. exact Hkey.
              ** exact Hcs.
           ++ rewrite Hnxt.
              destruct Hstg as (Holen & _).
              assert (Hsnext : st_next st = m_next m) by reflexivity.
              assert (Hfull : st_cap st = S (length (m_cur m)))
                by (rewrite <- Hlen, Hbr, rev_length; simpl; reflexivity).
              assert (Hmc : m_cap m = st_cap st) by reflexivity.
              rewrite Hsnext, Hnext. simpl.
              rewrite Hmc, Hfull. unfold st. lia.
           ++ exact I.
           ++ (* mi_staged_order：新暂存批 b 的记录合法，来自旧 cur 的 mi_order *)
              simpl. rewrite Hbr.
              assert (Hbs2 : b_start b = start + emitted + m_cap m).
              { rewrite Hbstart.
                assert (Hsnext : st_next st = m_next m) by reflexivity.
                assert (Hcaplen : st_cap st = S (length (m_cur m))).
                { rewrite <- Hlen, Hbr, rev_length. simpl. reflexivity. }
                rewrite Hsnext, Hnext, Hcaplen. simpl. lia. }
              rewrite Hbs2.
              apply valid_rev_cons
                with (e := start + emitted + m_cap m)
                     (cur := m_cur m) (r := r).
              ** exact Hord.
              ** rewrite Hr. unfold st in *. rewrite Hnext. simpl. lia.
        -- destruct Hstg as (Holen & Hobst & Hocs).
           split; [exact Holen|]. split; [exact Hobst|]. exact Hocs.
      * (* 暂存槽空：新批入暂存，无落盘；emitted' = emitted *)
        inversion Hstep. subst.
        split; [exact Hr|]. split.
        -- constructor; simpl.
           ++ exact Hpos.
           ++ exact Hpos.
           ++ split; [exact Hlen|].
              split.
              ** assert (Hfull : st_cap st = S (length (m_cur m)))
                   by (rewrite <- Hlen, Hbr, rev_length; simpl; reflexivity).
                 rewrite Hbstart.
                 assert (Hsnext : st_next st = m_next m) by reflexivity.
                 rewrite Hsnext, Hnext, Hfull. unfold st. simpl. lia.
              ** exact Hcs.
           ++ assert (Hfull2 : st_cap st = S (length (m_cur m)))
                by (rewrite <- Hlen, Hbr, rev_length; simpl; reflexivity).
              rewrite Hnxt.
              assert (Hsnext : st_next st = m_next m) by reflexivity.
              rewrite Hsnext, Hnext. unfold st.
              assert (Hmc : m_cap m = S (length (m_cur m))).
              { exact Hfull2. }
              rewrite Hmc. lia.
           ++ exact I.
           ++ (* mi_staged_order：暂存槽由空变为新批 b，偏移为 0 *)
              simpl. rewrite Hbr.
              assert (Hbs2 : b_start b = start + emitted).
              { rewrite Hbstart.
                assert (Hsnext : st_next st = m_next m) by reflexivity.
                assert (Hcaplen : st_cap st = S (length (m_cur m))).
                { rewrite <- Hlen, Hbr, rev_length. simpl. reflexivity. }
                rewrite Hsnext, Hnext, Hcaplen. simpl. lia. }
              rewrite Hbs2.
              apply valid_rev_cons
                with (e := start + emitted) (cur := m_cur m) (r := r).
              ** replace (start + emitted) with (start + emitted + 0)
                   by lia. exact Hord.
              ** rewrite Hr. unfold st in *. rewrite Hnext. simpl. lia.
        -- exact I.
    (* 未满，仅增长当前槽 *)
    + destruct Eob as (Hcur' & Hlt).
      inversion Hstep. subst.
      split; [exact Hr|]. split.
      * constructor; simpl in *.
        -- exact Hpos.
        -- rewrite Hcur'. simpl.
           apply grow_cur_bound with (n := length (m_cur m)) (cap := m_cap m).
           ++ exact Hlt.
           ++ unfold st, asm_step in Eraw.
              intros Contra.
              apply Nat.eqb_eq in Contra.
              case (m_cap m) as [| cap0].
              { exfalso. apply (Nat.lt_irrefl 0). exact Hpos. }
              { simpl in Eraw.
                apply Nat.eqb_eq in Contra.
                apply Nat.succ_inj in Contra.
                apply Nat.eqb_eq in Contra.
                rewrite Contra in Eraw.
                rewrite Hr in Eraw.
                rewrite Nat.eqb_refl in Eraw.
                simpl in Eraw. discriminate Eraw. }
        -- (* mi_staged：暂存槽原样保留，仅需把 emitted+0 与 emitted 对齐 *)
           destruct (m_staged m) as [b0|]; simpl in *.
           ++ destruct Hstg as (Holen & Hobst & Hocs).
              split; [exact Holen|]. split; [lia|]. exact Hocs.
           ++ exact I.
        -- (* mi_next：m_next 前进一步，当前槽长度加一 *)
           destruct (m_staged m) as [b0|]; simpl in *;
             rewrite Hnxt, Hcur'; simpl; lia.
        -- (* mi_order：rev (r :: cur) 即 rev cur 末尾追加 r，两分支同理 *)
           destruct (m_staged m) as [b0|]; simpl in *; rewrite Hcur'.
           ++ assert (Hoff : start + (emitted + 0) + m_cap m
                              = start + emitted + m_cap m) by lia.
              rewrite Hoff.
              apply valid_rev_cons; [exact Hord|].
              simpl; lia.
           ++ assert (Hoff : start + (emitted + 0) = start + emitted) by lia.
              rewrite Hoff.
              apply valid_rev_cons; [exact Hord|].
              simpl; lia.
        -- (* mi_staged_order：未满分支暂存槽原样保留 *)
           exact Hstgord.
      * exact I.
  - (* Rejected：与 MAccepted 前提矛盾 *)
    exfalso. simpl in Hstep.
    apply asm_reject in Eraw.
    inversion Hstep.
Qed.

(** 工作集上界：驻留记录绝不超过两批。 *)
Theorem working_set_bound {A} : forall start emitted (m : machine A),
  m_inv start emitted m -> m_size m <= 2 * m_cap m.
Proof.
  intros. unfold m_size. destruct H as [_ Hcur Hstg _ _].
  destruct (m_staged m) as [b|]; simpl.
  - destruct Hstg as [Hlen _]. lia.
  - lia.
Qed.

(* ========== 整序列处理与切分-合并等价 ========== *)

(** 折叠运行：遇到拒绝即停止，返回当前机器、已落盘批次、已接受计数。 *)
Fixpoint run_machine {A} (m : machine A) (rs : list (record A))
  : machine A * list (batch A) * nat :=
  match rs with
  | [] => (m, [], 0)
  | r :: rest =>
      match machine_step m r with
      | MRejected _ => (m, [], 0)
      | MAccepted m' out =>
          match run_machine m' rest with
          | ((m'', bs), k) =>
              ((m'', match out with Some b => b :: bs | None => bs end), S k)
          end
      end
  end.

Lemma run_machine_general {A} :
  forall (rs : list (record A))
         (pre : list (record A)) start emitted (m : machine A),
  m_inv start emitted m ->
  length pre = emitted ->
  valid_from start pre ->
  valid_from (m_next m) rs ->
  let staged_rs :=
    match m_staged m with Some b => b_records b | None => [] end in
  let pair := run_machine m rs in
  let (mbs, k) := pair in
  let (m', bs) := mbs in
  let (_, tail) := machine_close m' in
  k = length rs /\
  pre ++ concat (map (fun b => b_records b) (bs ++ tail))
    = pre ++ staged_rs ++ rev (m_cur m) ++ rs.
Proof.
  induction rs as [| r rest IH].
  - intros pre start emitted m H H0 H1 H2.
    simpl. split; [auto|].
    unfold machine_close. destruct (m_staged m) as [b|]; simpl;
      destruct (rev (m_cur m)) eqn:RC; simpl; rewrite ?app_nil_r; auto.
  - intros pre start emitted m H H0 H1 H2.
    simpl in H2. destruct H2 as [Hr Hv].
    remember (machine_step m r) as res.
    destruct res as [m0 o|m0].
    + (* res = MAccepted m0 o；Heqres 保留完整等式，不会被清除 *)
      assert (Holdstg_all : forall (bb : batch A), o = Some bb -> m_staged m = Some bb).
      { intros bb Hb.
        exact (@output_is_old_staged A m m0 r o bb (eq_sym Heqres) Hb). }
      assert (STEP : machine_step m r = MAccepted m0 o) by exact (eq_sym Heqres).
      apply machine_step_accept with (start := start) (emitted := emitted) in STEP;
        [| exact H].
      destruct STEP as (Hr_sn & Hinv' & Hout).
      set (flushed := match o with Some b => b_records b | None => [] end).
      assert (Hlen_pre : length (pre ++ flushed) = emitted + length flushed)
        by (simpl; rewrite app_length; auto).
      assert (Hval_pre : valid_from start (pre ++ flushed)).
      { destruct o as [b|] eqn:EO; simpl in Hout |- *.
        - destruct Hout as (Hlen & Hbst & Hcs).
          apply (proj2 (valid_from_app start pre (b_records b))).
          split; [exact H1|].
          assert (Holdstg : m_staged m = Some b) by exact (Holdstg_all b eq_refl).
          assert (Hbase : valid_from (b_start b) (b_records b))
            by exact (@staged_order_extract A start emitted m b H Holdstg).
          assert (Heq : start + length pre = b_start b) by (rewrite H0; lia).
          apply (@valid_from_eq_start A (b_start b) (start + length pre) (b_records b));
            [lia | exact Hbase].
        - apply (proj2 (valid_from_app start pre [])).
          split; [exact H1|].
          simpl; trivial. }
      assert (Hnext_rest : valid_from (m_next m0) rest).
      { assert (Hn0 : m_next m0 = S (m_next m))
          by exact (@accept_step_next A start emitted m m0 r o H (eq_sym Heqres)).
        rewrite Hn0.
        exact Hv. }
      subst flushed.
      assert (Hemit :
        emitted + length (match o with Some b => b_records b | None => [] end)
        = emitted + match o with Some b => length (b_records b) | None => 0 end).
      { destruct o; simpl; reflexivity. }
      rewrite Hemit in Hlen_pre.
      pose proof (IH (pre ++ match o with Some b => b_records b | None => [] end)
                     start
                     (emitted + match o with Some b => length (b_records b) | None => 0 end)
                     m0 Hinv' Hlen_pre Hval_pre Hnext_rest) as HIH.
      cbv zeta in HIH.
      simpl run_machine.
      rewrite <- Heqres.
      simpl.
      destruct (run_machine m0 rest) as ((mfin, bs), k).
      destruct (machine_close mfin) as (mclosed, tail) eqn:ECL.
      destruct HIH as (Hk & Heq).
      clear IH.
      split; [simpl; lia|].
      destruct o as [b|].
      { (* 满批：o = Some b，b 是旧暂存槽内容，作为落盘输出置于 bs 前。 *)
         assert (Holdm : m_staged m = Some b) by exact (Holdstg_all b eq_refl).
         destruct (@flush_slots A start emitted m m0 r b H (eq_sym Heqres) Holdm)
           as (Hm0cur & Hex & _).
         destruct Hex as (bn & Hm0stg & Hbnrec).
         (* 把 IH 等式右侧的新机内容（暂存批 + 空当前槽 + rest）
            改写为 旧当前槽逆序 + r + rest。 *)
         assert (Hshift :
           (match m_staged m0 with Some x => b_records x | None => [] end)
             ++ rev (m_cur m0) ++ rest
           = rev (m_cur m) ++ r :: rest).
         { rewrite Hm0stg, Hm0cur. cbn.
           rewrite Hbnrec. cbn.
           rewrite <- app_assoc.
           reflexivity. }
         (* Heq 两侧左前缀为 (pre ++ b_records b)，消去后即得后缀等式 *)
         apply app_cancel_l with (l := pre ++ b_records b) in Heq.
         rewrite Hshift in Heq.
         rewrite map_app, concat_app.
         (* close_res 等式保留了 tail 与 machine_close mfin 的定义关联。 *)
         replace (
           concat (map (fun x => b_records x)
             (match m_staged mfin with Some x => [x] | None => [] end
              ++ match rev (m_cur mfin) with
                 | [] => []
                 | _ => [mkBatch (m_next mfin - length (rev (m_cur mfin)))
                                   (rev (m_cur mfin))
                                   (checksum (rev (m_cur mfin)))]
                 end)))
           with (concat (map (fun x => b_records x) tail)).
         2: { injection ECL as _ Htail.
              apply f_equal. apply f_equal. exact (eq_sym Htail). }
         (* 左后缀：map f (b::bs) ++ map f tail，合并为 map f (b::bs ++ tail)，
            再用 map_app 拆成 [b] 与 bs++tail 两段，使 Heq 左端可整体改写。 *)
         rewrite <- concat_app.
         rewrite <- map_app.
         simpl.
         rewrite Heq.
         rewrite Holdm. cbn.
         reflexivity. }
      { (* 输出 o = None。两种内部情形：
           (a) 未满批：m0 当前槽增长，暂存槽不变；
           (b) 满批且旧暂存槽为空：新批入 m0 暂存槽，无落盘输出。 *)
         unfold machine_step in Heqres.
         set (st := mkState (m_next m) (m_cap m) (m_cur m)) in *.
         destruct (asm_step st r) as [st' ob|] eqn:Eraw; try discriminate.
         destruct ob as [bnew|] eqn:EOB.
         { (* ---- 情形 (b)：满批且旧暂存为空。新批 bnew 入 m0 暂存，m0 当前槽空。
              与 B1 同构，仅落盘输出为 None，故公共前缀只是 pre。 *)
           cbn in Heqres.
           destruct (m_staged m) as [old|] eqn:ST.
           - discriminate Heqres.
           - apply asm_accept in Eraw; [| exact (mi_cur H)].
             destruct Eraw as (_ & _ & _ & (_ & Hbnrec & _ & _)).
             (* 由 Heqres 直接读 m0 的两个槽（避免 inversion 替换掉 m0） *)
             cbv zeta in Heqres. cbn in Heqres.
             injection Heqres as Hm'.
             assert (Hm0cur : m_cur m0 = [])
               by (rewrite Hm'; reflexivity).
             assert (Hm0stg : m_staged m0 = Some bnew)
               by (rewrite Hm'; reflexivity).
             (* m0 暂存=Some bnew，当前槽=[]；把 IH 右端新机内容改为 rev cur ++ [r] ++ rest *)
             assert (Hshift :
               (match m_staged m0 with Some x => b_records x | None => [] end)
                 ++ rev (m_cur m0) ++ rest
               = rev (m_cur m) ++ r :: rest).
             { rewrite Hm0stg, Hm0cur. cbn. rewrite Hbnrec. cbn.
               rewrite <- app_assoc. reflexivity. }
             apply app_cancel_l with (l := pre ++ []) in Heq.
             cbn in Heq.
             rewrite Hshift in Heq.
             (* 目标：pre ++ [] ++ X = pre ++ [] ++ Y；先把两侧 [] 化简，
                再折叠 tail，最后用已消去前缀的 Heq 收尾。 *)
             (* 目标 LHS：pre ++ concat(map (bs++tail))；RHS：pre ++ revcur++r::rest。
                Heq 已给出 concat(...) = revcur++r::rest，直接改写 LHS 即可。 *)
             injection ECL as _ Htail.
             (* Htail : 展开的 close 列表 = tail；在目标中用它折叠。 *)
             rewrite Htail.
             apply f_equal.
             rewrite app_nil_l.
             refine Heq. }
         { (* ---- 情形 (a)：未满批，当前槽增长，暂存槽不变。 ---- *)
           cbn in Heqres. cbv zeta in Heqres. cbn in Heqres.
           injection Heqres as Hm'.
           apply asm_accept in Eraw; [| exact (mi_cur H)].
           destruct Eraw as (_ & Hnxt & _ & (Hcur' & _)).
           assert (Hm0cur : m_cur m0 = r :: m_cur m).
           { rewrite Hm'. unfold st. rewrite Hcur'. reflexivity. }
           assert (Hm0stg : m_staged m0 = m_staged m)
             by (rewrite Hm'; reflexivity).
           (* IH 右端新机内容 = staged ++ rev (r :: cur) ++ rest
                              = staged ++ rev cur ++ r :: rest。 *)
           assert (Hshift :
             (match m_staged m0 with Some x => b_records x | None => [] end)
               ++ rev (m_cur m0) ++ rest
             = (match m_staged m with Some x => b_records x | None => [] end)
                 ++ rev (m_cur m) ++ r :: rest).
           { rewrite Hm0stg, Hm0cur. cbn.
             change (rev (r :: m_cur m)) with (rev (m_cur m) ++ [r]).
             rewrite <- app_assoc. reflexivity. }
           apply app_cancel_l with (l := pre ++ []) in Heq.
           cbn in Heq.
           rewrite Hshift in Heq.
           injection ECL as _ Htail.
           rewrite Htail.
           apply f_equal.
           exact Heq. } }
    + exfalso.
      symmetry in Heqres.
      apply machine_step_reject in Heqres as [_ Hne].
      apply Hne. exact Hr.
Qed.

(** 折叠保持某一不变量（具体 emitted 由机器自身记账决定），
  且 m_next 恰好前进输入长度（每接受一条 +1）。 *)
Lemma run_preserves_inv {A} :
  forall start emitted (m : machine A) (rs : list (record A)),
  m_inv start emitted m -> valid_from (m_next m) rs ->
  let (mbs, _) := run_machine m rs in
  let (m', _) := mbs in
  m_next m' = m_next m + length rs /\
  exists emitted', m_inv start emitted' m'.
Proof.
  intros start emitted m rs. generalize m emitted.
  induction rs as [| r rest IH]; intros m0 em Hinv Hval.
  - simpl. split; [lia|]. exists em. exact Hinv.
  - simpl in Hval. destruct Hval as [Hr Hv].
    remember (machine_step m0 r) as res.
    destruct res as [m1 o|].
    + assert (Eacc : machine_step m0 r = MAccepted m1 o) by exact (eq_sym Heqres).
      apply machine_step_accept with (start := start) (emitted := em) in Eacc;
        [| exact Hinv].
      destruct Eacc as (_ & Hinv1 & _).
      set (fl := match o with Some b => length (b_records b) | None => 0 end).
      assert (Hn1 : m_next m1 = S (m_next m0))
        by exact (@accept_step_next A start em m0 m1 r o Hinv (eq_sym Heqres)).
      assert (Hvr : valid_from (m_next m1) rest).
      { rewrite Hn1. exact Hv. }
      destruct (run_machine m1 rest) as ((m2, bs), k) eqn:ERUN.
      assert (Hsub := IH m1 (em + fl) Hinv1 Hvr).
      cbv zeta in Hsub. rewrite ERUN in Hsub. cbn in Hsub.
      destruct Hsub as (Hn2 & Hex).
      cbv zeta. cbn. rewrite <- Heqres. cbn. rewrite ERUN. cbn.
      split; [lia|]. exact Hex.
    + exfalso. symmetry in Heqres.
      apply machine_step_reject in Heqres as [_ Hne]. apply Hne. exact Hr.
Qed.

Lemma machine_cap_preserved {A} : forall (m m' : machine A) r out,
  machine_step m r = MAccepted m' out -> m_cap m' = m_cap m.
Proof.
  intros. unfold machine_step in H.
  destruct (asm_step (mkState (m_next m) (m_cap m) (m_cur m)) r) eqn:E;
    try discriminate.
  cbn in H. destruct o; destruct (m_staged m); inversion H; reflexivity.
Qed.

(** 落盘批次的完整结构性不变量（满批、起始偏移、校验和）。
  归纳 run_machine：每发出一批，它都是满的，b_start 等于当前 emitted 偏移，
  且新 emitted 增加一个 cap，故偏移序列恰为 start_offsets。 *)
Lemma run_output_struct {A} :
  forall start emitted (m : machine A) (rs : list (record A)),
  m_inv start emitted m -> valid_from (m_next m) rs ->
  let (mbs, _) := run_machine m rs in
  let (_, bs) := mbs in
  Forall (fun b => length (b_records b) = m_cap m) bs /\
  Forall (fun b => b_checksum b = checksum (b_records b)) bs /\
  Forall2 (fun (b : batch A) s => b_start b = s) bs
          (start_offsets (start + emitted)
            (map (fun b => length (b_records b)) bs)).
Proof.
  intros start emitted m rs. generalize m emitted.
  induction rs as [| r rest IH]; intros m0 em Hinv Hval.
  - cbn. split; [constructor|].
    split; [constructor| constructor].
  - cbn in Hval. destruct Hval as [Hr Hv].
    remember (machine_step m0 r) as res.
    destruct res as [m1 o|].
    + assert (Eacc : machine_step m0 r = MAccepted m1 o) by exact (eq_sym Heqres).
      apply machine_step_accept with (start := start) (emitted := em) in Eacc;
        [| exact Hinv].
      destruct Eacc as (_ & Hinv1 & Hout).
      set (fl := match o with Some b => length (b_records b) | None => 0 end).
      assert (Hn1 : m_next m1 = S (m_next m0))
        by exact (@accept_step_next A start em m0 m1 r o Hinv (eq_sym Heqres)).
      assert (Hvr : valid_from (m_next m1) rest).
      { rewrite Hn1. exact Hv. }
      destruct (run_machine m1 rest) as ((m2, bs), k) eqn:ERUN.
      assert (Hcap1 : m_cap m1 = m_cap m0)
        by exact (@machine_cap_preserved A m0 m1 r o (eq_sym Heqres)).
      assert (Hsub := IH m1 (em + fl) Hinv1 Hvr).
      cbv zeta in Hsub. rewrite ERUN in Hsub. cbn in Hsub.
      destruct Hsub as (Hfull & Hcs & Hoff).
      assert (Hfull0 : Forall (fun b => length (b_records b) = m_cap m0) bs).
      { clear -Hfull Hcap1. induction Hfull; constructor; auto.
        rewrite <- Hcap1; auto. }
      cbv zeta. cbn. rewrite <- Heqres. cbn. rewrite ERUN. cbn.
      destruct o as [b|].
      { destruct Hout as (Hlen & Hbs & Hcsb).
        split.
        { apply Forall_cons; [exact Hlen| exact Hfull0]. }
        split.
        { apply Forall_cons; [exact Hcsb| exact Hcs]. }
        { cbn. apply Forall2_cons; [exact Hbs|].
          replace (start + em + length (b_records b))
             with (start + (em + length (b_records b))) by lia.
          exact Hoff. } }
      { split; [exact Hfull0|].
        split; [exact Hcs|].
        replace (start + em) with (start + (em + 0)) by lia.
        exact Hoff. }
    + exfalso. symmetry in Heqres.
      apply machine_step_reject in Heqres as [_ Hne]. apply Hne. exact Hr.
Qed.

(** 所有落盘批次的校验和都与内容一致。 *)
Lemma run_output_checksums {A} :
  forall start emitted (m : machine A) (rs : list (record A)),
  m_inv start emitted m -> valid_from (m_next m) rs ->
  let (mbs, _) := run_machine m rs in
  let (_, bs) := mbs in
  Forall (fun b => b_checksum b = checksum (b_records b)) bs.
Proof.
  intros start emitted m rs. generalize m emitted.
  induction rs as [| r rest IH]; intros m0 em Hinv Hval.
  - simpl. constructor.
  - simpl in Hval. destruct Hval as [Hr Hv].
    remember (machine_step m0 r) as res.
    destruct res as [m1 o|].
    + assert (Eacc : machine_step m0 r = MAccepted m1 o) by exact (eq_sym Heqres).
      apply machine_step_accept with (start := start) (emitted := em) in Eacc;
        [| exact Hinv].
      destruct Eacc as (_ & Hinv1 & Hout).
      set (fl := match o with Some b => length (b_records b) | None => 0 end).
      assert (Hn1 : m_next m1 = S (m_next m0))
        by exact (@accept_step_next A start em m0 m1 r o Hinv (eq_sym Heqres)).
      assert (Hvr : valid_from (m_next m1) rest).
      { rewrite Hn1. exact Hv. }
      destruct (run_machine m1 rest) as ((m2, bs), k) eqn:ERUN.
      assert (Hsub := IH m1 (em + fl) Hinv1 Hvr).
      cbv zeta in Hsub. rewrite ERUN in Hsub. cbn in Hsub.
      cbv zeta. cbn. rewrite <- Heqres. cbn. rewrite ERUN. cbn.
      destruct o as [b|].
      * destruct Hout as (_ & _ & Hcs).
        apply Forall_cons; [exact Hcs| exact Hsub].
      * exact Hsub.
    + exfalso. symmetry in Heqres.
      apply machine_step_reject in Heqres as [_ Hne]. apply Hne. exact Hr.
Qed.

(** 关闭尾帧（暂存批 + 当前槽余量）的校验和同样成立。 *)
Lemma close_checksums {A} : forall start emitted (m : machine A),
  m_inv start emitted m ->
  Forall (fun b => b_checksum b = checksum (b_records b))
         (snd (machine_close m)).
Proof.
  intros. destruct H as [_ Hcur Hstg _ _ _].
  unfold machine_close. destruct (m_staged m) as [b|]; simpl.
  - constructor.
    + exact (proj2 (proj2 Hstg)).
    + destruct (rev (m_cur m)) eqn:RC; simpl; [constructor|].
      constructor; [reflexivity| constructor].
  - destruct (rev (m_cur m)) eqn:RC; simpl; [constructor|].
    constructor; [reflexivity| constructor].
Qed.

(** 折叠全程的结构性结论：合法输入下
  1) 接受计数等于输入长度；
  2) 切分再合并与原序列逐记录等价；
  3) 最终 m_next = start + 长度；
  4) 每一批的校验和都与内容一致。 *)
Lemma run_fold_spec {A} :
  forall start cap (rs : list (record A)),
  0 < cap -> valid_from start rs ->
  let pair := run_machine (init_machine cap start) rs in
  let (mbs, k) := pair in
  let (m', bs) := mbs in
  let (_, tail) := machine_close m' in
  k = length rs /\
  concat (map (fun b => b_records b) (bs ++ tail)) = rs /\
  m_next m' = start + length rs /\
  Forall (fun b => b_checksum b = checksum (b_records b)) (bs ++ tail).
Proof.
  intros start cap rs Hpos Hval.
  set (m0 := init_machine cap start).
  assert (Hinv0 := @init_inv A cap start Hpos).
  assert (Hgen : (let pair := run_machine m0 rs in
                 let (mbs, k0) := pair in
                 let (mm, bbs) := mbs in
                 let (_, tt) := machine_close mm in
                 k0 = length rs /\
                 [] ++ concat (map (fun b => b_records b) (bbs ++ tt))
                   = [] ++ (match m_staged m0 with Some b => b_records b | None => [] end)
                        ++ rev (m_cur m0) ++ rs)).
  { exact (@run_machine_general A rs [] start 0 m0 Hinv0
             (eq_refl 0) I Hval). }
  cbv zeta in Hgen.
  destruct (run_machine m0 rs) as ((m', bs), k) eqn:ERUN.
  (* 先只具体化 run_machine；machine_close 保持符号，待与目标统一后再 destruct。 *)
  replace (run_machine m0 rs) with (m', bs, k) in Hgen by exact ERUN.
  cbn in Hgen.
  destruct (machine_close m') as (mc, tail) eqn:ECL.
  cbn in Hgen.
  destruct Hgen as (Hk & Heq).
  assert (Hpres := @run_preserves_inv A start 0 m0 rs Hinv0 Hval).
  cbv zeta in Hpres. rewrite ERUN in Hpres. cbn in Hpres.
  destruct Hpres as (Hnext & (em' & Hinv')).
  assert (Hcs_bs0 := @run_output_checksums A start 0 m0 rs Hinv0 Hval).
  cbv zeta in Hcs_bs0. rewrite ERUN in Hcs_bs0. cbn in Hcs_bs0.
  assert (Hcs_tail0 := @close_checksums A start em' m' Hinv').
  cbv zeta in Hcs_tail0.
  split.
  { exact Hk. }
  split.
  { exact Heq. }
  split.
  { cbn in Hnext. rewrite Hnext. lia. }
  { apply (proj2 (Forall_app _ _ _)).
    split; [exact Hcs_bs0| exact Hcs_tail0]. }
Qed.


(** 核心定理一：合法切分再合并，与原序列逐记录等价。 *)
Theorem machine_roundtrip {A} :
  forall start cap (rs : list (record A)),
  0 < cap -> valid_from start rs ->
  let pair := run_machine (init_machine cap start) rs in
  let (mbs, k) := pair in
  let (m, bs) := mbs in
  let (_, tail) := machine_close m in
  k = length rs /\
  concat (map (fun b => b_records b) (bs ++ tail)) = rs /\
  m_next m = start + length rs /\
  Forall (fun b => b_checksum b = checksum (b_records b)) (bs ++ tail).
Proof.
  intros.
  assert (Hmain :
    let pair := run_machine (init_machine cap start) rs in
    let (mbs, k) := pair in
    let (m', bs) := mbs in
    let (_, tail) := machine_close m' in
    k = length rs /\
    concat (map (fun b => b_records b) (bs ++ tail)) = rs /\
    m_next m' = start + length rs /\
    Forall (fun b => b_checksum b = checksum (b_records b)) (bs ++ tail)).
  { apply (@run_fold_spec A start cap). exact H. exact H0. }
  exact Hmain.
Qed.

(** 任意接受转移都不改变容量。 *)
(** 折叠后机器的容量保持不变，且落盘计数 emitted' 是容量的整数倍。
  前提：初始 emitted 本身就是容量的整数倍（初始机 emitted=0 满足）。 *)
Lemma run_cap_and_emitted {A} :
  forall start emitted (m : machine A) (rs : list (record A)) m' bs k,
  m_inv start emitted m -> valid_from (m_next m) rs ->
  (exists t0, emitted = t0 * m_cap m) ->
  run_machine m rs = (m', bs, k) ->
  m_cap m' = m_cap m /\
  exists emitted', m_inv start emitted' m' /\
                   (exists t, emitted' = t * m_cap m).
Proof.
  intros start emitted m rs. revert emitted m.
  induction rs as [| r rest IH].
  - intros emitted m mz bs k H Hval Hmult Erun.
    simpl in Erun. inversion Erun. subst.
    split; [reflexivity|].
    exists emitted. split; [exact H|]. exact Hmult.
  - intros emitted m m' bs k H Hval Hmult0 Erun.
    simpl in Hval. destruct Hval as [Hr Hv].
    remember (machine_step m r) as res.
    destruct res as [m1 o|].
    + assert (Eacc : machine_step m r = MAccepted m1 o) by exact (eq_sym Heqres).
      apply machine_step_accept with (start := start) (emitted := emitted) in Eacc;
        [| exact H].
      destruct Eacc as (_ & Hinv1 & Hout).
      set (fl := match o with Some b => length (b_records b) | None => 0 end).
      assert (Hcap1 : m_cap m1 = m_cap m).
      { exact (@machine_cap_preserved A m m1 r o (eq_sym Heqres)). }
      assert (Hn1 : m_next m1 = S (m_next m))
        by exact (@accept_step_next A start emitted m m1 r o H (eq_sym Heqres)).
      assert (Hvr : valid_from (m_next m1) rest).
      { rewrite Hn1. exact Hv. }
      destruct (run_machine m1 rest) as ((m2, bbs), kk) eqn:ESUB.
      assert (Hmult1 : exists t1, emitted + fl = t1 * m_cap m1).
      { destruct Hmult0 as (t0 & Ht0).
        destruct o as [b|].
        - destruct Hout as (Hlen & _ & _).
          exists (S t0). rewrite Hcap1, Ht0. cbn in Hlen.
          unfold fl. cbn. lia.
        - exists t0. unfold fl. cbn. rewrite Hcap1.
          replace (emitted + 0) with emitted by lia. exact Ht0. }
      assert (Hsub := IH (emitted + fl) m1 m2 bbs kk Hinv1 Hvr Hmult1 ESUB).
      destruct Hsub as (Hcap2 & (em2 & Hinv2 & (t & Hmult))).
      cbn in Erun. rewrite <- Heqres in Erun. cbn in Erun.
      rewrite ESUB in Erun. cbn in Erun.
      injection Erun as Hm2 _ _. subst m'.
      split.
      { lia. }
      exists em2. split; [exact Hinv2|].
      exists t. rewrite <- Hcap1. exact Hmult.
    + exfalso. symmetry in Heqres.
      apply machine_step_reject in Heqres as [_ Hne]. apply Hne. exact Hr.
Qed.

(** 算术引理：0 < cap、c < cap，且 t*cap + c 是 cap 的整数倍，则 c = 0。 *)
Lemma sub_cap_rem_zero : forall cap t c q,
  0 < cap -> c < cap -> t * cap + c = q * cap -> c = 0.
Proof.
  intros cap t c q Hpos Hlt Heq.
  assert (Htq : t <= q).
  { assert (H : t * cap <= t * cap + c) by apply Nat.le_add_r.
    rewrite Heq in H.
    apply (proj2 (Nat.mul_le_mono_pos_r t q cap Hpos)) in H.
    exact H. }
  assert (Hc : c = (q - t) * cap).
  { assert (Hdist : (t + (q - t)) * cap = t * cap + (q - t) * cap)
      by apply Nat.mul_add_distr_r.
    replace (t + (q - t)) with q in Hdist by lia.
    lia. }
  destruct (q - t) as [| u] eqn:E.
  - cbn in Hc. exact Hc.
  - exfalso.
    rewrite Hc in Hlt.
    cbn in Hlt.
    apply Nat.nle_gt in Hlt.
    apply Hlt. apply Nat.le_add_r.
Qed.

(** 边界：输入长度恰为容量整数倍时，关闭阶段不产生残余帧。 *)
Corollary exact_fill_no_tail {A} :
  forall start cap (rs : list (record A)) q,
  0 < cap -> valid_from start rs ->
  length rs = q * cap ->
  let m := fst (fst (run_machine (init_machine cap start) rs)) in
  (* 关闭时当前槽为空：残余帧 rem 为空，只剩（可能存在的）暂存批。 *)
  m_cur m = [].
Proof.
  intros start cap rs q Hpos Hval Hmult.
  set (m0 := init_machine cap start).
  assert (Hinv0 := @init_inv A cap start Hpos).
  destruct (run_machine m0 rs) as ((m, bs), k) eqn:ERUN.
  assert (Hpres := @run_preserves_inv A start 0 m0 rs Hinv0 Hval).
  cbv zeta in Hpres. rewrite ERUN in Hpres. cbn in Hpres.
  destruct Hpres as (HnextP & (emP & HinvP)).
  assert (Hce := @run_cap_and_emitted A start 0 m0 rs m bs k Hinv0 Hval
                   (ex_intro _ 0 (eq_refl 0)) ERUN).
  destruct Hce as (Hcapm & (em2 & Hinv2 & (t & Hmultem))).
  assert (Hcc : m_cap m = cap) by exact Hcapm.
  assert (HcurBound : length (m_cur m) < m_cap m) by exact (mi_cur HinvP).
  assert (HnextEq : m_next m = start + emP + length (m_cur m)
             + match m_staged m with Some _ => m_cap m | None => 0 end)
    by exact (mi_next HinvP).
  assert (Hbase : m_next m = start + length rs) by exact HnextP.
  assert (Hemsame : emP = em2).
  { assert (E1 := mi_next HinvP). assert (E2 := mi_next Hinv2).
    destruct (m_staged m); cbn in E1, E2; lia. }
  cbv zeta. unfold fst.
  replace (fst (fst (run_machine m0 rs))) with m by (rewrite ERUN; reflexivity).
  assert (Hc0 : length (m_cur m) = 0).
  { set (c := length (m_cur m)).
    assert (Hlt : c < cap) by (unfold c; rewrite <- Hcc; exact HcurBound).
    destruct (m_staged m) as [b|] eqn:ST.
    - cbn in HnextEq.
      assert (Heq : start + emP + c + cap = start + length rs) by lia.
      assert (Hsub : emP + c + cap = length rs) by lia.
      assert (Hfinal : S t * cap + c = q * cap).
      { subst em2 emP. replace (m_cap m) with cap in Hsub by exact Hcc.
        rewrite Hmult in Hsub. lia. }
      exact (@sub_cap_rem_zero cap (S t) c q Hpos Hlt Hfinal).
    - cbn in HnextEq.
      assert (Heq : start + emP + c = start + length rs) by lia.
      assert (Hsub : emP + c = length rs) by lia.
      assert (Hfinal : t * cap + c = q * cap).
      { subst em2 emP. replace (m_cap m) with cap in Hsub by exact Hcc.
        rewrite Hmult in Hsub. exact Hsub. }
      exact (@sub_cap_rem_zero cap t c q Hpos Hlt Hfinal). }
  apply length_zero_iff_nil. exact Hc0.
Qed.

(* ========== 拒绝即保态：有效前缀可恢复，下一批起始号不变 ========== *)

(** 核心定理二：任意非法记录（重复或跳号）被拒绝，且机器逐字段不变。 *)
Theorem reject_keeps_machine {A} :
  forall start emitted (m : machine A) r,
  m_inv start emitted m ->
  rsn r <> m_next m ->
  machine_step m r = MRejected m.
Proof.
  intros. unfold machine_step.
  unfold asm_step.
  destruct (rsn r =? m_next m) eqn:E.
  - apply Nat.eqb_eq in E. contradiction.
  - cbn. rewrite E. reflexivity.
Qed.

Corollary reject_preserves_next_sn {A} :
  forall start emitted (m : machine A) r m',
  m_inv start emitted m ->
  machine_step m r = MRejected m' ->
  m_next m' = m_next m.
Proof. intros; apply machine_step_reject in H0 as [-> _]; auto. Qed.

(** 合法前缀之后的任意非法记录都不会改变该前缀的组装结果。 *)
Theorem prefix_recoverable {A} :
  forall start cap (good : list (record A)) r,
  0 < cap ->
  valid_from start good ->
  rsn r <> start + length good ->
  let m0 := fst (fst (run_machine (init_machine cap start) good)) in
  machine_step m0 r = MRejected m0.
Proof.
  intros start cap good r Hpos Hval Hbad.
  set (m_init := init_machine cap start).
  assert (Hinv0 := @init_inv A cap start Hpos).
  destruct (run_machine m_init good) as ((m0, bs), k) eqn:ERUN.
  assert (Hpres := @run_preserves_inv A start 0 m_init good Hinv0 Hval).
  cbv zeta in Hpres. rewrite ERUN in Hpres. cbn in Hpres.
  destruct Hpres as (Hnext & (emitted' & Hinv')).
  cbv zeta.
  apply (@reject_keeps_machine A start emitted' m0 r).
  - exact Hinv'.
  - rewrite Hnext. exact Hbad.
Qed.

(* ========== check_batch 健全性与完备性 ========== *)

Lemma check_batch_sound {A} :
  forall cap e is_last (b : batch A) n,
  check_batch cap e is_last b = Some n ->
  n = e + length (b_records b) /\
  valid_from e (b_records b) /\
  b_start b = e /\
  b_checksum b = checksum (b_records b) /\
  (is_last = true \/ length (b_records b) = cap) /\
  length (b_records b) <= cap.
Proof.
  unfold check_batch, size_ok; intros.
  destruct (andb _ _) eqn:E; [| discriminate].
  apply andb_true_iff in E as [E1 E2].
  destruct (b_start b =? e) eqn:E3; [| discriminate].
  apply Nat.eqb_eq in E3.
  apply Nat.eqb_eq in E2.
  apply andb_true_iff in E1 as [E1a E1b].
  apply Nat.leb_le in E1a.
  apply check_records_sound in H. destruct H as [Hn Hv].
  repeat split; auto.
  - destruct is_last; auto. apply Nat.eqb_eq in E1b; auto.
Qed.

Lemma check_batch_complete {A} :
  forall cap e is_last (b : batch A),
  valid_from e (b_records b) ->
  b_start b = e ->
  b_checksum b = checksum (b_records b) ->
  length (b_records b) <= cap ->
  (is_last = true \/ length (b_records b) = cap) ->
  check_batch cap e is_last b = Some (e + length (b_records b)).
Proof.
  unfold check_batch, size_ok; intros.
  assert (Hsize : (length (b_records b) <=? cap) = true)
    by (apply Nat.leb_le; auto).
  assert (Hlast : (if is_last then true
                   else length (b_records b) =? cap) = true).
  { destruct is_last eqn:Eil; [ reflexivity | ].
    apply Nat.eqb_eq.
    destruct H3 as [Hcontra | Heq]; [ discriminate | exact Heq ]. }
  assert (Hcs : (b_checksum b =? checksum (b_records b)) = true)
    by (apply Nat.eqb_eq; auto).
  assert (Hst : (b_start b =? e) = true) by (apply Nat.eqb_eq; auto).
  rewrite Hsize, Hlast, Hcs, Hst.
  rewrite check_records_ok; auto.
Qed.

(** 篡改校验和必被拒绝。 *)
Lemma bad_checksum_rejected {A} :
  forall cap e is_last (b : batch A),
  b_checksum b <> checksum (b_records b) ->
  check_batch cap e is_last b = None.
Proof.
  intros. unfold check_batch, size_ok.
  destruct (size_ok cap is_last b && (b_checksum b =? checksum (b_records b)))
    eqn:E.
  - apply andb_true_iff in E as [_ E2].
    apply Nat.eqb_eq in E2; contradiction.
  - unfold size_ok in E. rewrite E. reflexivity.
Qed.

(* ========== replay_stream 健全性与完备性 ========== *)

Theorem replay_sound {A} :
  forall cap e (bs : list (batch A)) out,
  replay_stream cap e bs = Some out ->
  out = concat (map (fun b => b_records b) bs) /\
  valid_from e out /\
  Forall (fun b => b_checksum b = checksum (b_records b)) bs /\
  all_but_last_full cap bs.
Proof.
  intros cap e bs.
  revert e.
  induction bs as [| b rest IH].
  - intros e out H. inversion H; repeat split; auto.
  - intros e out H.
    simpl in H.
    destruct rest as [| b2 rest2].
    + (* 最后一帧 *)
      destruct (check_batch cap e true b) as [e0|] eqn:CB; [| discriminate].
      destruct (replay_stream cap e0 []) as [l0|] eqn:RR; [| discriminate].
      assert (Hl0 : l0 = []).
      { clear CB. simpl in RR. inversion RR. reflexivity. }
      apply check_batch_sound in CB.
      destruct CB as (Hn & Hv & Hbs & Hcs & _ & Hle).
      inversion H as [Hout]. subst out.
      repeat split; simpl.
      * rewrite Hl0. rewrite app_nil_r. reflexivity.
      * rewrite Hl0. cbn. rewrite app_nil_r. exact Hv.
      * constructor; auto.
      * cbn. exact Hle.
    + (* 非最后帧 *)
      destruct (check_batch cap e false b) as [e0|] eqn:CB; [| discriminate].
      destruct (replay_stream cap e0 (b2 :: rest2)) as [l|] eqn:RR; [| discriminate].
      inversion H as [Hout]. subst out.
      apply check_batch_sound in CB.
      destruct CB as (Hn & Hv & Hbs & Hcs & Hlastcase & Hle).
      specialize (IH e0 l RR).
      destruct IH as (Heq & Hv2 & Hf2 & Hfull2).
      repeat split.
      * cbn.
        rewrite Heq.
        reflexivity.
      * apply (proj2 (valid_from_app e (b_records b) l)).
        split; [ exact Hv | ].
        rewrite <- Hn. exact Hv2.
      * constructor; auto.
      * destruct Hlastcase as [Hcontra | Hfull]; [ discriminate | exact Hfull ].
      * exact Hfull2.
Qed.

Lemma Forall_tl {A} : forall (P : batch A -> Prop) b rest,
  Forall P (b :: rest) -> Forall P rest.
Proof. intros P b rest H. inversion H; auto. Qed.

Lemma all_but_last_full_tail {A} : forall cap (b : batch A) rest,
  all_but_last_full cap (b :: rest) -> all_but_last_full cap rest.
Proof.
  intros cap b rest H.
  destruct rest as [| b2 rest2].
  - cbn in H. exact I.
  - cbn in H. exact (proj2 H).
Qed.

Lemma start_offsets_tail {A} : forall e (b : batch A) rest
  (Hoff : Forall2 (fun (x : batch A) s => b_start x = s) (b :: rest)
          (start_offsets e (map (fun x => length (b_records x)) (b :: rest)))),
  Forall2 (fun (x : batch A) s => b_start x = s) rest
          (start_offsets (e + length (b_records b))
            (map (fun x => length (b_records x)) rest)).
Proof.
  intros e b rest Hoff.
  cbn in Hoff. inversion Hoff; subst. auto.
Qed.

Theorem replay_complete {A} :
  forall cap e (bs : list (batch A)),
  valid_from e (concat (map (fun b => b_records b) bs)) ->
  Forall (fun b => b_checksum b = checksum (b_records b)) bs ->
  all_but_last_full cap bs ->
  Forall2 (fun b s => b_start b = s) bs
          (start_offsets e (map (fun b => length (b_records b)) bs)) ->
  replay_stream cap e bs = Some (concat (map (fun b => b_records b) bs)).
Proof.
  intros cap e bs.
  revert e.
  induction bs as [| b rest IH].
  - intros e Hval Hcs Hfull Hoff. reflexivity.
  - intros e Hval Hcs Hfull Hoff.
    cbn [replay_stream].
    set (tail_concat := concat (map (fun x => b_records x) rest)).
    assert (Hsplit : valid_from e (b_records b) /\ valid_from (e + length (b_records b)) tail_concat).
    { apply (proj1 (valid_from_app e (b_records b) tail_concat)).
      cbn in Hval. exact Hval. }
    destruct Hsplit as (Hvalb & Hvalrest).
    set (is_last := match rest with [] => true | _ => false end).
    assert (Hlen_ok : length (b_records b) <= cap).
    { destruct rest as [| b2 rest2].
      - cbn in Hfull. exact Hfull.
      - cbn in Hfull. apply Nat.eq_le_incl. exact (proj1 Hfull). }
    assert (Hlast_cond : is_last = true \/ length (b_records b) = cap).
    { unfold is_last. destruct rest as [| b2 rest2].
      - left; reflexivity.
      - right; cbn in Hfull; exact (proj1 Hfull). }
    assert (Hbs : b_start b = e).
    { cbn in Hoff. inversion Hoff; subst; auto. }
    assert (Hcb : check_batch cap e is_last b
                  = Some (e + length (b_records b))).
    { apply check_batch_complete with (b := b).
      - exact Hvalb.
      - exact Hbs.
      - inversion Hcs; auto.
      - exact Hlen_ok.
      - exact Hlast_cond. }
    rewrite Hcb.
    set (e' := e + length (b_records b)).
    rewrite (IH e' Hvalrest
               (Forall_tl Hcs)
               (all_but_last_full_tail cap b rest Hfull)
               (@start_offsets_tail A e b rest Hoff)).
    reflexivity.
Qed.

(** 驱动循环即 replay_stream 的单帧分解（OCaml 驱动按此递归逐帧读盘）。 *)
Lemma replay_driver_decomposition {A} :
  forall cap e (bs : list (batch A)),
  replay_stream cap e bs =
    match bs with
    | [] => Some []
    | b :: rest =>
        match check_batch cap e (match rest with [] => true | _ => false end) b with
        | None => None
        | Some e' =>
            match replay_stream cap e' rest with
            | None => None
            | Some rs => Some (b_records b ++ rs)
            end
        end
    end.
Proof. intros; destruct bs; auto. Qed.

(** 前缀 bs 中每批都满时，把结构性质延伸到追加的尾帧列表。 *)
Lemma all_but_last_full_app {A} : forall cap (bs ts : list (batch A)),
  Forall (fun b => length (b_records b) = cap) bs ->
  all_but_last_full cap ts ->
  all_but_last_full cap (bs ++ ts).
Proof.
  intros cap bs ts Hf.
  induction Hf as [| bx rxs Hbx Hrest IH].
  - cbn. intro Ht. exact Ht.
  - intro Ht. cbn [all_but_last_full app].
    destruct (rxs ++ ts) as [| y ys].
    + rewrite Hbx. apply Nat.le_refl.
    + split; [exact Hbx |]. exact (IH Ht).
Qed.

(** 偏移序列在帧列表拼接处的分解：后半段从“前缀长度之和”处继续。 *)
Lemma start_offsets_app : forall e (s1 s2 : list nat),
  start_offsets e (s1 ++ s2) =
  start_offsets e s1 ++
    start_offsets (e + fold_right Nat.add 0 s1) s2.
Proof.
  intros e s1 s2. revert e.
  induction s1 as [| n s1 IH]; intros e0.
  - cbn. f_equal. lia.
  - cbn. rewrite (IH (e0 + n)).
    replace (e0 + n + fold_right Nat.add 0 s1)
       with (e0 + (n + fold_right Nat.add 0 s1)) by lia.
    reflexivity.
Qed.

(** 折叠结束时，已落盘计数 emitted' 恰为所有落盘批长度之和。 *)
Lemma run_emitted_sum {A} :
  forall start emitted (m : machine A) (rs : list (record A)) m' bs k,
  m_inv start emitted m -> valid_from (m_next m) rs ->
  run_machine m rs = (m', bs, k) ->
  exists emitted', m_inv start emitted' m' /\
    emitted' = emitted +
      fold_right Nat.add 0 (map (fun b => length (b_records b)) bs).
Proof.
  intros start emitted m rs. revert emitted m.
  induction rs as [| r rest IH].
  - intros em m0 m' bs k Hinv Hval ERUN.
    cbn in ERUN. inversion ERUN; subst.
    exists em. split; [exact Hinv |]. cbn. lia.
  - intros em m0 m' bs k Hinv Hval ERUN.
    cbn in Hval. destruct Hval as [Hr Hv].
    remember (machine_step m0 r) as res.
    destruct res as [m1 o|].
    + assert (Eacc : machine_step m0 r = MAccepted m1 o) by exact (eq_sym Heqres).
      apply machine_step_accept with (start := start) (emitted := em) in Eacc;
        [| exact Hinv].
      destruct Eacc as (_ & Hinv1 & Hout).
      set (fl := match o with Some b => length (b_records b) | None => 0 end).
      assert (Hn1 : m_next m1 = S (m_next m0))
        by exact (@accept_step_next A start em m0 m1 r o Hinv (eq_sym Heqres)).
      assert (Hvr : valid_from (m_next m1) rest) by (rewrite Hn1; exact Hv).
      destruct (run_machine m1 rest) as ((m2, bs0), k0) eqn:ESUB.
      destruct (IH (em + fl) m1 m2 bs0 k0 Hinv1 Hvr ESUB)
        as (em2 & Hinv2 & Heq).
      cbn in ERUN. rewrite <- Heqres in ERUN. cbn in ERUN.
      rewrite ESUB in ERUN. cbn in ERUN.
      injection ERUN as Hm2 Hbs Hk. subst m'.
      exists em2. split; [exact Hinv2 |].
      destruct o as [b|].
      * destruct Hout as (Hlen & _ & _).
        cbn in Hbs. rewrite <- Hbs. cbn [map fold_right].
        unfold fl in Heq. lia.
      * cbn in Hbs. rewrite <- Hbs. cbn [map fold_right].
        unfold fl in Heq. lia.
    + exfalso. symmetry in Heqres.
      apply machine_step_reject in Heqres as [_ Hne]. apply Hne. exact Hr.
Qed.

(** 关闭尾帧（暂存批 ++ 当前槽余量）的结构性：除末帧外都满，且偏移紧随
  start + emitted。 *)
Lemma close_tail_wellformed {A} :
  forall start cap emitted (m : machine A) m_closed tail,
  m_inv start emitted m -> m_cap m = cap ->
  machine_close m = (m_closed, tail) ->
  all_but_last_full cap tail /\
  Forall2 (fun (b : batch A) s => b_start b = s) tail
          (start_offsets (start + emitted)
            (map (fun b => length (b_records b)) tail)).
Proof.
  intros start cap emitted m m_closed tail Hinv Hcap ECL.
  destruct Hinv as [Hpos Hcur Hstg Hnxt _ _].
  unfold machine_close in ECL.
  set (rem :=
        match rev (m_cur m) with
        | [] => []
        | _  => [mkBatch (m_next m - length (rev (m_cur m)))
                   (rev (m_cur m)) (checksum (rev (m_cur m)))]
        end).
  set (staged :=
        match m_staged m with Some b => [b] | None => [] end).
  assert (Ht : tail = staged ++ rem) by (injection ECL; auto).
  rewrite Ht.
  destruct (m_staged m) as [b|] eqn:ST.
  + (* 有暂存满批 *)
    destruct Hstg as (Hlen & Hbstart & _).
    destruct (rev (m_cur m)) as [| rc rcs] eqn:RC.
    * (* 当前槽为空：tail = [b] *)
      cbn in ST. cbn [staged rem app].
      split.
      -- cbn [all_but_last_full]. rewrite Hlen, Hcap. apply Nat.le_refl.
      -- cbn [start_offsets map]. apply Forall2_cons; [| apply Forall2_nil].
         exact Hbstart.
    * (* 当前槽有余量：tail = [b; rem]，rem 起始号 = start+emitted+cap *)
      cbn [staged rem app].
      assert (Hle : length (rc :: rcs) <= cap).
      { apply Nat.lt_le_incl. rewrite <- Hcap.
        assert (Eq : length (rc :: rcs) = length (m_cur m))
          by (rewrite <- RC; rewrite rev_length; reflexivity).
        rewrite Eq. exact Hcur. }
      split.
      -- cbn. split.
         ++ rewrite Hlen, Hcap. reflexivity.
         ++ exact Hle.
      -- cbn [start_offsets map].
         apply Forall2_cons; [exact Hbstart |].
         apply Forall2_cons; [| apply Forall2_nil].
         cbn [b_start].
         assert (Hn2 : m_next m = start + emitted
                          + length (m_cur m) + length (b_records b)).
         { rewrite Hnxt. cbn. rewrite Hlen. lia. }
         assert (Eqn2 : length (m_cur m) = length (rc :: rcs))
           by (rewrite <- RC; rewrite rev_length; reflexivity).
         assert (Hoff2 : m_next m - length (rc :: rcs)
                           = start + emitted + length (b_records b)).
         { rewrite <- Eqn2. lia. }
         exact Hoff2.
  + (* 无暂存批 *)
    destruct (rev (m_cur m)) as [| rc rcs] eqn:RC.
    * (* 当前槽为空：tail = [] *)
      cbn [staged rem app].
      split; [exact I | apply Forall2_nil].
    * (* 当前槽有余量：tail = [rem]，起始号 = start + emitted *)
      cbn [staged rem app].
      assert (Hle : length (rc :: rcs) <= cap).
      { apply Nat.lt_le_incl. rewrite <- Hcap.
        assert (Eq : length (rc :: rcs) = length (m_cur m))
          by (rewrite <- RC; rewrite rev_length; reflexivity).
        rewrite Eq. exact Hcur. }
      split.
      -- cbn. exact Hle.
      -- cbn [start_offsets map]. apply Forall2_cons; [| apply Forall2_nil].
         cbn [b_start].
         assert (Hn3 : m_next m = start + emitted + length (m_cur m)).
         { rewrite Hnxt. cbn. lia. }
         assert (Eqn3 : length (m_cur m) = length (rc :: rcs))
           by (rewrite <- RC; rewrite rev_length; reflexivity).
         rewrite <- Eqn3. lia.
Qed.

(* ========== 机器产物必通过重放，并重建原序列 ========== *)

Lemma machine_output_wellformed {A} :
  forall start cap (rs : list (record A)) m bs k m_closed tail,
  0 < cap -> valid_from start rs ->
  run_machine (init_machine cap start) rs = (m, bs, k) ->
  machine_close m = (m_closed, tail) ->
  Forall (fun b => b_checksum b = checksum (b_records b)) (bs ++ tail) /\
  all_but_last_full cap (bs ++ tail) /\
  Forall2 (fun b s => b_start b = s) (bs ++ tail)
          (start_offsets start (map (fun b => length (b_records b)) (bs ++ tail))).
Proof.
  intros start cap rs m bs k m_closed tail Hpos Hval ERUN ECL.
  set (m0 := @init_machine A cap start).
  assert (Hinv0 := @init_inv A cap start Hpos).
  (* 落盘批 bs 的结构：满批、校验和、起始偏移（基址 start + 0）。 *)
  assert (Hstruct := @run_output_struct A start 0 m0 rs Hinv0 Hval).
  cbv zeta in Hstruct.
  unfold m0 in Hstruct.
  rewrite ERUN in Hstruct. cbn in Hstruct.
  destruct Hstruct as (Hfull_bs0 & Hcs_bs & Hoff_bs0).
  assert (Hmult0 : exists t, 0 = t * m_cap m0).
  { exists 0. reflexivity. }
  assert (Hcapm : m_cap m = cap).
  { assert (Hce := @run_cap_and_emitted A start 0 m0 rs m bs k
                      Hinv0 Hval Hmult0 ERUN).
    destruct Hce as (Hcap' & _). exact Hcap'. }
  assert (Hfull_bs : Forall (fun b => length (b_records b) = cap) bs).
  { exact Hfull_bs0. }
  (* emitted' 不变量，以及“emitted' = bs 各批长度之和”。 *)
  assert (Hemsum := @run_emitted_sum A start 0 m0 rs m bs k Hinv0 Hval ERUN).
  destruct Hemsum as (em' & Hinv' & Hsum).
  (* 尾帧 tail 的校验和与结构。 *)
  assert (Hcs_tail0 := @close_checksums A start em' m Hinv').
  assert (Hcs_tail : Forall (fun b => b_checksum b = checksum (b_records b)) tail).
  { replace tail with (snd (machine_close m))
      by (injection ECL; intros; auto).
    exact Hcs_tail0. }
  assert (Htwf := @close_tail_wellformed A start cap em' m m_closed tail
                      Hinv' Hcapm ECL).
  destruct Htwf as (Hfull_tail & Hoff_tail).
  (* 1) 校验和：bs 与 tail 分别成立，Forall_app 合并。 *)
  assert (Hcs_all : Forall (fun b => b_checksum b = checksum (b_records b))
                           (bs ++ tail)).
  { apply (proj2 (Forall_app _ _ _)). split; [exact Hcs_bs | exact Hcs_tail]. }
  (* 2) all_but_last_full：bs 全满，tail 末帧可短。 *)
  assert (Hfull_all : all_but_last_full cap (bs ++ tail))
    by exact (@all_but_last_full_app A cap bs tail Hfull_bs Hfull_tail).
  (* 3) 起始偏移：bs 与 tail 的偏移在拼接处衔接。 *)
  assert (Hoff_bs : Forall2 (fun (b : batch A) s => b_start b = s) bs
          (start_offsets start (map (fun b => length (b_records b)) bs))).
  { replace (start + 0) with start in Hoff_bs0 by lia. exact Hoff_bs0. }
  set (sizes_bs := map (fun b => length (b_records b)) bs).
  set (sizes_tail := map (fun b => length (b_records b)) tail).
  assert (Hmap : map (fun b => length (b_records b)) (bs ++ tail)
           = sizes_bs ++ sizes_tail)
    by (rewrite map_app; reflexivity).
  assert (Hfold : fold_right Nat.add 0 sizes_bs = em').
  { unfold sizes_bs.
    replace (fold_right Nat.add 0 (map (fun b => length (b_records b)) bs))
       with (0 + fold_right Nat.add 0 (map (fun b => length (b_records b)) bs))
         by lia.
    rewrite <- Hsum. reflexivity. }
  assert (Hbase : start + fold_right Nat.add 0 sizes_bs = start + em')
    by (rewrite Hfold; reflexivity).
  assert (Hoff_tail2 : Forall2 (fun (b : batch A) s => b_start b = s) tail
            (start_offsets (start + fold_right Nat.add 0 sizes_bs) sizes_tail)).
  { rewrite Hbase. exact Hoff_tail. }
  assert (Hoff_all : Forall2 (fun (b : batch A) s => b_start b = s)
                       (bs ++ tail)
          (start_offsets start (map (fun b => length (b_records b)) (bs ++ tail)))).
  { rewrite Hmap.
    rewrite (@start_offsets_app start sizes_bs sizes_tail).
    apply (@Forall2_app _ _ (fun (b : batch A) s => b_start b = s))
      with (l1 := bs) (l2 := tail);
      [ exact Hoff_bs | exact Hoff_tail2 ]. }
  exact (conj Hcs_all (conj Hfull_all Hoff_all)).
Qed.

Theorem replay_accepts_machine_output {A} :
  forall start cap (rs : list (record A)),
  0 < cap -> valid_from start rs ->
  forall m bs k m_closed tail,
  run_machine (init_machine cap start) rs = (m, bs, k) ->
  machine_close m = (m_closed, tail) ->
  replay_stream cap start (bs ++ tail) = Some rs.
Proof.
  intros start cap rs H H0 m bs k m_closed tail ERUN ECL.
  assert (Hwf := @machine_output_wellformed A start cap rs m bs k m_closed tail
                   H H0 ERUN ECL).
  assert (Hrt := @machine_roundtrip A start cap rs H H0).
  cbv zeta in Hrt.
  replace (run_machine (init_machine cap start) rs) with (m, bs, k) in Hrt
    by exact ERUN.
  replace (machine_close m) with (m_closed, tail) in Hrt by exact ECL.
  destruct Hwf as (Hcs2 & Hfull & Hoff).
  destruct Hrt as (_ & Heq & _ & Hcs).
  rewrite <- Heq.
  apply replay_complete with (e := start).
  - rewrite Heq. exact H0.
  - exact Hcs.
  - exact Hfull.
  - exact Hoff.
Qed.

(* ========== 提取到 OCaml（nat 映射为原生 int） ========== *)

Require Import ExtrOcamlNatInt.

Extraction Language OCaml.

(* 把 Coq 列表原语映射到 OCaml 标准库原生实现。
   只改变运行时性能（length/rev/app/map/fold_left 从提取出的递归定义变为
   Stdlib 线性原语），不改变任何被证明的函数行为。算术原语（Nat.eqb、
   Nat.leb、加乘减）已由 ExtrOcamlNatInt 正确映射为原生 int 运算，
   此处不再重复声明以免覆盖库的内联映射。 *)
Extract Inlined Constant length => "Stdlib.List.length".
Extract Inlined Constant app    => "Stdlib.List.append".
Extract Inlined Constant rev    => "Stdlib.List.rev".
Extract Inlined Constant map    => "Stdlib.List.map".
Extract Inlined Constant fold_left => "(fun f l a0 -> Stdlib.List.fold_left f a0 l)".
(* “=?”/“<=?” 记号解析到 Init.Nat.eqb/leb（因 Require Import Nat 遮蔽了
   ExtrOcamlNatInt 对别名 Nat.eqb 的内联），显式对 Init.Nat 原名声明，
   否则会提取成 O(n) 的递归 Peano 比较，使整段处理退化为二次复杂度。 *)
Extract Inlined Constant Init.Nat.eqb => "(=)".
Extract Inlined Constant Init.Nat.leb => "(<=)".

Extraction "extracted/batch_core.ml"
  init_machine machine_step machine_close m_size
  mkRecord rsn rpayload
  mkBatch b_start b_records b_checksum
  checksum check_records check_batch replay_stream
  m_next m_cap m_cur m_staged.
