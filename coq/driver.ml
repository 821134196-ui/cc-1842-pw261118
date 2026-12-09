(* driver.ml — 基于已验证内核 Batch_core 的流式组装/重放驱动。

设计要点：
- 完全复用提取出的机器转移 machine_step、关闭 machine_close 与单帧检查
  check_batch；本文件只负责“逐记录喂入 / 逐批落盘 / 逐批读盘”的流式外壳，
  不重新实现任何已被证明的判定逻辑。
- 组装器维护一个 O(1) 整型计数 cur_len 镜像当前槽长度，避免对提取出的线性
  List.length 反复计数。它只依据机器转移后当前槽“是否为空”更新（列表空判断是
  O(1)）：槽被填满转入暂存槽 => 归 0，否则 +1，与内核状态严格同构、不漂移。
- 工作集恒为“当前槽 + 至多一个暂存满批”，即两批；每产出一个满批即交给
  emit 回调（生产中对应写盘），不在内存里累积历史批次。
- 重放侧逐帧读取（每帧用完即释放），只用一个期望序号游标，不重建全序列。 *)

open Batch_core

(* ---- 组装器 ---- *)

type 'a assembler =
  { mutable a_m      : 'a machine
  ; mutable cur_len  : int            (* = List.length (m_cur a_m)，O(1) 缓存 *)
  ; mutable emitted  : int            (* 已落盘记录数（用于自检偏移） *)
  ; mutable accepted : int            (* 已接受记录数 *)
  ; mutable rejected : int            (* 被拒绝记录数 *)
  }

let make_assembler cap start =
  { a_m      = init_machine cap start
  ; cur_len  = 0
  ; emitted  = 0
  ; accepted = 0
  ; rejected = 0 }

(* 喂入一条记录；返回该步是否被接受。满批时通过 emit 回调落盘。
   拒绝时机器状态原样返回：有效前缀与下一批起始号均不变。 *)
let feed asm emit r =
  match machine_step asm.a_m r with
  | MRejected m' ->
      (* 内核保证 m' == asm.a_m；这里直接保留，杜绝任何漂移。 *)
      asm.a_m <- m';
      asm.rejected <- asm.rejected + 1;
      false
  | MAccepted (m', out) ->
      asm.a_m <- m';
      asm.accepted <- asm.accepted + 1;
      (match out with
       | Some b ->
          (* 旧暂存批落盘（暂存槽此前已满）。 *)
          emit b;
          asm.emitted <- asm.emitted + List.length b.b_records
       | None -> ());
      (* 当前槽长度以“机器转移后当前槽是否为空”为准，这是 O(1) 的
         列表空判断，且与内核状态严格同构：
         - 本步把当前槽填满并转入暂存 => 机器当前槽为空 => 长度 0；
         - 否则当前槽恰好多一条 => 长度 +1。
         注意首次填满时 out 仍是 None（新批进入空暂存槽，尚无旧批可落盘），
         因此绝不能用 out 来判断当前槽是否被清空。 *)
      asm.cur_len <-
        (match m_cur m' with
         | [] -> 0
         | _ -> asm.cur_len + 1);
      true

(* 关闭：暂存批先落盘，当前槽余量打包为最后一帧（可能为空列表）。
   返回尾帧列表（0、1 或 2 帧）。 *)
let close asm emit =
  let (_m_closed, tail) = machine_close asm.a_m in
  List.iter (fun b ->
      emit b;
      asm.emitted <- asm.emitted + List.length b.b_records) tail;
  tail

(* 运行期不变量自检：驻留记录数 <= 2 * 容量（两批工作集）。
   使用 O(1) 缓存计数 cur_len；暂存槽若存在则恰为一个满批（cap 条）。 *)
let check_working_set asm =
  let cap = m_cap asm.a_m in
  let staged_len =
    match m_staged asm.a_m with
    | Some b -> List.length b.b_records   (* 满批，长度 = cap；仅在 flush 时出现 *)
    | None -> 0 in
  let live = asm.cur_len + staged_len in
  if live > 2 * cap then
    failwith (Printf.sprintf
      "working set violated: live=%d > 2*cap=%d" live (2 * cap));
  live

(* ---- 流式重放检查器 ----

   逐帧消费：每读入一帧就用已验证的 check_batch 检查，立刻释放。
   expected 为下一期望序号；idx 用于判断是否末帧（由调用方提供总数
   total_batches）。返回新的期望序号，或在检查失败时抛异常。 *)

type replay_error =
  | Bad_batch of { index : int; b_start : int; expected : int }

exception Replay_failure of replay_error

let check_one_batch cap expected is_last b =
  match check_batch cap expected is_last b with
  | Some expected' -> expected'
  | None ->
      raise (Replay_failure
               (Bad_batch { index = -1; b_start = b.b_start; expected }))

(* 纯函数式流式重放：fold 风格，frames 由调用方逐帧惰性产出。
   不拼接记录列表；只核对序号连续性、容量与校验和，返回最终期望序号。 *)
let replay_streaming cap start total_batches next_batch =
  let rec loop expected i =
    if i = total_batches then expected
    else
      let b = next_batch i in
      let is_last = (i + 1 = total_batches) in
      let expected' = check_one_batch cap expected is_last b in
      loop expected' (i + 1)
  in
  loop start 0
