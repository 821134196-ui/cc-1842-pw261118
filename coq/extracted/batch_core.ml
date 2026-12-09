
(** val add : int -> int -> int **)

let rec add = (+)

(** val sub : int -> int -> int **)

let rec sub = fun n m -> Stdlib.max 0 (n-m)



type 'a record = { rsn : int; rpayload : 'a }

(** val rsn : 'a1 record -> int **)

let rsn r =
  r.rsn

(** val rpayload : 'a1 record -> 'a1 **)

let rpayload r =
  r.rpayload

type 'a batch = { b_start : int; b_records : 'a record list; b_checksum : int }

(** val b_start : 'a1 batch -> int **)

let b_start b =
  b.b_start

(** val b_records : 'a1 batch -> 'a1 record list **)

let b_records b =
  b.b_records

(** val b_checksum : 'a1 batch -> int **)

let b_checksum b =
  b.b_checksum

(** val checksum : 'a1 record list -> int **)

let checksum rs =
  (fun f l a0 -> Stdlib.List.fold_left f a0 l) (fun acc r -> add acc r.rsn)
    rs 0

type 'a assembler_state = { st_next : int; st_cap : int;
                            st_cur_rev : 'a record list }

type 'a step_result =
| Accepted of 'a assembler_state * 'a batch option
| Rejected of 'a assembler_state

(** val asm_step : 'a1 assembler_state -> 'a1 record -> 'a1 step_result **)

let asm_step st r =
  if (=) r.rsn st.st_next
  then let cur' = r :: st.st_cur_rev in
       let nxt = Stdlib.Int.succ st.st_next in
       if (=) (Stdlib.List.length cur') st.st_cap
       then let rs = Stdlib.List.rev cur' in
            Accepted ({ st_next = nxt; st_cap = st.st_cap; st_cur_rev = [] },
            (Some { b_start = (sub nxt st.st_cap); b_records = rs;
            b_checksum = (checksum rs) }))
       else Accepted ({ st_next = nxt; st_cap = st.st_cap; st_cur_rev =
              cur' }, None)
  else Rejected st

type 'a machine = { m_next : int; m_cap : int; m_cur : 'a record list;
                    m_staged : 'a batch option }

(** val m_next : 'a1 machine -> int **)

let m_next m =
  m.m_next

(** val m_cap : 'a1 machine -> int **)

let m_cap m =
  m.m_cap

(** val m_cur : 'a1 machine -> 'a1 record list **)

let m_cur m =
  m.m_cur

(** val m_staged : 'a1 machine -> 'a1 batch option **)

let m_staged m =
  m.m_staged

(** val init_machine : int -> int -> 'a1 machine **)

let init_machine cap start =
  { m_next = start; m_cap = cap; m_cur = []; m_staged = None }

(** val m_size : 'a1 machine -> int **)

let m_size m =
  add (Stdlib.List.length m.m_cur)
    (match m.m_staged with
     | Some b -> Stdlib.List.length b.b_records
     | None -> 0)

type 'a mstep_result =
| MAccepted of 'a machine * 'a batch option
| MRejected of 'a machine

(** val machine_step : 'a1 machine -> 'a1 record -> 'a1 mstep_result **)

let machine_step m r =
  let st = { st_next = m.m_next; st_cap = m.m_cap; st_cur_rev = m.m_cur } in
  (match asm_step st r with
   | Accepted (st', ob) ->
     let base = { m_next = st'.st_next; m_cap = m.m_cap; m_cur =
       st'.st_cur_rev; m_staged = m.m_staged }
     in
     (match ob with
      | Some b ->
        MAccepted ({ m_next = base.m_next; m_cap = m.m_cap; m_cur = [];
          m_staged = (Some b) }, m.m_staged)
      | None -> MAccepted (base, None))
   | Rejected _ -> MRejected m)

(** val machine_close : 'a1 machine -> 'a1 machine * 'a1 batch list **)

let machine_close m =
  let rs = Stdlib.List.rev m.m_cur in
  let rem =
    match rs with
    | [] -> []
    | _ :: _ ->
      { b_start = (sub m.m_next (Stdlib.List.length rs)); b_records = rs;
        b_checksum = (checksum rs) } :: []
  in
  let staged = match m.m_staged with
               | Some b -> b :: []
               | None -> [] in
  ({ m_next = m.m_next; m_cap = m.m_cap; m_cur = []; m_staged = None },
  (Stdlib.List.append staged rem))

(** val check_records : int -> 'a1 record list -> int option **)

let rec check_records expected = function
| [] -> Some expected
| r :: rest ->
  if (=) r.rsn expected
  then check_records (Stdlib.Int.succ expected) rest
  else None

(** val size_ok : int -> bool -> 'a1 batch -> bool **)

let size_ok cap is_last b =
  (&&) ((<=) (Stdlib.List.length b.b_records) cap)
    (if is_last then true else (=) (Stdlib.List.length b.b_records) cap)

(** val check_batch : int -> int -> bool -> 'a1 batch -> int option **)

let check_batch cap expected is_last b =
  let rs = b.b_records in
  if (&&) (size_ok cap is_last b) ((=) b.b_checksum (checksum rs))
  then if (=) b.b_start expected then check_records expected rs else None
  else None

(** val replay_stream :
    int -> int -> 'a1 batch list -> 'a1 record list option **)

let rec replay_stream cap expected = function
| [] -> Some []
| b :: rest ->
  let is_last = match rest with
                | [] -> true
                | _ :: _ -> false in
  (match check_batch cap expected is_last b with
   | Some expected' ->
     (match replay_stream cap expected' rest with
      | Some rs -> Some (Stdlib.List.append b.b_records rs)
      | None -> None)
   | None -> None)
