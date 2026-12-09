
val add : int -> int -> int

val sub : int -> int -> int



type 'a record = { rsn : int; rpayload : 'a }

val rsn : 'a1 record -> int

val rpayload : 'a1 record -> 'a1

type 'a batch = { b_start : int; b_records : 'a record list; b_checksum : int }

val b_start : 'a1 batch -> int

val b_records : 'a1 batch -> 'a1 record list

val b_checksum : 'a1 batch -> int

val checksum : 'a1 record list -> int

type 'a assembler_state = { st_next : int; st_cap : int;
                            st_cur_rev : 'a record list }

type 'a step_result =
| Accepted of 'a assembler_state * 'a batch option
| Rejected of 'a assembler_state

val asm_step : 'a1 assembler_state -> 'a1 record -> 'a1 step_result

type 'a machine = { m_next : int; m_cap : int; m_cur : 'a record list;
                    m_staged : 'a batch option }

val m_next : 'a1 machine -> int

val m_cap : 'a1 machine -> int

val m_cur : 'a1 machine -> 'a1 record list

val m_staged : 'a1 machine -> 'a1 batch option

val init_machine : int -> int -> 'a1 machine

val m_size : 'a1 machine -> int

type 'a mstep_result =
| MAccepted of 'a machine * 'a batch option
| MRejected of 'a machine

val machine_step : 'a1 machine -> 'a1 record -> 'a1 mstep_result

val machine_close : 'a1 machine -> 'a1 machine * 'a1 batch list

val check_records : int -> 'a1 record list -> int option

val size_ok : int -> bool -> 'a1 batch -> bool

val check_batch : int -> int -> bool -> 'a1 batch -> int option

val replay_stream : int -> int -> 'a1 batch list -> 'a1 record list option
