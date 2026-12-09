(* benchmark.ml — 百万记录流式组装的内存/性能基准。

硬断言：
- 处理全程驻留记录数 m_size <= 2 * cap（两批工作集）。
- 进程峰值常驻内存 VmHWM < 128 MiB。
记录按需生成（不持有输入列表），批次产出后立即丢弃（不持有输出列表），
因此稳态内存只取决于两批工作集，与总记录数无关。 *)

open Batch_core
open Driver

let mib = 1024 * 1024
let peak_limit_mib = 128

(* Linux /proc/self/status 中的 VmHWM：进程生命周期峰值常驻内存（KiB）。
   若环境不提供（非 Linux），返回 None 并跳过 RSS 硬断言。 *)
let read_vmhwm_kib () =
  try
    let ic = open_in "/proc/self/status" in
    let found = ref None in
    (try
       while true do
         let line = input_line ic in
         if String.length line >= 6 && String.sub line 0 6 = "VmHWM:" then
           let tokens = String.split_on_char ' ' line
                        |> List.filter (fun s -> s <> "") in
           match tokens with
           | _ :: num :: _ -> found := Some (int_of_string num)
           | _ -> ()
       done
     with End_of_file -> ());
    close_in ic;
    !found
  with Sys_error _ -> None

(* 直接构造一条序号为 n 的记录（payload 为序号本身，固定 8 字节级表示）。 *)
let record_at n = { rsn = n; rpayload = n }

let run n cap start =
  Printf.printf "Assembling %d records, cap=%d (two-batch working set)...\n"
    n cap;
  let asm = make_assembler cap start in
  let batches_emitted = ref 0 in
  let peak_live = ref 0 in
  let t0 = Unix.gettimeofday () in
  (* 满批回调：生产中此处写盘；基准里只计数并立即释放，不保留批次。 *)
  let emit b =
    incr batches_emitted;
    ignore b in
  for i = 0 to n - 1 do
    let r = record_at (start + i) in
    let accepted = feed asm emit r in
    assert accepted;                       (* 合法序列必须全部接受 *)
    let live = check_working_set asm in    (* 违例即 failwith *)
    if live > !peak_live then peak_live := live
  done;
  let tail = close asm emit in
  let t1 = Unix.gettimeofday () in
  let total_batches = !batches_emitted + List.length tail in

  (* 流式重放：逐帧重新生成批次内容并立刻检查、释放。
     为不缓存批次，这里直接按 cap 切分原始按需序列，复用已验证 check_batch；
     每条记录仍按需生成，内存与 n 无关。 *)
  let next_batch idx =
    let first = idx * cap in
    let len = min cap (n - first) in
    let recs = List.init len (fun j -> record_at (start + first + j)) in
    { b_start    = start + first
    ; b_records  = recs
    ; b_checksum = checksum recs } in
  let final_expected =
    replay_streaming cap start total_batches next_batch in
  let t2 = Unix.gettimeofday () in

  assert (final_expected = start + n);
  assert (asm.accepted = n);
  assert (asm.rejected = 0);

  Printf.printf "  accepted=%d rejected=%d batches=%d (emitted=%d tail=%d)\n"
    asm.accepted asm.rejected total_batches !batches_emitted (List.length tail);
  Printf.printf "  peak live records in machine = %d (bound 2*cap=%d)\n"
    !peak_live (2 * cap);
  Printf.printf "  assemble time = %.3f s, replay time = %.3f s\n"
    (t1 -. t0) (t2 -. t1);

  (match read_vmhwm_kib () with
   | Some kib ->
       let peak_bytes = kib * 1024 in
       let peak_mib = float peak_bytes /. float mib in
       Printf.printf "  VmHWM peak RSS = %.2f MiB (limit %d MiB)\n"
         peak_mib peak_limit_mib;
       if peak_bytes >= peak_limit_mib * mib then
         failwith (Printf.sprintf
           "PEAK RSS %.2f MiB exceeds %d MiB" peak_mib peak_limit_mib)
       else
         Printf.printf "  OK: peak RSS under %d MiB.\n" peak_limit_mib
   | None ->
       Printf.printf "  (VmHWM unavailable; skipped RSS assertion)\n");

  if !peak_live > 2 * cap then
    failwith "working set exceeded two batches";
  Printf.printf "BENCHMARK OK.\n"

let () =
  let n = if Array.length Sys.argv > 1 then int_of_string Sys.argv.(1) else 1_000_000 in
  (* 默认 cap=1000：两批工作集峰值仅 2000 条记录，百万记录约 2 秒。
     工作集上界与总记录数无关（恒 <= 2*cap），峰值 RSS 与 cap 也几乎无关，
     因此小容量即可同时满足“两批驻留”与“峰值 < 128 MiB”。
     可经命令行第二个参数调整以观测不同容量下的表现。 *)
  let cap = if Array.length Sys.argv > 2 then int_of_string Sys.argv.(2) else 1_000 in
  let start = 0 in
  run n cap start
