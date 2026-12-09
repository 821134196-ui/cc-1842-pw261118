(* test_batches.ml — 边界与正确性测试（不依赖大内存，纯功能验证）。

覆盖需求：
1. 末条恰好填满一批（exact fill）。
2. 末条重复（duplicate）被拒绝，有效前缀可恢复，下一批起始号不变。
3. 末条无效/跳号（invalid/skip）被拒绝，同样保持起始号。
4. 拒绝后有效前缀仍可恢复并继续。
5. 校验和被篡改的帧在重放时被拒绝。
6. 切分再合并与原序列逐记录等价（机器产物可被重放核接受）。
7. 任意时刻工作集 <= 2 * 容量。 *)

open Batch_core
open Driver

let cap = 3
let start = 10

let rec sn n = { rsn = n; rpayload = n }

(* 收集落盘批次（小规模测试才允许在内存里持有全部批次）。
   feed 阶段落盘的批次进 sink；close 的尾帧单独返回（不让其重复进 sink）。 *)
let collect_assemble records =
  let asm = make_assembler cap start in
  let sink = ref [] in
  let emit b = sink := b :: !sink in
  List.iter (fun r -> ignore (feed asm emit r)) records;
  let tail = close asm (fun _ -> ()) in
  let batches = List.rev !sink in
  (asm, batches, tail)

let concat_records batches =
  List.fold_left (fun acc b -> List.append acc b.b_records) [] batches

let failures = ref 0
let check name cond =
  if cond then
    Printf.printf "  [PASS] %s\n" name
  else begin
    Printf.printf "  [FAIL] %s\n" name;
    incr failures
  end

(* 1) 恰好填满：9 条、容量 3 => 运行期落盘 2 批，关闭时暂存槽再给出最后
   一个满批；当前槽清空（exact_fill_no_tail：m_cur = []），无短帧。 *)
let test_exact_fill () =
  Printf.printf "exact fill (last record fills a batch):\n";
  let records = List.init 9 (fun i -> sn (start + i)) in
  let (asm, batches, tail) = collect_assemble records in
  let all_batches = List.append batches tail in
  check "two batches flushed during run" (List.length batches = 2);
  check "final full batch released at close" (List.length tail = 1);
  check "three full batches total" (List.length all_batches = 3);
  check "current slot emptied (m_cur = [])" (List.length (m_cur asm.a_m) = 0);
  check "all batches at capacity"
    (List.for_all (fun b -> List.length b.b_records = cap) all_batches);
  check "round-trip equals input" (concat_records all_batches = records);
  check "next sn advanced by length"
    (m_next asm.a_m = start + List.length records)

(* 2) 末条重复：合法前缀 9 条，第 10 条重复最后一个序号。 *)
let test_trailing_duplicate () =
  Printf.printf "trailing duplicate:\n";
  let good = List.init 9 (fun i -> sn (start + i)) in
  let dup = sn (start + 8) in                 (* 与最后一条同号 *)
  let asm = make_assembler cap start in
  let sink = ref [] in
  let emit b = sink := b :: !sink in
  List.iter (fun r -> ignore (feed asm emit r)) good;
  let next_before = m_next asm.a_m in
  let m_before = asm.a_m in
  let accepted = feed asm emit dup in
  check "duplicate rejected" (accepted = false);
  check "machine unchanged on reject" (asm.a_m = m_before);
  check "next batch start sn unchanged" (m_next asm.a_m = next_before);
  check "reject counter incremented" (asm.rejected = 1);
  check "valid prefix recoverable (9 accepted)" (asm.accepted = 9);
  (* 拒绝后继续喂入正确的下一条，应被接受且序号接得上。 *)
  let ok_next = feed asm emit (sn next_before) in
  check "stream resumes after reject" ok_next;
  check "next sn advances once more" (m_next asm.a_m = next_before + 1)

(* 3) 末条跳号：合法前缀后给出一个过大的序号。 *)
let test_trailing_invalid () =
  Printf.printf "trailing invalid (skipped sn):\n";
  let good = List.init 7 (fun i -> sn (start + i)) in
  let bad = sn (start + 100) in               (* 跳号 *)
  let asm = make_assembler cap start in
  let sink = ref [] in
  let emit b = sink := b :: !sink in
  List.iter (fun r -> ignore (feed asm emit r)) good;
  let next_before = m_next asm.a_m in
  let m_before = asm.a_m in
  let accepted = feed asm emit bad in
  check "skipped sn rejected" (accepted = false);
  check "machine unchanged on reject" (asm.a_m = m_before);
  check "next batch start sn unchanged" (m_next asm.a_m = next_before);
  check "valid prefix recoverable (7 accepted)" (asm.accepted = 7);
  ignore (close asm emit)

(* 4) 拒绝不改变下一批起始号，且有效前缀可完整重放。 *)
let test_prefix_replay () =
  Printf.printf "valid-prefix recovery + replay:\n";
  let good = List.init 10 (fun i -> sn (start + i)) in   (* 3*3 + 1 余量 *)
  let (asm, batches, tail) = collect_assemble good in
  let all_batches = List.append batches tail in
  let total = List.length all_batches in
  let arr = Array.of_list all_batches in
  let final_expected =
    replay_streaming cap start total (fun i -> arr.(i)) in
  check "streaming replay reaches start+length"
    (final_expected = start + List.length good);
  check "concat reconstructs input"
    (concat_records all_batches = good);
  (* 已验证内核的 replay_stream 给出同样结论（Some 原序列）。 *)
  (match replay_stream cap start all_batches with
   | Some rs -> check "kernel replay_stream = Some input" (rs = good)
   | None -> check "kernel replay_stream = Some input" false);
  ignore asm

(* 5) 校验和篡改：重放必须拒绝。 *)
let test_tampered_checksum () =
  Printf.printf "checksum tamper rejection:\n";
  let good = List.init 6 (fun i -> sn (start + i)) in
  let (_asm, batches, tail) = collect_assemble good in
  let all_batches = List.append batches tail in
  let tampered =
    match all_batches with
    | b :: rest ->
        { b with b_checksum = b.b_checksum + 1 } :: rest
    | [] -> failwith "expected at least one batch" in
  match replay_stream cap start tampered with
  | None -> check "tampered checksum rejected" true
  | Some _ -> check "tampered checksum rejected" false

(* 6) 工作集上界：对每条输入断言 live <= 2*cap。 *)
let test_working_set_bound () =
  Printf.printf "working-set bound (live <= 2*cap):\n";
  let records = List.init 50 (fun i -> sn (start + i)) in
  let asm = make_assembler cap start in
  let max_live = ref 0 in
  let emit b = ignore b in
  let ok = ref true in
  List.iter (fun r ->
      ignore (feed asm emit r);
      let live = check_working_set asm in   (* 违例即 failwith *)
      max_live := max !max_live live) records;
  ignore (close asm emit);
  check "never exceeded two-batch working set" !ok;
  check "peak live <= 2*cap" (!max_live <= 2 * cap);
  Printf.printf "    (peak live records = %d, bound = %d)\n"
    !max_live (2 * cap)

let () =
  Printf.printf "Running boundary/correctness tests (cap=%d)...\n" cap;
  test_exact_fill ();
  test_trailing_duplicate ();
  test_trailing_invalid ();
  test_prefix_replay ();
  test_tampered_checksum ();
  test_working_set_bound ();
  if !failures = 0 then begin
    Printf.printf "All tests passed.\n";
    exit 0
  end else begin
    Printf.printf "%d test(s) FAILED.\n" !failures;
    exit 1
  end
