# 批次组装器与重放检查器（Coq 形式化 + OCaml 提取）

本交付实现一个**双槽流式**批次组装器与其重放检查器：记录按单调序号喂入，
满容量即组装成一批并“落盘”，序号不匹配（重复 / 跳号）的记录被原样拒绝；
关闭时把驻留内容打包为尾帧。重放侧逐帧校验容量、序号连续性与校验和，
并能重建原序列。

所有核心判定都在 Coq 中证明（**零 `admit`/`Admitted`**），再提取为 OCaml，
驱动层只做流式 I/O 外壳，不重写任何已被证明的逻辑。

## 目录

| 文件 | 作用 |
| --- | --- |
| `BatchCore.v` | 形式化核心：记录/批次/双槽机器、转移、关闭、重放核，及全部证明 |
| `extracted/batch_core.ml{,i}` | 从 `BatchCore.v` 提取的 OCaml 内核（由 coqc 重新生成） |
| `driver.ml` | 流式组装/重放驱动（逐记录喂入、逐批 emit、逐帧检查） |
| `test_batches.ml` | 边界与正确性测试 |
| `benchmark.ml` | 百万记录内存/性能基准（硬断言峰值 < 128 MiB） |
| `build.sh` / `Makefile` | 构建（无 dune，直接 ocamlopt + coqc） |

## 构建与运行

```bash
./build.sh            # Coq 验证 + 提取 + OCaml 编译
./test_batches        # 边界/正确性测试（全 PASS）
./benchmark           # 默认 1,000,000 条、cap=1000
./benchmark 1000000 1000   # 可显式给 记录数 容量
```

## 需求与对应证明/测试

### 1. 末条记录的三种边界：重复、无效（跳号）、恰好填满

- 重复 / 跳号：`machine_step` 序号不匹配即返回 `MRejected m`（机器原样）。
  - `Theorem reject_keeps_machine`：拒绝不改变机器状态。
  - `Corollary reject_preserves_next_sn`：拒绝不改变下一个期望序号。
  - `Theorem prefix_recoverable`：合法前缀之后的非法记录必被拒绝，前缀状态可恢复。
- 恰好填满：满批转入暂存槽、当前槽清空。
  - `Corollary exact_fill_no_tail`：合法输入且长度为容量整数倍时，结束后
    `m_cur = []`（注意最后一个满批在关闭前驻留于暂存槽，关闭时落盘）。
- 测试：`test_batches.ml` 的 `test_exact_fill`、`test_trailing_duplicate`、
  `test_trailing_invalid`。

### 2. 拒绝无效输入时，有效前缀可恢复且不改变下一批起始号

- `prefix_recoverable` + `reject_preserves_next_sn` 在 Coq 层证明；
  驱动测试 `test_trailing_duplicate` / `test_trailing_invalid` 断言拒绝前后
  机器相等、`m_next` 不变、已接受计数不变，并验证拒绝后能正确续流。

### 3. 合法切分再合并与原序列等价

- `Theorem machine_roundtrip`：合法序列经组装-关闭后，所有批次记录拼接
  `concat (map b_records (bs ++ tail)) = rs`，且接受计数 = 输入长度、
  `m_next = start + length`、每批校验和正确。
- `Theorem replay_accepts_machine_output`：机器产物必被重放核接受并重建原序列。
- `Theorem replay_sound` / `replay_complete`：重放核的可靠性与完备性。

### 4. 百万记录只保留两批工作集，峰值 < 128 MiB

- `Theorem working_set_bound`：任意时刻驻留记录数 `m_size <= 2 * cap`
  （当前槽严格小于一批 + 至多一个暂存满批）。
- 驱动逐批 `emit` 后即释放，不累积历史批次；记录按需生成，不持有输入列表。
- `benchmark.ml` 在循环内对每一步硬检查 `m_size` 上界（违例即失败），
  并读取 Linux `/proc/self/status` 的 **VmHWM** 硬断言峰值常驻内存 < 128 MiB。

实测（cap=1000，1,000,000 条）：

```
accepted=1000000 rejected=0 batches=1001
peak live records in machine = 1999 (bound 2*cap=2000)
assemble time ≈ 2.1 s, replay time ≈ 0.01 s
VmHWM peak RSS ≈ 5.5 MiB (limit 128 MiB)  -> OK
```

峰值驻留记录恒为 `2*cap - 1`，与总记录数无关；峰值 RSS 也与记录数几乎无关，
因此“只保留两批工作集”在百万规模下成立。

## 性能模型说明（重要）

为保证提取代码与被证明的 Coq 函数**逐行同构**，机器单步 `machine_step` 直接
使用 Coq 的 `List.length` 判断当前槽是否填满，因此单步对当前槽做一次线性计数，
组装阶段复杂度为 **O(n · cap)**（每个容量为 cap 的批付出 1+2+…+cap）。
这不影响**内存**上界（始终两批，与 n 无关），只影响大 cap 下的 CPU 时间。
基准默认取 `cap=1000`：百万记录约 2 秒、峰值约 5.5 MiB，同时满足两批驻留与
128 MiB 限制。可用 `./benchmark <n> <cap>` 观测不同容量的表现。

## 提取到原生 OCaml 原语

`BatchCore.v` 末尾的 extraction 指令把列表原语映射到 `Stdlib.List.*`、把
`Init.Nat.eqb/leb` 映射到原生 `(=)/(<=)`，避免提取出二次复杂度的 Peano
递归比较；这些只改变运行时表示，不改变任何被证明的函数行为。
