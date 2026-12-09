#!/usr/bin/env bash
# build.sh — 无 make 环境下的完整构建脚本（Coq 验证 + OCaml 提取/编译）。
set -euo pipefail

cd "$(dirname "$0")"

OPT="-O2 -I extracted"

echo "[1/4] Coq 验证 + 提取（要求零 admit）"
coqc -q BatchCore.v
if grep -nE '\b(admit|Admitted)\b' BatchCore.v; then
  echo "ERROR: admits remain in BatchCore.v" >&2
  exit 1
fi
echo "    OK: no admits"

echo "[2/4] 编译提取内核（先 .mli 后 .ml）"
( cd extracted && ocamlopt ${OPT} -c batch_core.mli && ocamlopt ${OPT} -c batch_core.ml )

echo "[3/4] 编译驱动 / 测试 / 基准"
ocamlopt ${OPT} -c driver.ml
ocamlopt ${OPT} extracted/batch_core.cmx driver.cmx test_batches.ml -o test_batches
ocamlopt ${OPT} unix.cmxa extracted/batch_core.cmx driver.cmx benchmark.ml -o benchmark

echo "[4/4] 完成。可执行：./test_batches  ./benchmark [n] [cap]"
