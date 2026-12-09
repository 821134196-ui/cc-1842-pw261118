# Makefile — Coq 验证 + OCaml 提取/构建（不使用 dune）。
#
#   make verify    编译 BatchCore.v（要求零 admit）并重新提取 OCaml
#   make build     编译提取内核 + 驱动 + 测试 + 基准
#   make test      运行边界/正确性测试
#   make bench     百万记录内存基准（硬断言峰值 < 128 MiB）
#   make all       verify + build
#   make clean

COQC      ?= coqc
COQPROJECT ?= _CoqProject
OCAMLOPT  ?= ocamlopt
OCAMLDEP  ?= ocamldep

EXTRACT_DIR := extracted
KERNEL_ML   := $(EXTRACT_DIR)/batch_core.ml
KERNEL_CMX  := $(EXTRACT_DIR)/batch_core.cmx

VFILE := BatchCore.v
VO    := BatchCore.vo

BINS := test_batches benchmark

.PHONY: all verify build test bench clean

all: verify build

# ---- Coq 侧：类型检查 + 提取 ----
verify: $(VO) extract

$(VO): $(VFILE)
	$(COQC) -q $(VFILE)
	@if grep -nE '\b(admit|Admitted)\b' $(VFILE); then \
	  echo "ERROR: admits remain in $(VFILE)"; exit 1; else \
	  echo "OK: no admits in $(VFILE)"; fi

# 提取在 coqc 运行时由文件末尾的 Extraction 指令产出；确保目录存在。
extract: $(KERNEL_ML)

$(KERNEL_ML): $(VO)
	@mkdir -p $(EXTRACT_DIR)
	$(COQC) -q $(VFILE)

# ---- OCaml 侧 ----
build: $(BINS)

# 提取内核（纯 OCaml，无外部依赖）。先编译接口再编译实现。
$(KERNEL_CMX): $(KERNEL_ML)
	cd $(EXTRACT_DIR) && \
	  $(OCAMLOPT) -O2 -c batch_core.mli && \
	  $(OCAMLOPT) -O2 -c batch_core.ml

# 驱动依赖内核。
driver.cmx: driver.ml $(KERNEL_CMX)
	$(OCAMLOPT) -O2 -I $(EXTRACT_DIR) -c driver.ml

# 测试可执行文件。
test_batches: test_batches.ml driver.cmx $(KERNEL_CMX)
	$(OCAMLOPT) -O2 -I $(EXTRACT_DIR) \
	  $(KERNEL_CMX) driver.cmx test_batches.ml -o test_batches

# 基准可执行文件（需要 unix 库读取 /proc 与计时）。
benchmark: benchmark.ml driver.cmx $(KERNEL_CMX)
	$(OCAMLOPT) -O2 -I $(EXTRACT_DIR) unix.cmxa \
	  $(KERNEL_CMX) driver.cmx benchmark.ml -o benchmark

test: build
	./test_batches

bench: build
	./benchmark

clean:
	rm -f *.vo *.vos *.vok *.glob *.cmx *.cmi *.o $(BINS)
	rm -f $(EXTRACT_DIR)/*.cmx $(EXTRACT_DIR)/*.cmi $(EXTRACT_DIR)/*.o
