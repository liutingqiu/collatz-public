# 原始映射与 shortcut 的精确时钟

`ExactClock.lean` 形式化两种映射的时间对应。它不假设、也不证明全体输入
收敛。源码经过独立代理限定范围复核；公开版另以 Lean 4.19.0、`--trust=0`
从源码重建完整项目依赖，并核对每条声明的实际公理。

原始映射记为 `raw`，在奇数处取 `3n+1`；shortcut 记为 `T`，在奇数处取
`(3n+1)/2`。两者在偶数处都除以 2。定义

```text
O_t(n) = 前 t 个 shortcut 源状态中的奇数个数，
σ_t(n) = t + O_t(n)。
```

`σ_t` 在源码中名为 `rawClock t n`。每个偶源 shortcut 步消耗一个原始步，
每个奇源步消耗两个原始步，因此对所有自然数 `t,n`：

```text
raw^(σ_t(n))(n) = T^t(n)，
t ≤ σ_t(n) ≤ 2t。
```

`oddCount` 数的是源状态，不能改数端点。`rawClock_succ` 给出每次增量为
1 或 2，`rawClock_strict` 证明时钟严格增加。

## 覆盖每一个原始时刻

`raw_time_decomposition` 对任意原始时刻 `s` 构造一个 `t`，使得

```text
s = σ_t(n)，或者
s = σ_t(n)+1 且 T^t(n) 为奇数。
```

第二种情形由 `inserted_peak` 给出状态 `3T^t(n)+1`。所以证明没有只覆盖
原始轨道的一条稀疏子序列；奇步插入的峰也逐一处理。

例如 shortcut 从 3 出发为 `3→5→8→4→2→1`。首次低于起点发生在
shortcut 第 4 步，对应原始第 6 步；首次到 1 是 shortcut 第 5 步，对应
原始第 7 步。同一个数字 4 作两种步数时，状态分别是 2 和 8。

## 首次时刻的完整前提

`first_descent_exact t n` 要求给定一个实际 shortcut 首次下降时刻：

```text
每个 j<t 都有 T^j(n)≥n，且 T^t(n)<n。
```

结论是每个 `s<σ_t(n)` 都有 `raw^s(n)≥n`，而
`raw^(σ_t(n))(n)<n`。峰值不低于相应 boundary，因此无法在两个 boundary
之间更早下降。

`first_one_exact` 类似：前提是每个 `j<t` 尚未到 1、而 `T^t(n)=1`；
结论是原始轨道恰在 `σ_t(n)` 首次到 1。奇步峰不可能是 1。起点 1 的
首次到 1 时刻是 0；其 shortcut 周期为两步，原始周期为三步。

这些定理保留了首次时刻已存在的前提。它们没有为任意输入构造该时刻。
从给定 raw 首次时刻反推 shortcut 首次时刻、有界性及趋于无穷的转移，
不属于这里新增 17 条 Lean 定理所声明的形式化范围。

## 收敛桥与核验

`raw_convergence_of_descent` 显式假设全称 `EventualDescent`；
`global_raw_shortcut_equivalence` 只给出两条全称到达 1 命题的等价。
原始映射与 shortcut 的桥接不能解除尚未证明的全称下降条件。

在仓库根目录运行：

```sh
python3 scripts/check_clock_results.py
```

可用 `--lean-bin` 选择已经安装的固定工具链。检查器在全新的临时目录中
重建 `Basic`、`Syracuse`、`ExactClock`，不读原有项目 `.olean`；随后用
`ClockAudit.lean` 检查完整接口及起点 1、3 的边界例，审计全部 17 条新增
定理和两条已有归约，共 19 条声明。预期公理集合来自固定源码的既有独立
复核，公开执行逐条与实际输出比较。

所有实际公理都属于 `propext`、`Classical.choice`、`Quot.sound`，没有
`sorryAx` 或 `Lean.ofReduceBool`。编译器与固定版本随附标准库仍是信任基。
源码数学内容未修改，也没有导入原作者依赖历史绝对路径的核验脚本；公开
检查器只从当前公开源码建立项目依赖。实际证据见 `evidence/clock-validation.json`、
`clock-rebuild.log` 和 `clock-axioms.log`。
