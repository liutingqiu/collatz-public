# 结果范围

精确数学范围以每条 Lean 定理的完整签名为准。实际构建和公理输出见 `evidence/validation.json` 与 `evidence/axioms.log`；缺少成功记录时，源码只能视为待核验材料。

| 内容 | 可据此得出的结论 | 不能据此得出的结论 |
|---|---|---|
| `Basic.lean` | 全体最终下降与全体到达 1 等价；`4m+1` 在 `m>0` 时两步下降 | 全体最终下降已经成立 |
| `Obstruction.lean` | 存在任意长的不下降前缀，因此不存在统一的有限下降时限 | 存在永不下降或发散的正整数轨道 |
| `Syracuse.lean`、`ValuationCover.lean` | 规范形、映射桥接、带明确假设的下降归约 | 归约中保留的全称下降条件已被解除 |
| `Cycle.lean`、`CycleThree.lean`、`CycleFour.lean` | 指定奇数状态数的小周期算术和周期排除；正性及两两不同等条件须保留 | 排除任意奇数状态数的非平凡周期 |
| `CycleFive.lean` | 文件中明确给出的参数盒及若干无界子区域的五项方程结论 | 该模块单独分类所有五项参数或排除所有五奇数状态周期 |
| `FiveSumEight.lean`、`FiveProduct.lean`、`FiveShortcut.lean` | 任意总长度、恰五奇位置的正简单 shortcut 周期排除；真实闭链推导指数和后接入有限全称引理 | 任意奇位置数的周期排除或全体收敛 |
| `OddCycleBridge.lean`、`SixSevenOddCycle.lean` | 真实简单周期的奇状态下界；恰六或七奇状态的简单 shortcut 周期排除 | 排除含重复状态的任意周期表示，或任意奇状态数的周期 |
| `DistinctProduct.lean`、`CycleMod3Adapter.lean`、`CycleMod3RunIntervals.lean` | 实际周期的模 3 非零性质、排序乘积等式、非三倍数包络；`k=6..9` 和 `k≥45, 8k≤5L` 的 Lean 排除接口 | 排除所有周期 |
| `NonThreeExclusions.lean`、`Fixed1024.lean` | 实际简单 shortcut 周期在 `k=13,30,35,40,1024`，或 `k≥26, 8k≤5L`，或 `k≥222, 27k≤17L` 时不存在；`L>2`，`k` 是真实奇源位置数，最终定理没有额外乘积前提 | 排除剩余所有奇计数或非周期逃逸；包络饱和边界仍不是周期存在性结论 |
| `CycleWordForward.lean`、`CycleWordReverse.lean`、`CycleWordInterface.lean` | odd-only 周期字的正向整除关系、从整除条件反向构造正奇闭字，以及闭字连接到完整两两不同 shortcut 周期所需的接口；固定点重复字明确保留为边界例 | 任意长度非平凡周期排除、最小周期自动成立，或从整除条件直接推出完整 shortcut 周期 |
| `RawShortcutBridge.lean` | 原始 Collatz 映射与 shortcut 映射在正整数到达 1 命题上的等价，以及奇偶步的一步/两步时钟关系 | 全体到达 1、全称最终下降或 Collatz 猜想 |
| `ExactClock.lean` | 对所有原始时刻的 boundary/峰分解；给定 shortcut 首次下降或首次到 1 时刻时的精确 raw 时间；带显式下降前提的全称收敛桥 | 无条件构造所有输入的首次时刻；把全称等价视为全称命题已经成立 |
| `FixedDenominatorCollision.lean`、`PrefixDivisibility.lean` | 固定奇自然数分母、自然数分子的实际共享有限前缀差恒等式和二幂整除；两个分子都严格小于 `2^L` 时的碰撞排除 | 任意轨道满足所需高度界，或自动得到全局周期/逃逸排除 |
| `SignedTailMinimum.lean`、`SignedTailControls.lean` | signed 实际分子递推与幅值界；在实际轨道无重复前提下，最终离开每个有界整数集并在每个充分大的二进尺度有实际尾部最小值 | 已证明一般轨道无重复；无条件逃逸、实数对数/复杂度全链或完整 Collatz 收敛 |
| `CycleApprox.lean` | 周期方程的分母消去、求和和不等式工具 | 一般周期不可能存在 |
| `ShiftTwo.lean`、`ShiftTwoClosed.lean` | 明确列出的同余类或参数条件下的下降 | 覆盖所有剩余输入 |
| `FiniteRange.lean`、`Mersenne.lean` | 文件内明确有限范围的到达 1 结论 | 有限范围以外的全称命题 |
| `MeasureObstructions.lean` | 对若干单调性候选的具体反例 | 否定 Collatz 猜想 |
| Python 整类证书 | 在固定深度用精确整数运算认证若干无限余数类，并独立检查划分 | 已接入 Lean 的完整证书证明，或全部正整数的覆盖 |
| `docs/LOCAL_INTEGER_LIMITS.md` | 已审书面推导：带前提的局部高度界、受限整数压缩和有理松弛的非整数限制 | 本页结论已获 Lean 核验，或已解决普遍穿越及全称整数压缩 |

部分有限计算使用 `native_decide`，公理报告可能包含 `Lean.ofReduceBool`。这些结论需要把相应的编译计算机制纳入信任范围，不能统一表述为仅依赖基本逻辑公理。`decide` 与 `native_decide` 的信任说明分别以实际公理输出为准。

新增五、六、七奇状态顶层排除定理的实际公理仅为 `propext`、`Classical.choice`、`Quot.sound`；专用审计见 `evidence/cycle-validation.json`。旧模块中出现原生计算公理，不意味着这些新增顶层定理依赖它。

周期字与映射桥接的九条新增审计声明没有 `sorryAx` 或 `Lean.ofReduceBool`；完整实际公理集合见 `evidence/word-validation.json`。其中整除编码是闭字存在性的接口，不是非平凡周期排除。

模 3 依赖链的公开复现审计涵盖五个数学模块的全部 94 条公开定理，完整
公理见 `evidence/cycle-mod3-validation.json`，均为三个标准公理的子集。
`docs/MOD3_PRODUCTS.md` 分别说明已形式化的接口和排除、尚未形式化的包络限制及有限整数核验。

精确时钟的 17 条新增定理和两条已有归约另见 `evidence/clock-validation.json`，
完整前提及未形式化范围见 `docs/CLOCKS.md`。

有限前缀与 signed 尾部最小值另见 `docs/PREFIX_AND_TAILS.md`。新增的
48 条定理/控制有独立的 `--trust=0` 公开复验、完整接口检查与实际证明值
重核验，见 `evidence/prefix-tail-validation.json`；轨道无重复与两个严格
分子高度前提没有被删除。

仍需解决的核心包括：对所有正整数的无条件最终下降、排除任意非平凡周期，以及排除不循环的非收敛轨道。局部定理、条件等价、有限核验和代码通过构建都不能替代这些缺口。
