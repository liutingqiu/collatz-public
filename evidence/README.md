# 验证证据

- `validation.json`：本次工具链、实际执行步骤、退出码和核验源码指纹。
- `axioms.log`：`formal/Audit.lean` 的实际公理输出。
- `lean-build.log`、`python-tests.log`：经过路径脱敏的实际构建和测试输出。
- `residue-summary.json`、`residue-verification.json`：重新生成并独立核验的有限深度证书摘要。
- `source-integrity.json`：整理起点的源码指纹、公开源码指纹与命名调整清单。
- `cycle-validation.json`、`cycle-rebuild.log`、`cycle-axioms.log`：新增小周期依赖链的干净 `--trust=0` 重建、17 条指定声明的完整公理检查与精确接口边界例。
- `word-validation.json`、`word-rebuild.log`、`word-axioms.log`：周期字整除接口、最小周期边界和原始映射桥接的干净 `--trust=0` 重建与九条指定声明的公理检查。
- `word-replay.json`、`word-replay.log`：长度 `1..6`、指数 `1..4` 的 5,460 个周期字有限边界回放。
- `cycle-word-screen.json`、`cycle-word-screen.log`：`k=1..10` 的精确乘积窗口中 20,869 个正组成的整除筛查。
- `cycle-mod3-validation.json`、`cycle-mod3-rebuild.log`、`cycle-mod3-axioms.log`：实际周期模 3 依赖链十个项目模块的全新 `--trust=0` 重建和 94 条公开定理审计，包括 30 条新增排除声明。
- `cycle-mod3-expected-axioms.json`：这 94 条声明的预期完整公理集合。
- `cycle-mod3-certificate.json`、`cycle-mod3-arithmetic.log`：32 个固定参数点、64 个新旧包络及 22 个归纳基例的公开证书与实际整数复算结果。
- `clock-validation.json`、`clock-rebuild.log`、`clock-axioms.log`：精确 raw/shortcut 时钟的三个项目模块全新重建，以及 17 条新增定理和两条已有归约的实际公理。
- `clock-expected-axioms.json`：这 19 条声明的预期完整公理集合。

模 3 周期适配器的独立复核记录支持实际周期接口与限定范围的 Lean 结论；公开
说明保留了从纸面结果到新增排除定理的形式化进展，并明确区分尚未形式化的
包络限制和仍然开放的全局问题。精确时钟只转移带明确前提的轨道性质。

发布检查报告和私人标识清单保存在本地 Git 元数据目录，不进入公开仓库。`toolchain.log` 保留精确工具链版本，平台字段经过脱敏。

未生成或失败的记录不代表相应步骤成功。构建通过、公理审计通过和数学范围审查是不同的证据。自动隐私扫描的通过也不代替发布材料审核。
