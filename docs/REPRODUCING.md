# 复现

Lean 固定为 **4.19.0**，项目只使用其随附库，不需要 Mathlib。Python 工具只使用标准库，需要 Python **3.10 或更新版本**。

使用已安装的固定版本 Lean，在仓库根目录运行：

```sh
python3 scripts/validate_release.py --depth 24
```

若工具链不在 `PATH`，用 `--lean-bin` 指向该工具链的 `bin` 目录。此参数只用于本地执行，不写入公开报告。

验证程序执行以下独立步骤：

1. 检查 Lean 的实际版本与固定版本一致。
2. 从本地源码构建完整公开根模块，再运行 `formal/Audit.lean` 打印选定定理的公理依赖。
3. 运行既有边界、仿射表示和损坏证书拒绝测试。
4. 在 `.artifacts/` 重新生成指定深度的证书，并运行不导入生成器的独立核验器。
5. 保存经过路径脱敏的执行日志、退出码、源码指纹和计算摘要到 `evidence/`。

完整流程还调用 `scripts/check_cycle_results.py`：在全新的临时目录中只从源码重建五、六、七奇状态结果的七个项目依赖模块，每次 Lean 调用都使用 `--trust=0`，并用 `formal/CycleAudit.lean` 检查完整的 17 条指定声明、公理及平凡周期边界例。项目模块只从该新目录导入，不继承其他检出的项目构建缓存；固定 Lean 自带标准库仍属于工具链信任范围。

只复核这一依赖链时，可在根目录运行：

```sh
python3 scripts/check_cycle_results.py
```

同样可用 `--lean-bin` 指定固定工具链。运行成功后查看 `evidence/cycle-validation.json`、`cycle-rebuild.log` 和 `cycle-axioms.log`；失败报告不能作为通过证据。

模 3 周期适配器另由 `scripts/check_mod3_results.py` 在新目录以 `--trust=0`
重建十个依赖模块，并审计五个模 3 数学模块的全部 94 条公开定理。
`scripts/verify_mod3_certificate.py` 独立重算其固定整数证书，检查 32 个参数点、
64 个包络和 22 个归纳基例。完整验证流程会调用两者；结果见
`evidence/cycle-mod3-validation.json`、`cycle-mod3-rebuild.log`、
`cycle-mod3-axioms.log` 和 `cycle-mod3-arithmetic.log`。全参数数学论证见
`docs/MOD3_PRODUCTS.md`，不能用这些固定计算替代它。

`scripts/check_clock_results.py` 对精确时钟的三个项目依赖模块单独作全新
`--trust=0` 重建，并核对 17 条新增定理与两条已有归约的完整公理集合。
`formal/ClockAudit.lean` 检查首次时刻前提、全部原始时刻分解及起点 1、3 的
具体边界。完整流程也会调用此检查器；记录见 `evidence/clock-validation.json`、
`clock-rebuild.log`、`clock-axioms.log`，数学范围见 `docs/CLOCKS.md`。

`scripts/check_prefix_tail_results.py` 在新目录以 `--trust=0` 重建固定分母
前缀与 signed 尾部最小值的六个项目依赖模块，并检查全部 48 条新增
定理/控制的精确公理集合、七个完整最终接口，以及实际存储的 48 个证明值。
同数目的错误证明值必须被拒绝。完整流程也调用该入口；独立运行方式为
`python3 scripts/check_prefix_tail_results.py`，可用 `--lean-bin` 指定工具链。
记录见 `evidence/prefix-tail-validation.json`、`prefix-tail-rebuild.log` 和
`prefix-tail-axioms.log`。完整假设和条件性范围见 `docs/PREFIX_AND_TAILS.md`。

生成的完整证书和 Lake 构建树不提交到 Git。读者可以用相同代码重新生成，并核对摘要中的数量和密度。精确余数类的有限深度覆盖依然不是 Collatz 猜想的证明。

Lean 增量构建的成功与干净构建应分别记录。首次发布的证据必须来自没有继承旧 `.lake/` 的新目录。之后的日常更新按改动范围复核；需要重新做干净构建时，可在保留源码的全新检出目录执行同一命令。

发布前另外运行：

```sh
python3 scripts/check_publication.py
```

该检查涵盖暂存文件和可达 Git 历史中的文本、文件名及提交身份。维护者本地还应在 `git rev-parse --absolute-git-dir` 定位的 Git 元数据目录中配置私人标识拒绝清单；检查报告也应写入该目录，例如通过 `--report` 指定。自动检查只是审核的一部分；无法确认的材料应保留本地。
