# Collatz：可复现的局部结果与研究障碍

本仓库整理 Collatz 研究中的局部定理、有限计算、形式化证明和失败机制，供读者复现和检查。**Collatz 猜想尚未解决，本仓库不主张已经获得完整证明，也不主张这些结果具有已经查证的数学原创性。**

主要使用 shortcut 映射：

```text
T(n) = n / 2          当 n 为偶数
T(n) = (3*n + 1) / 2  当 n 为奇数
```

正整数上的目标是每个起点最终到达 1。到达后存在 `1 → 2 → 1` 循环。原始规则在奇数时取 `3*n+1`，其与 shortcut 的到达 1 等价关系另有形式化说明。

## 阅读入口

- [结果范围与未解决问题](docs/RESULTS.md)：区分无条件局部结论、条件归约和有限范围。
- [五、六、七奇状态周期](docs/CYCLES.md)：完整接口、局部排除证明和专用公理核验。
- [模 3 排序乘积与周期接口](docs/MOD3_PRODUCTS.md)：实际周期适配、限定排除区域、精确整数证书和包络的限制。
- [周期字整除编码与映射桥接](docs/WORD_INTERFACES.md)：周期字的正反向整除接口、最小周期边界和原始映射桥接。
- [原始映射与 shortcut 的精确时钟](docs/CLOCKS.md)：全部原始时刻的覆盖、首次下降和首次到 1 的条件性时间对应。
- [固定分母前缀与尾部最小值](docs/PREFIX_AND_TAILS.md)：有限前缀碰撞排除，以及保留实际轨道无重复前提的全尺度桥。
- [局部高度界与整数接口](docs/LOCAL_INTEGER_LIMITS.md)：已审书面推导、受限整数压缩及有理松弛的限制。
- [复现说明](docs/REPRODUCING.md)：固定工具链、构建方式和独立证书核验。
- [验证记录](evidence/README.md)：本次实际执行的结果与信任边界。
- [公开更新记录](docs/UPDATES.md)：仅记录适合公开的实质变化。
- [发布规则](docs/PUBLICATION_POLICY.md)：材料筛选、隐私和 Git 元数据要求。

`formal/` 是不依赖 Mathlib 的 Lean 4.19.0 项目。`scripts/` 包含精确整数证书生成器、独立核验器、现有回归测试和发布检查工具。公开版本对少量辅助定义作了命名空间整理，以便各模块同时导入；变更列在 `evidence/source-integrity.json`，需要以整理后的源码重新构建。

此处未选定开源许可证；公开可见本身不授予额外的复制、修改或再分发许可。

## English overview

This collection presents reproducible local Collatz results, finite computations, formal proofs, and obstructions to particular strategies. It does not prove the Collatz conjecture or claim verified mathematical novelty. The shortcut map halves even inputs and maps odd inputs to `(3*n+1)/2`. See the result scope and reproduction documents before interpreting any theorem or numerical coverage figure.
