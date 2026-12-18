# Number theory · 数论研究

| 研究稿 | Lean 入口 | 说明与文献 |
| --- | --- | --- |
| [超平方范围的外流下界](指数商不受限时的两笔大额输入与超平方范围.md) | [OrderOneResidue](OrderOneResidue.lean) | [文献](../bibliography/sigma-cut.md) · [BibTeX](../bibliography/sigma-cut.bib) |
| [平方自由部分的显式估计](由平方自由核计数二次整环中的格.md) | [OrderOnePell](OrderOnePell.lean) | [文献](../bibliography/squarefree-part.md) · [BibTeX](../bibliography/squarefree-part.bib) |
| [U4 有限引理](U4-2026-12-18) | [证明与运行方式](U4-2026-12-18/README.md) | [文献](../bibliography/u4.md) · [BibTeX](../bibliography/u4.bib) |

本目录顶层 28 份独立 Lean 文件均已于 2026-12-18 用 Lean 4.36.0 和锁定的 mathlib 逐个编译通过。[运行命令](../README.md#reproduce)。每份文件的核验范围以其定理声明为准。

## 如何读这些证明

1. [删除最小标签](OrderOneSingleLeak.lean) 给出条件归约。`reduction` 仍以 `SingleLeakCap` 为前提。
2. [列计数](OrderOneColumn.lean)、[最大行](OrderOneCrest.lean)、[两笔大额输入](OrderOneHex.lean)、[共同指数](OrderOneMixed.lean) 和 [扩大集合](OrderOneEnlarge.lean) 是外流稿的相关有限步骤。[最后三个引理](OrderOneResidue.lean) 对应稿件的 (6)、(7) 和平方阶条件。渐近求和仍在纸面稿中。
3. [几何和平方判定](OrderOnePell.lean) 对应[平方类稿](素数幂底的奇长度几何和平方类.md)中一个长度为 1 的情形。它没有证明一般比值命题，也没有证明二次整环的类数估计。

The remaining files give supporting lemmas and intermediate reductions. Neither an unconditional order-one target cap nor nonexistence of odd perfect numbers is claimed.
