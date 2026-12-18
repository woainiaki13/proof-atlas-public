# Reading guide

These are sources and comparisons, not a list of works citing this archive. [All literature and software records](references.bib) use the publication year where a published edition is cited; the stable `arXiv…` keys still identify the corresponding preprints. [Cite the archive](cite.bib) or [individual upstream commits](goldbach/commits.bib) separately.

| Record | Full bibliography | Download |
| --- | --- | --- |
| Separated spherical mixtures | [16 paper citations, comparison and software](bibliography/gmm.md) | [BibTeX](bibliography/gmm.bib) |
| Divisor-sum outflow | [Papers and supporting lecture notes](bibliography/sigma-cut.md) | [BibTeX](bibliography/sigma-cut.bib) |
| Squarefree parts | [Class numbers and geometric sums](bibliography/squarefree-part.md) | [BibTeX](bibliography/squarefree-part.bib) |
| U4 | [Character orthogonality and related finite models](bibliography/u4.md) | [BibTeX](bibliography/u4.bib) |
| Erdős #132 | [Paper, historical sources and subsequent claims](bibliography/erdos-132.md) | [BibTeX](bibliography/erdos-132.bib) |
| Erdős #647 | [Original questions and comparison computations](bibliography/erdos-647.md) | [BibTeX](bibliography/erdos-647.bib) |
| Goldbach contributions | [Attributions and comparisons](bibliography/goldbach.md) · [57 revisions](goldbach/README.md) | [BibTeX](bibliography/goldbach.bib) |
| Lean and mathlib | [Tools and dependency pins](bibliography/lean.md) | [BibTeX](bibliography/lean.bib) |

## Erdős problems

- [#132](https://www.erdosproblems.com/132): see the [paper and reading notes](erdos/132) for the two geometric comparisons and two arithmetic bounds. [Mehta's manuscript](https://doi.org/10.5281/zenodo.24765427) and a [subsequent quantitative claim](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-132-rare-distances) address general point sets.
- [#647](https://www.erdosproblems.com/647): the [earlier GPU computation](https://github.com/veljjanoski/erdos647) ends at the excluded lower endpoint of [our interval](erdos/647).

## Learning separated spherical Gaussian mixtures

| Topic | What to compare |
| --- | --- |
| Statistical separation | [Regev & Vijayaraghavan](https://arxiv.org/abs/1710.11592), Question 1.6 and §5: distinguish polynomial sample complexity from polynomial running time. |
| Unknown component variances | [Diakonikolas, Kane & Stewart](https://arxiv.org/abs/1711.07211), Theorem 1.4: compare the minimum weight and separation assumptions. |
| EM refinement | [Kwon & Caramanis](https://arxiv.org/abs/2002.00329), also [COLT 2020](https://proceedings.mlr.press/v125/kwon20a.html): local convergence depends on initialization. See the archive's [population argument](separated_gmm_lean/LocalEM.md) and [finite-sample estimates](separated_gmm_lean/EM_CONCENTRATION.md). |
| Moment methods | [Li & Liu](https://arxiv.org/abs/2112.00706) ([journal version](https://doi.org/10.1137/22M1538788)) and [Diakonikolas & Kane](https://arxiv.org/abs/2411.15669v2), especially Theorem 4.19: compare the covariance, accuracy and diameter hypotheses. |
| Fourier methods | [Qiao et al.](https://arxiv.org/abs/2210.02415) study low-dimensional separation; [Kalavasis et al.](https://arxiv.org/abs/2601.05157) explain the role of the characteristic function in other distribution families. |
| Other learning objectives | [Anderson et al.](https://arxiv.org/abs/2411.12438) study clustering beyond spherical mixtures. [Tuan & Hiep](https://arxiv.org/abs/2611.36890v1) study density estimation and compressed moments under a common spherical covariance. Recovering every component parameter is a different guarantee. |

## Divisor-sum outflow

- [Nielsen](https://arxiv.org/abs/math/0602485), §3: cyclotomic factorization and multiplicative orders in divisor sums.
- [Clayton & Hansen](https://arxiv.org/abs/2303.11974), Definition 1.2: the contribution relation between prime divisors. The archive measures outgoing contributions by valuation times log prime.
- [Fathi](https://doi.org/10.5281/zenodo.21970592), §3: valuation balance and cuts in the sigma graph. Check the normalization at 2 before comparing with the outflow here.
- [Wallisch](https://arxiv.org/abs/2612.17714) and [Stone](https://doi.org/10.5281/zenodo.14547960): related bounds for individual exponents and odd perfect numbers; these have different targets from a cut estimate.

## Squarefree parts and quadratic orders

- [Cohn](https://doi.org/10.4064/aa106-1-5) studies the equation $x^n=Dy^2+1$.
- [Chakraborty, Hoque, Kishi & Pandey](https://arxiv.org/abs/1710.03662), Theorem 4.1: odd-exponent class-number divisibility, including the exception $(3,5)$. Distinguish the maximal order of the field from the order used in the note.
- [Ito](https://arxiv.org/abs/1212.1733) discusses related quadratic fields with a factor of four. The discriminant family matters when comparing divisibility claims.

## Formalization

The U4 missing-class estimate uses [Michael Stoll’s character orthogonality module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/DirichletCharacter/Orthogonality.lean). The [Visio-Vanitas capacity audit](https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/verification/pkg3_typeI_and_obstructions/verify_w20_u4_capacity.py) is a related finite model, not a proof of the unrestricted problem.

[The mathlib Community](https://arxiv.org/abs/1910.09336) describes the library. The exact source revisions for this release are [mathlib for Lean 4.24](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) and [mathlib for Lean 4.36](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
