# Proof Atlas | Lean sources and research notes

**[Browse the research archive](https://woainiaki13.github.io/proof-atlas-public/) · [中文主页](https://woainiaki13.github.io/proof-atlas-public/?lang=zh)** &nbsp; | &nbsp; [Lean projects](#lean-projects) · [Reproduce](#reproduce) · [References](#references-and-citation)

## Erdős problems

| Problem | Material | Result and scope |
| --- | --- | --- |
| [#132 · Distinct distances](erdos/132) | [PDF](erdos/132/erdos132_proof.pdf) · [LaTeX](erdos/132/erdos132_proof.tex) · [Lean counting lemmas](erdos/132/RareCount.lean) | AI-assisted working paper: at least $m-12$ distinct distances for sufficiently large sets of $m$ points on a circle plus a point off the circle and away from its center. [Related general results](erdos/132#context-as-of-18-december-2026). |
| [#647 · Divisor counts](erdos/647) | [Python](erdos/647/erdos647_interval.py) · [Run output](erdos/647/run.txt) · [Lean sieve lemmas](erdos/647/DivisorSieve.lean) | No solution in $(10^{22},10^{22}+10^{17}]$. The complete interval was rerun on 18 December 2026. |

## Lean projects

The [Goldbach contribution archive](goldbach) includes 387 Lean files from 57 public verification commits, including the [rainbow six-cycle case of #811](goldbach/lean/Conjectures/Erdos/P811V2.lean). Each entry links its exact upstream revision. The [28 standalone number-theory files](number-theory) include supporting lemmas and a [conditional reduction](number-theory/OrderOneSingleLeak.lean), not a proof of the order-one target cap.

The projects use **different toolchains**. Run each set of commands from the indicated directory.

| Topic | Manuscript / statement | What the archived verification covers |
| --- | --- | --- |
| Separated spherical Gaussian mixtures | [Paper](separated_gmm_lean/paper/separated_spherical_gmm_strict_arithmetic_en.pdf) · [formal specification](separated_gmm_lean/SeparatedGMM/Statement.lean) · [record](https://gist.github.com/woainiaki13/8be8c2cc878b49103490d2ba47756483) · [references](bibliography/gmm.md) | [Uniform recovery](separated_gmm_lean/SeparatedGMM/UniformRecoveryProof.lean) in an exact-real register model. [Supplied audit](separated_gmm_lean/BUILD_AUDIT.txt). |
| Divisor-sum outflow beyond the quadratic range | [中文原稿](number-theory/指数商不受限时的两笔大额输入与超平方范围.md) · [English statement](https://gist.github.com/woainiaki13/6c31f8b26edfb1ea25061f5b071097f3) · [references](bibliography/sigma-cut.md) | [Auxiliary divisibility lemmas](number-theory/OrderOneResidue.lean). The asymptotic estimate is a paper argument conditional on an odd perfect number. |
| Squarefree part of prime powers minus one | [中文原稿](number-theory/由平方自由核计数二次整环中的格.md) · [English statement](https://gist.github.com/woainiaki13/a505b15d44c00bee861683c86966693d) · [references](bibliography/squarefree-part.md) | [Geometric-sum square criterion](number-theory/OrderOnePell.lean). The ideal-class and counting arguments are on paper. |

The GMM result is reported from the supplied audit. All 28 standalone number-theory files and the two Erdős helper files were compiled with Lean 4.36.0 on 18 December 2026. Neither number-theory note settles the odd perfect number problem.

### [U4 · 18 December 2026](number-theory/U4-2026-12-18)

12 standalone Lean files with 42 theorem declarations on character sums, matching, energy and capacity. Each was checked with Lean 4.36.0 and pinned mathlib; the axiom checks reported only subsets of `propext`, `Classical.choice` and `Quot.sound`. The unrestricted sieve problem remains open in these notes. [Reading guide and reproduction commands](number-theory/U4-2026-12-18/README.md)

## Reproduce

[Download the GMM source ZIP](separated-gmm-public.zip) · [Source checksums](SHA256SUMS)

SHA-256 (`separated-gmm-public.zip`): `7be5b42a88fe5fea0e44af8c160ee8e8268591aee47cab2472e35a01367ac7e3`

Install [elan](https://github.com/leanprover/elan) and Git. From the repository root, in a POSIX shell:

```sh
(
  set -e
  cd separated_gmm_lean
  lake exe cache get
  sh verify.sh --require-main
)
```

This uses Lean 4.24.0. The [project README](separated_gmm_lean/README.md) describes the audit, the statistical assumptions and the finite-sample EM correction.

```sh
(
  set -e
  cd number-theory
  lake exe cache get
  for file in *.lean; do
    lake env lean -DautoImplicit=false "$file"
  done
  lake env lean -DwarningAsError=true ../erdos/132/RareCount.lean
  lake env lean -DwarningAsError=true ../erdos/647/DivisorSieve.lean
)
```

The number-theory files are standalone Lean 4.36.0 developments. Check them separately. The dependency lock is adapted from the [Goldbach project](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f6553ff838f78ac5efdb6ddd72fa9f8b3be787b0/lean/lake-manifest.json).

### [Offline evaluation harness (`voyager-eval`)](voyager-eval/README.md)

A self-contained, air-gapped Docker and Python evaluation harness ([`eval_harness.py`](voyager-eval/eval_harness.py), [`Dockerfile`](voyager-eval/Dockerfile), [`tasks.json`](voyager-eval/tasks.json)) packaging 20 SHA-256-locked Lean 4 verification and adversarial obstruction-detection tasks with strict `#print axioms` whitelisting and deterministic trajectory scoring.

## References and citation

[Annotated reading guide](REFERENCES.md) · [Bibliographies by project](bibliography) · [Literature BibTeX](references.bib) · [Goldbach commit BibTeX](goldbach/commits.bib) · [Archive and individual record BibTeX](cite.bib) · [Citation metadata](CITATION.cff)

For a specific result, cite the relevant record and the exact source revision you inspected. The repository account identifies the archive maintainer; it does not establish mathematical authorship. The GMM manuscript supplied with the archive has an empty author field. Retain the source acknowledgments and cite the underlying literature separately.
