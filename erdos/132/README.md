# Distinct distances on a circle with one additional point

[PDF](erdos132_proof.pdf) · [LaTeX](erdos132_proof.tex) · [Erdős problem #132](https://www.erdosproblems.com/132)

[Lean counting lemmas](RareCount.lean) · [Full references](../../bibliography/erdos-132.md) · [BibTeX](../../bibliography/erdos-132.bib)

**AI-assisted working manuscript, 2 December 2026.** Not peer reviewed or Lean-verified. The result concerns a specific geometry; the problem-page link is not an endorsement.

## Statement

Let $A$ consist of $m$ distinct points on a circle. Add a point $u$ that is neither on the circle nor its center. The manuscript gives the following lower bounds on the number of distinct positive distances in $A\cup\{u\}$:

- $m-C$ for every $m$, with $C=\lceil\exp(3\cdot24^{12})\rceil+60$;
- $m-12$ when $m>4C$;
- $m-\lceil10\sqrt m\rceil$ for every $m$, a more useful estimate at moderate sizes.

An odd regular polygon and an extra point on a reflection axis give at most $m$ distances. The center exception matters: a regular polygon plus its center can have just $\lfloor m/2\rfloor+1$ distances or fewer.

For $n$ planar points with exactly $m$ on a circle, the corollary gives at least $m-n/2-12$ distances occurring between one and $n$ times when $m>4C$. In particular this is a linear lower bound when $m\ge(1/2+\delta)n$ for fixed $\delta>0$ and sufficiently large $n$.

## Context as of 18 December 2026

**The status paragraph in the dated manuscript is out of date.** For arbitrary planar point sets, [Dwij Mehta](https://doi.org/10.5281/zenodo.24765427) reports divergence of the number of rare distances, and [this subsequent project](https://github.com/1337isnot1337/solved-conjectures/blob/6e85bb7c20b52c13c9b6f8d03277b02be56950a4/results/erdos-132-rare-distances/rate.md) claims a power lower bound. [Jiacheng Shi's Lean development](https://github.com/shijc25/erdos-132/tree/8cf88198a4f5f97f6abdb8f56f66b27d2969ab8c) and the [Goldbach adaptation with full credits](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/bb445777c0a1357ac2be00bc3ead48c3e40ab004/lean/Conjectures/Erdos/P132.lean) address both general questions. These are separate works from this archive's circle-specific estimate.

`RareCount.lean` formalizes the finite union bound, the count of frequent distances and the conversion from a geometric lower bound to a rare-distance lower bound. The geometric input and overlap estimate are hypotheses, not conclusions of this file. The three lemmas were checked with Lean 4.36.0. [Reproduction commands](../../README.md#reproduce).

The paper combines a difference-set rank argument with the [Evertse–Schlickewei–Schmidt unit-equation bound](https://arxiv.org/abs/math/0409604) and the [Beukers–Smyth bound for cyclotomic points](https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf). For the geometric background see [Momihara & Shinohara](https://doi.org/10.4169/amer.math.monthly.124.3.241) and [Clemen, Dumitrescu & Liu](https://doi.org/10.1007/s10474-025-01562-y).

To rebuild the paper, run `xelatex erdos132_proof.tex` twice from this directory.
