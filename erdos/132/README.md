# Distinct distances on a circle with one additional point

[PDF](erdos132_proof.pdf) · [LaTeX](erdos132_proof.tex) · [Erdős problem #132](https://www.erdosproblems.com/132)

**AI-assisted working manuscript, 2 December 2026.** Not peer reviewed or Lean-verified. The result concerns a specific geometry; the problem-page link is not an endorsement.

## Statement

Let $A$ consist of $m$ distinct points on a circle. Add a point $u$ that is neither on the circle nor its center. The manuscript gives the following lower bounds on the number of distinct positive distances in $A\cup\{u\}$:

- $m-C$ for every $m$, with $C=\lceil\exp(3\cdot24^{12})\rceil+60$;
- $m-12$ when $m>4C$;
- $m-\lceil10\sqrt m\rceil$ for every $m$, a more useful estimate at moderate sizes.

An odd regular polygon and an extra point on a reflection axis give at most $m$ distances. The center exception matters: a regular polygon plus its center can have just $\lfloor m/2\rfloor+1$ distances or fewer.

For $n$ planar points with exactly $m$ on a circle, the corollary gives at least $m-n/2-12$ distances occurring between one and $n$ times when $m>4C$. In particular this is a linear lower bound when $m\ge(1/2+\delta)n$ for fixed $\delta>0$ and sufficiently large $n$.

## Context as of 18 December 2026

The last paragraph of the archived paper describes the status at drafting time. **Its statement that both unrestricted questions are open is out of date.** For arbitrary planar point sets, [Dwij Mehta](https://doi.org/10.5281/zenodo.24765427) reports divergence of the number of rare distances, and [this subsequent project](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-132-rare-distances) claims a power lower bound. Those claims address the asymptotic question, distinct from the question about every $n\ge5$. This archive makes no claim of priority.

The paper combines a difference-set rank argument with the [Evertse–Schlickewei–Schmidt unit-equation bound](https://arxiv.org/abs/math/0409604) and the [Beukers–Smyth bound for cyclotomic points](https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf). For the geometric background see [Momihara & Shinohara](https://doi.org/10.4169/amer.math.monthly.124.3.241) and [Clemen, Dumitrescu & Liu](https://doi.org/10.1007/s10474-025-01562-y).

To rebuild the paper, run `xelatex erdos132_proof.tex` twice from this directory.
