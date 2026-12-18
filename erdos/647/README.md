# Erdős–Selfridge #647 · A finite interval search

[Problem statement](https://www.erdosproblems.com/647) · [Python source](erdos647_interval.py) · [Run output](run.txt)

[Lean sieve lemmas](DivisorSieve.lean) · [Full references](../../bibliography/erdos-647.md) · [BibTeX](../../bibliography/erdos-647.bib)

Write $\tau(m)$ for the number of positive divisors of $m$. The question is whether any $n>24$ satisfies $\tau(n-k)\le k+2$ for every integer $1\le k<n$. This computation covers only

$$
10^{22}< n\le 10^{22}+10^{17}.
$$

**Result: no solution in this interval.** A full rerun on 18 December 2026 with Python 3.14.5 left 5,682,907,269 candidates after the wheel, 341,625 after the second sieve, and zero after divisor tests using primes through 29.

The lower endpoint is excluded. [An earlier GPU search](https://github.com/veljjanoski/erdos647) reports results through $10^{22}$. That earlier range is not rechecked here. This is a finite calculation, not a proof for all integers or a claim of a search record.

## Reproduce

`DivisorSieve.lean` proves the divisor-pair lower bound and the resulting single-shift exclusion rule in Lean 4.36.0. The interval enumeration is a Python computation, not a kernel-checked certificate. For an independent certificate on the smaller range $24<n\le10^9$, see [Mian and Siddique](https://arxiv.org/abs/2608.17880). [Lean reproduction commands](../../README.md#reproduce).

Run with Python 3.9+ and the standard library:

```sh
python erdos647_interval.py 10000000000000000000000 100000000000000000
```

The program tests only shifts $1$ through $96$. A single violating shift eliminates an integer. A survivor would still require further testing; an empty survivor list excludes the entire interval. Check that the last divisor-test count is zero, not just that the process exits successfully.

## Why an elimination is valid

1. If $d\mid n-k$ and $d^2<n-k$, then the divisors of $d$ and their complements in $n-k$ are disjoint. Hence $\tau(n-k)\ge 2\tau(d)$. The first sieve applies this to the gcd of each shifted residue with a growing modulus.
2. For a prime $p$ outside the modulus dividing $n-k$, the same argument with $pd$ gives $4\tau(d)$ when $(pd)^2<n-k$. Modular inverses locate these positions in each progression.
3. Trial division supplies a divisor count for the extracted prime powers. The coprime remainder contributes at least two divisors if greater than one, three for a nontrivial square, or four for a nonsquare certified composite by a failed Fermat test. Passing that test is never taken as a proof of primality.
