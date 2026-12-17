# Sparse binary digits and rare repetitions in Mersenne subsums

**twinheterodox**<br>
Prepared with Codex

[Read the paper](output/pdf/mersenne-subsums.pdf) · [LaTeX source](paper/mersenne-subsums.tex) · [Verification archive](output/pdf/mersenne-subsums-checks.zip) · [Exact checks](checks/README.md) · [Sources](sources/README.md) · [Review guide](review/README.md)

Start with $1/3=0.01010101\ldots$ in binary. Can you add infinitely many distinct terms from $1/7,1/15,1/31,\ldots$ so that every sufficiently late one in the sum occurs at a prime position?

**Yes.** You can also choose square positions instead. In either case, you can arrange for only $O(\log\log X)$ ones among the first $X$ binary places. The construction works after any finite sequence of decisions to take or omit a reciprocal.

## Two kinds of sparsity

Write

$$
S(A)=\sum_{n\in A}\frac{1}{2^n-1}.
$$

Theorem 1 produces continuum many Liouville numbers of this form after any finite prefix. The late ones of their binary expansions can even be confined to a single list with only about $(\log X)^2$ entries through $X$.

The exponents in $A$ behave quite differently. Compare the binary expansion with a copy shifted by any fixed number $\ell\ge 1$ of places. If $A$ is infinite and at most $O(X/(\log X)^\kappa)$ of the first $X$ digits differ, for some fixed $\kappa>0$, Proposition 2 gives

$$
\sum_{\substack{n\le X\\n\in A}}\frac1n
\gg_A \frac{\log\log X}{\log\log\log X}
$$

This includes eventually periodic digits, taking $\ell$ equal to a period, and the sparse ones of Theorem 1, taking $\ell=1$. Section 7 adapts the proof of [Reciprocal mass of rational Lambert sums](../reciprocal-mass/README.md).

## What if we prescribe the value?

| Allowed terms | Conclusion |
| --- | --- |
| Each reciprocal once, with an occasional second copy | Every sufficiently small positive real number has an infinite representation. The repeats can come from one fixed list of order $(\log X)^2$ through $X$. Any one target uses only $O(\log\log X)$ repeats through $X$. |
| Same rule, restricted to small dyadic targets | The common list still needs order $(\log X)^2$ positions if the next repeat after $i$ must exceed $i^{1+\eta}$ for a fixed $\eta>0$. |
| A difference of disjoint infinite subsums | For any rational $0<x<S(\mathbb N)$ with even reduced denominator, including $1/2$, there are continuum many such pairs at distance $x$. Both sums are Liouville numbers. |

[Erdős problem 257](https://www.erdosproblems.com/257) asks whether every infinite ordinary subsum is irrational. The paper leaves this open. Making negative terms very rare still leaves the question of how late the first one can occur.

## Lean

[Verified statements and proof sources](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/c2a8cc4ea653203724f292b4105fd09af83a7559/mersenne-subsums/lean/README.md) · [Current project](lean/README.md)

Represent each sufficiently small positive dyadic rational as a sum of terms 1/(2ⁿ − 1), using each term at most twice. Suppose that beyond a fixed cutoff the repeats must lie in one common list E and consecutive repeats must satisfy i′ > i^(1+η) for some fixed η > 0. Even allowing finite sums, E must offer at least (η/2)(log₂ X)² − (3 + 3η/2) log₂ X positions through X for all sufficiently large X. The constructions of sparse binary expansions, representations with repeats and signed differences, the sieve, the reciprocal mass estimate, the Liouville results and the remaining examples and corollaries are outside this proof.

## Reproduce the files

From this directory, with Python 3.9+, pdfLaTeX including New TX, and Poppler installed, run

~~~sh
python3 tools/build_paper.py
~~~

The script compares two clean builds, checks the final TeX logs and PDF author, builds the ZIP twice and runs its contents in a fresh directory. See the [build record](paper/build-record.json) for hashes and compiler details.

Project-owned material is licensed under the [Apache License, Version 2.0](../LICENSE).
