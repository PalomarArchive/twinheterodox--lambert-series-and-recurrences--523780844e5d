# Reciprocal mass of rational Lambert sums

**twinheterodox**<br>
Prepared with Codex

[Read the paper](output/pdf/reciprocal-mass.pdf) · [LaTeX source](paper/reciprocal-mass.tex) · [Verification archive](output/pdf/reciprocal-mass-checks.zip) · [Exact checks](checks/README.md) · [Sources](sources/README.md) · [Review scope](review/README.md)

## Lean

[Verified statements and proof sources](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/5038cf703c65447c3f91927340098be83f0cd850/reciprocal-mass/lean/README.md) · [Current project](lean/README.md)

A nonzero finite rational combination of dilation indicators has unbounded support if infinitely many primes divide members of the set. The same holds for every infinite subset of the logarithmic blocks enlarged by primes and twice primes. The analytic reciprocal mass estimates, the passage from rational Lambert sums to eventual cancellation, linear independence of the sums, counting asymptotics, comparisons with earlier criteria and the generating function characterization are outside this proof.

[Erdős problem 257](https://www.erdosproblems.com/257) asks whether every infinite selection of the terms $1/(2^d-1)$ has irrational sum. How many exponents would a counterexample need?

**Even a divergent sum of reciprocals can grow too slowly.** For example, put

$$
d_n=\left\lceil n\log n\sqrt{\log\log n}\right\rceil,\qquad n\ge10.
$$

The sum of $1/d_n$ diverges. Yet every infinite selection of the terms $1/(2^{d_n}-1)$ has irrational sum. The conclusion holds even if we multiply each selected term by a nonzero integer from a fixed finite set, allowing both signs.

## What the paper proves

**Theorem 1.** Let $b\ge2$ be an integer and let the bounded integer sequence $(a_d)$ have infinite support $S$. If $\sum_d a_d/(b^d-1)$ is rational, then for some $c>0$ and every sufficiently large $x$,

$$
R(x)=\sum_{\substack{d\le x \\ d\in S}}\frac1d
\ \ge\ c\,\frac{\log\log x}{\log\log\log x}.
$$

The example has $R(x)$ of order $\sqrt{\log\log x}$. Applying the theorem to differences of indicator functions also restricts where two sets can disagree if their Lambert sums differ by a rational number.

**Theorem 2.** Under the same hypotheses, suppose $R(x)$ grows at most as a fixed power of $T=\log\log x$. The lower bound already holds using only exponents whose prime factors up to a growing cutoff have product at most a constant times $(\log T)^3$, with at least one prime factor left over.

**Corollary 3.** If $R(x)\log T/T$ tends to zero along a sequence $x\to\infty$, the only rational relations among the sums over $S$ at powers of $b$ come from cancellation of all but finitely many terms after regrouping. If infinitely many distinct primes divide elements of $S$, all these sums are linearly independent together with 1.

## A set of composite exponents as dense as the primes

Take

$$
A_0=\{d\in\mathbb N:d\ge e^3,\ \lfloor\log d\rfloor\mid d\}.
$$

The first block runs from 21 to 54 in steps of three. The next runs from 56 to 148 in steps of four. Through $x$ the set has counting function asymptotic to $x/\log x$, reciprocal mass $\log\log x+O(1)$ and gaps of size $O(\log x)$. Theorem 1 allows this much mass. Theorem 2 shows that **every infinite subset gives an irrational sum**, even with bounded nonzero integer weights of either sign.

For every infinite $A\subseteq A_0$, put $L_b(A)=\sum_{d\in A}1/(b^d-1)$. Corollary 3 gives linear independence over $\mathbb Q$ of

$$
1,\quad L_b(A),\quad L_{b^2}(A),\quad L_{b^3}(A),\quad\ldots
$$

This holds even if $A$ consists entirely of powers of two. Its first possible members are 64, 128 and 4096. For comparison, the set of **all** powers of two gives $L_b(A)-L_{b^2}(A)=1/(b-1)$.

Section 2.1 also adds a set of primes and their doubles while preserving the counting asymptotic and both conclusions for every infinite subset. The doubles alone put the enlarged example beyond the criteria of Cook and Ringer discussed in the paper.

The unrestricted Erdős problem remains open in this paper.

## Reproduction

Run from this directory with Python 3.9 or later, pdfLaTeX with the New TX fonts and packages listed in the source, and Poppler's `pdfinfo`.

~~~sh
python3 checks/check.py
python3 tools/build_paper.py
~~~

The [build script](tools/build_paper.py) compares two clean three-pass builds of the PDF and two copies of the verification archive byte for byte. It checks the PDF author and replays the extracted checks against their recorded output. The [build record](paper/build-record.json) lists the compiler and SHA-256 digests.

Project-owned material is available under the [Apache License, Version 2.0](../LICENSE). The verification archive includes the license.
