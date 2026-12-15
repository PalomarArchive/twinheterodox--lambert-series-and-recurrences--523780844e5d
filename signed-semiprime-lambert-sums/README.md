# Rational relations among Lambert sums over primes and semiprimes

[Read the paper](output/pdf/signed-semiprime-lambert-sums.pdf) · [LaTeX source](paper/signed-semiprime-lambert-sums.tex) · [Verification archive](output/pdf/signed-semiprime-lambert-sums-checks.zip) · [Review scope](review/README.md)

For each pair of odd primes $p<q$, put $1/(2^{pq}-1)$ in one of two sums. Put it in $A$ if $p$ is a square modulo $q$, and in $B$ otherwise. Knowing that $A$, $B$ and $A+B$ are irrational still leaves open whether $A-B$ might be rational. We prove that $1,A,B$ are linearly independent over the rationals.

## Which sets give a rational difference?

Fix an integer $b\ge 2$. Let $E$ and $F$ be any sets of primes and semiprimes, including prime squares. Then

$$
\sum_{n\in E}\frac{1}{b^n-1}-\sum_{n\in F}\frac{1}{b^n-1}
\in\mathbb Q\quad\Longleftrightarrow\quad |E\triangle F|<\infty.
$$

More generally, the sum with bounded integer coefficients on these exponents is rational exactly when only finitely many coefficients are nonzero. A prime may occur in infinitely many selected pairs.

## Lean

[Verified targets and proof sources](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/4655d2dc1a0f61168bd2d9f5da94ec4a9834ff4c/signed-semiprime-lambert-sums/lean/README.md) · [Current project](lean/README.md)

Lean proves a simultaneous half-integer shift bound for finite families of real vectors. It derives the difference criterion and the integer relation test for almost disjoint subseries from Theorem 1.

The shift argument uses the explicit inequality card(I) times 3^d less than 2^d times 2^(d−t) and gives distance at least t/4. Theorem 1 for bounded integer weights, including convergence, is an input to the subseries results. Its graph construction, sieve and error estimates remain outside the proof.

## Reproduction

Run `python3 tools/build_paper.py` in this directory with Python 3.9 or later and pdfLaTeX. The script compares two clean builds, reconstructs the verification archive and runs the [finite checks](checks/README.md) from a fresh extraction.

Project-owned material is distributed under the [Apache License, Version 2.0](../LICENSE).
