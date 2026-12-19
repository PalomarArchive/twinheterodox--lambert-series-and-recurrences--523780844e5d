# Rational relations among sparse Lambert sums

twinheterodox<br>
Prepared with Codex

[Read the paper (PDF)](output/pdf/sparse-lambert-sums.pdf) · [LaTeX source](paper/sparse-lambert-sums.tex)

Two subseries of $\sum_{n\ge1}1/(2^{n^2}-1)$ have irrational difference whenever their selections disagree infinitely often. The same conclusion holds if both selections also include every nonsquare exponent.

For each integer $b\ge2$ and signed integer weights $a_d$ satisfying $\sum_{d\ge1}|a_d|/d<\infty$, Theorem 1 proves that $\sum_{d\ge1} a_d/(b^d-1)$ is rational exactly when the weights vanish eventually. Consequently, a rational linear combination of such sums takes a rational value exactly when its combined weights vanish at every sufficiently large exponent.

Run `make -B` to rebuild the six-page PDF with pdfLaTeX. Run `make check` with Python 3.10 or later to repeat the finite arithmetic checks. The worked examples include exact cancellation at exponent 7 and recovery of the coefficient $a_{3360}=-3$ by rounding in bases 2 and 3.

[Reproduction instructions](README.txt) · [Scope of the independent review](review/scope.txt) · [Sources and earlier results](sources/references.txt)

## Lean formalization

[Hexagon 2611.01392v1](https://hexagonmath.org/2611.01392v1) · [Proof guide and statements](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/b61826511db4708f5494c2aab2b1e928a757b65d/sparse-lambert-sums/lean/README.md)

Lean proves the finite-support criterion, the symmetric-difference criterion, the result on rational linear combinations and both denominator variants. The proof uses finite progression samples to isolate one coefficient.

### When the grid is discrete

In [`SparseLambert.detection`](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/b61826511db4708f5494c2aab2b1e928a757b65d/sparse-lambert-sums/lean/SparseLambert/Detection.lean#L23), [`Grid Q x`](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/b61826511db4708f5494c2aab2b1e928a757b65d/sparse-lambert-sums/lean/SparseLambert/Definitions.lean#L28) means that $Qx$ is an integer. For $Q>0$ this describes the discrete grid $Q^{-1}\mathbb{Z}$. At $Q=0$ every real number satisfies the condition, since $0x=0$. Taking $D$ equal to the target term then gives zero approximation error automatically.

The proof of [`vanish`](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/b61826511db4708f5494c2aab2b1e928a757b65d/sparse-lambert-sums/lean/SparseLambert/Obstruction.lean#L36) requires $Q>0$ to bound the magnitude of a nonzero grid point below by $1/Q$. The [rationality criterion](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/b61826511db4708f5494c2aab2b1e928a757b65d/sparse-lambert-sums/lean/SparseLambert/Rational.lean#L31) supplies this hypothesis using the positive denominator of the rational sum.

## License

Project-owned material in this repository, including the corresponding files in earlier public versions and downloads, is available under the [Apache License, Version 2.0](LICENSE). Third-party material retains its own terms. Existing license grants continue to apply.
