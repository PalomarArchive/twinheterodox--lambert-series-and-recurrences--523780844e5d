# Prime Lambert sums at powers of one base

twinheterodox<br>
Prepared with Codex

[Read the paper (PDF)](output/pdf/prime-lambert-sums-at-powers.pdf) · [LaTeX source](paper/prime-lambert-sums-at-powers.tex)

For a set of primes $P$, write $L_P(b)=\sum_{p\in P}(b^p-1)^{-1}$. Fix an integer $b\ge 2$ and choose an infinite set of primes $P_j$ for each positive integer $j$. The numbers $1,L_{P_1}(b),L_{P_2}(b^2),L_{P_3}(b^3),\ldots$ are linearly independent over $\mathbb Q$, even when all the sets coincide.

Theorem 1 allows bounded integer weights at each prime and each of finitely many powers of the base. The sum is rational exactly when only finitely many weights are nonzero. Taking all primes at base two gives an elementary proof of the irrationality of Erdős’s prime sum.

Run `make -B` to rebuild the eight-page paper with pdfLaTeX and `make check` to repeat the three finite verification programs with Python 3.9 or later.

[Reproduction instructions](README.txt) · [Scope of the reviews](review/scope.txt) · [Sources and earlier results](sources/references.txt)

## Lean formalization

[Hexagon 2611.01468v1](https://hexagonmath.org/2611.01468v1) · [Proof guide and statements](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/37d7a5eb5efff313b7a5a731a7501b49657a1217/prime-lambert-sums-at-powers/lean/README.md)

Lean proves the rationality criteria for sums at powers of one base and for periodic prime contributions. It also proves the signed configuration lemma and linear independence for both powers and cyclotomic denominators.

## License

Project-owned material in this repository, including the corresponding files in earlier public versions and downloads, is available under the [Apache License, Version 2.0](LICENSE). Third-party material retains its own terms. Existing license grants continue to apply.
