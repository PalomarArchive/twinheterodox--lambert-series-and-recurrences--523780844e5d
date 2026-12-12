# Lambert sums over products of distinct primes

**twinheterodox**

Prepared with Codex

The sum $\sum_{p<q} 1/(2^{pq}-1)$ over pairs of distinct primes is irrational. It remains irrational after subtracting any rational multiple of the sum over prime exponents. More generally, fix an integer base $b\ge 2$. For each $j\ge 1$, sum $1/(b^m-1)$ over products $m$ of exactly $j$ distinct primes. These sums, together with $1$, are linearly independent over the rationals.

[Read the paper (PDF)](output/pdf/prime-product-lambert-sums.pdf) · [LaTeX source](paper/prime-product-lambert-sums.tex)

## Reproduce the checks

Run `make check` with Python 3.8 or later. The two programs use only the standard library. The independent checker verifies 240,000 divisor coefficients and tests the signed construction through four blocks. Run `make` to build the paper with pdfLaTeX.

[Reproduction details](README.txt) · [Verification programs](checks/) · [Independent audit scope](review/scope.txt)

## Lean formalization

[Hexagon 2612.00132v1](https://hexagonmath.org/2612.00132v1) · [Proof guide and statements](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/277ec2cd5a8f2380d082a412e5ee84968f7e1231/prime-product-lambert-sums/lean/README.md)

Lean proves Theorem 1, both prime-pair corollaries and the equivalent statement for nonconstant rational polynomials. The proof guide explains how a divisor bound and a deterministic choice of the marked term replace the moment comparison.

## License

Project-owned material in this repository, including the corresponding files in earlier public versions and downloads, is available under the [Apache License, Version 2.0](LICENSE). Third-party material retains its own terms. Existing license grants continue to apply.
