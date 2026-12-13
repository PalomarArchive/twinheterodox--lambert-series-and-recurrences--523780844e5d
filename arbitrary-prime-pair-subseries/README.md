# Every infinite selection of prime pairs gives an irrational Lambert sum

Choose any infinite set $E$ of unordered pairs of distinct primes. For each integer base $b\ge 2$, the sum $\sum_{\{p,q\}\in E}1/(b^{pq}-1)$ is irrational.

At base two this answers [Erdős Problem 257](https://www.erdosproblems.com/257) for every infinite set of exponents that are products of two distinct primes.

[Read the paper](output/pdf/arbitrary-prime-pair-subseries.pdf) · [LaTeX source](paper/arbitrary-prime-pair-subseries.tex) · [Download the verification archive](output/pdf/arbitrary-prime-pair-subseries-checks.zip)

## Lean formalization

[Hexagon 2612.01288v1](https://hexagonmath.org/2612.01288v1) · [Pinned Lean proof](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/e8cccdc506d3cc83f84038ac1bdb0da6571eea96/arbitrary-prime-pair-subseries/lean/README.md) · [Statements](lean/PrimePairsChallenge.lean)

Lean proves Theorem 1 for arbitrary selections of pairs and for their sets of products. The [proof guide](lean/README.md) explains the alternate argument with composite denominators and a divisor average.

## Reproduce the finite checks

Run these commands from this directory or the root of the extracted verification archive with Python 3.10 or later. Both programs use the standard library.

```sh
python3 checks/check_compression.py
python3 checks/verify_audit.py
```

The first program tests the outer projections and the two-division identity. The independent program repeats those checks and tests the inner signed array, a two-layer congruence example, and the variance calculation for the block example. Compare their outputs with [the project results](checks/expected-output.txt) and [the audit results](checks/audit-expected-output.txt), respectively.

The independent December 11, 2026 audit reviewed the mathematics and exposition of the original fourteen-page draft and found no gap in Theorem 1 or the comparison in Section 8. This revision incorporates the audit and received targeted checks. Both verification programs matched their recorded outputs.

Project-owned material is available under the [Apache License, Version 2.0](../LICENSE).
