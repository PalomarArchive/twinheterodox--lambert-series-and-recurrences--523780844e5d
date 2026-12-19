# Rational relations among Lambert sums over quadratic forms

**twinheterodox**<br>
Prepared with Codex

[Read the paper](output/pdf/quadratic-form-lambert-sums.pdf) · [LaTeX source](paper/quadratic-form-lambert-sums.tex) · [Verification ZIP](output/pdf/quadratic-form-lambert-sums-checks.zip) · [Checks](checks/README.md) · [Sources](sources/README.md) · [Review guide](review/README.md)

For each positive integer $n$, ask two questions. Is it a value of $x^2+3y^2$? Is it a value of $x^2+11y^2$? Add $1/(2^n-1)$ to one of four sums according to the answers.

| Represented by | Both | First only | Second only | Neither |
| --- | ---: | ---: | ---: | ---: |
| Least exponent | 1 | 3 | 11 | 2 |
| Sum | $A$ | $B$ | $C$ | $D$ |

The sums for the individual forms are $A+B$ and $A+C$. Could their difference be rational?

**No.** The numbers $1,A,B,C,D$ are linearly independent over the rationals. Independence persists when we also include all four sums at every base $4,8,16,\ldots$.

## What the paper proves

Write $L_b(S)=\sum_{n\in S}1/(b^n-1)$, where $b\ge2$ is an integer. We count each represented integer once.

- **Theorem 1.** Combine any finite list of tests for representation by integral binary quadratic forms, with optional congruences and primitivity. A rational combination of the resulting sums at bases $b^j$ is rational precisely when the weights at each exponent cancel after grouping terms over the same denominator. If each set is changed at $O_\eta(X^\eta)$ positions through $X$ for every $\eta>0$, eventual cancellation is necessary and sufficient.
- **Corollary 6.** For two positive definite forms at a fixed base, their sums are linearly independent together with 1 unless they represent the same integers. The classical Delone–Watson classification identifies every exception.
- **Theorem 7.** For one form from each of any number of distinct quadratic fields, the individual sums at every positive power of $b$ are jointly independent with 1, under the stated hypotheses. This includes $x^2+ky^2$ for all positive squarefree $k$ simultaneously.
- **Theorem 8.** For $r$ distinct odd primes $q$, each of the $2^r$ patterns of representation by $x^2+qy^2$ occurs on a positive proportion of the primes. The sums for all patterns and all positive powers of $b$ are jointly independent with 1.

The first step is to find many primes preserving every answer. The second uses [our earlier estimate for signed coefficients](https://hexagonmath.org/2612.03097v1). The result concerns a family of selections in [Erdős Problem 257](https://www.erdosproblems.com/257). The arbitrary infinite set remains outside the argument.

## Lean

[Verified statements and proof sources](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/462f032769a1f0dc8281c55f6308887db6378955/quadratic-form-lambert-sums/lean/README.md) · [Current project](lean/README.md)

Lemma 3 is proved as stated. For Q(x,y) = ax² + cxy + dy² and Δ = c² − 4ad, let p = u² − Δv² be a prime that does not divide 2Δ. Then Q represents n if and only if it represents pn. The equivalence includes primitive representations and, when u ≡ 1 and v ≡ 0 modulo m, any prescribed pair of residue classes. The existence and density of common primes, rationality of Lambert sums, sparse changes, independence results and pattern counts are outside this formalization.

## Reproduce

From this directory, run

```sh
python3 checks/check.py
python3 tools/build_paper.py
```

The arithmetic tests use the Python standard library. The build also requires the repository's root `LICENSE`, pdfLaTeX with the packages listed in the source, and Poppler's `pdfinfo`. The builder compiles in two clean directories, compares the results, generates the verification ZIP twice, and replays it after extraction. The [build record](paper/build-record.json) gives the compiler and checksums.

The [Apache License, Version 2.0](../LICENSE) applies to project-owned material.
