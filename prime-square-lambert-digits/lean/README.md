# Frequencies of digit blocks in sparse Lambert sums

[Paper](../output/pdf/prime-square-lambert-digits.pdf) · [Hexagon 2611.01509v1](https://hexagonmath.org/2611.01509v1) · [Statements](LambertDigitsChallenge.lean) · [Proof modules](LambertDigits/) · [Target list](comparator.json)

Every finite binary word occurs with positive limiting frequency in the fractional expansion of the sum of $1/(2^{p^2}-1)$ over primes $p$. The proof of this assertion uses no numerical certificate. The numerical interval for the proportion of ones uses four explicit finite estimates described below.

## Reading the proofs

| Paper | Lean statements and argument |
| --- | --- |
| Theorem 1 | [`prime_blocks`](LambertDigits/AllBlocks.lean) specializes the general law to prime squares. [`binary_mean`](LambertDigits/Binary.lean) identifies the limiting frequency of ones with the mean fractional part. [`prime_bounds`](LambertDigits/Bounds.lean) derives the numerical bounds from finite estimates. |
| Theorem 2 | [`independent_residues`](LambertDigits/Independence.lean) gives the exact joint probability of any finite tuple. [`sparse_irrational`](LambertDigits/Coprime.lean), [`full_support`](LambertDigits/Density.lean) and [`all_blocks`](LambertDigits/AllBlocks.lean) give positive limiting frequencies. The general signed results below apply to the indicator of the exponent set. |
| Theorem 3 | [Almost sure convergence](LambertDigits/Phases.lean), [weak convergence](LambertDigits/Distribution.lean), [invariance and ergodicity](LambertDigits/Invariant.lean), [orbit closure](LambertDigits/Support.lean), [atomlessness](LambertDigits/Atoms.lean), [singularity](LambertDigits/Singular.lean), [block frequencies](LambertDigits/Words.lean) and [nonnormality](LambertDigits/Normal.lean). |
| Shift limit in Section 3 | [`disagreement_frequency`](LambertDigits/Agreement.lean) gives the inner limit for each lag. [`shift_limit`](LambertDigits/Repeat.lean) gives the outer limit for any sequence eventually divisible by each active exponent. This includes the successive least common multiples. |

The [probability space](LambertDigits/Space.lean) is the closure of the diagonal integers in the product of the finite residue groups, with normalized Haar measure. The [residue formula](LambertDigits/Uniform.lean) averages over one complete period. A coefficient at index zero contributes zero. The [empirical laws](LambertDigits/Distribution.lean) use $N+1$ samples to allow $N=0$. Word frequencies count the overlapping starts at positions $1$ through $N$.

For singularity, [mean rigidity](LambertDigits/Rigidity.lean) along factorial shifts lets us bound the mass of every measure dominated by both the limiting law and Lebesgue measure. Each such measure has mass zero. If every word had the uniform frequency, the distribution function on the unit interval would agree with Lebesgue measure on the entire interval.

## Numerical scope

The [rounding proof](LambertDigits/Rounding.lean) rotates each phase through 14 steps. The [grid error identity](LambertDigits/Grid.lean) and [tail bound](LambertDigits/Tail.lean) control the lost mean. The [crossing estimate](LambertDigits/Enclosure.lean) allows for carries. The [final proof](LambertDigits/Bounds.lean) derives the interval $[0.383422,0.385089]$ using these four inputs, with $H=2^{46}$ and $M=16384$.

| Input to `prime_bounds` | Finite estimate |
| --- | --- |
| `hp` | The sum of the reciprocal prime squares through prime cutoff 12,000 is at most $1/2$. Rounding each contribution up in units of $1/H$ gives 31,823,514,985,670 units. |
| `ht` | The corresponding sum above 12,000 through 500,000 is at most $558038040/H$. Lean bounds the remaining infinite tail by $1/500000$. |
| `hm` | The mean fractional grid value is between $443929954002424257/(MH)$ and that value plus $11623950/H$. |
| `hw` | The probability of reaching the last 682 grid cells is at most $(46017897314+11623950)/H$. |

The last two estimates refer to exact finite averages over a common period. The factorial in the definitions is a convenient common multiple. The [convolution](../checks/certify_frequency.py) and [independent calculation](../checks/crosscheck.py) exploit the uniform product law to avoid enumerating this period. Rounding the counts down gives lower bounds on cell masses. The total missing mass bounds the error for both statistics. These finite estimates and the convolution algorithm are outside the kernel proof.

## Verification

The project uses Lean and Mathlib 4.36.0. Keep the [sibling project](../../sparse-lambert-sums/lean/README.md) in the same checkout. It supplies the rationality criterion and estimates on translated series.

From this directory run

```sh
lake exe cache get
lake build LambertDigitsSolution
sh compare.sh
make -C .. check
```

The [solution](LambertDigitsSolution.lean) uses only propositional extensionality, classical choice and quotient soundness. The separate Challenge contains statement placeholders for Comparator. The final command runs the two numerical checks with Python and NumPy.
