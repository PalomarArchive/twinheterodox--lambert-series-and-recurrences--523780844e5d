# Frequencies of digit blocks in sparse Lambert sums

[Paper](../output/pdf/prime-square-lambert-digits.pdf) · [Hexagon 2611.01509v1](https://hexagonmath.org/2611.01509v1) · [Statements](LambertDigitsChallenge.lean) · [Proof modules](LambertDigits/) · [Target list](comparator.json)

Every finite binary word occurs with positive limiting frequency in the fractional expansion of the sum of $1/(2^{p^2}-1)$ over primes $p$. Lean also verifies the bounds on the proportion of ones, including the finite arithmetic.

## Reading the proofs

| Paper | Lean statements and argument |
| --- | --- |
| Theorem 1 | [`prime_blocks`](LambertDigits/AllBlocks.lean) specializes the general law to prime squares. [`binary_mean`](LambertDigits/Binary.lean) identifies the limiting frequency of ones with the mean fractional part. [`prime_bounds`](LambertDigits/Certified.lean) proves the numerical bounds. |
| Theorem 2 | [`independent_residues`](LambertDigits/Independence.lean) gives the exact joint probability of any finite tuple. [`sparse_irrational`](LambertDigits/Coprime.lean), [`full_support`](LambertDigits/Density.lean) and [`all_blocks`](LambertDigits/AllBlocks.lean) give positive limiting frequencies. The general signed results below apply to the indicator of the exponent set. |
| Theorem 3 | [Almost sure convergence](LambertDigits/Phases.lean), [weak convergence](LambertDigits/Distribution.lean), [invariance and ergodicity](LambertDigits/Invariant.lean), [orbit closure](LambertDigits/Support.lean), [atomlessness](LambertDigits/Atoms.lean), [singularity](LambertDigits/Singular.lean), [block frequencies](LambertDigits/Words.lean) and [nonnormality](LambertDigits/Normal.lean). |
| Shift limit in Section 3 | [`disagreement_frequency`](LambertDigits/Agreement.lean) gives the inner limit for each lag. [`shift_limit`](LambertDigits/Repeat.lean) gives the outer limit for any sequence eventually divisible by each active exponent. This includes the successive least common multiples. |

The [probability space](LambertDigits/Space.lean) is the closure of the diagonal integers in the product of the finite residue groups, with normalized Haar measure. The [residue formula](LambertDigits/Uniform.lean) averages over one complete period. A coefficient at index zero contributes zero. The [empirical laws](LambertDigits/Distribution.lean) use $N+1$ samples to allow $N=0$. Word frequencies count the overlapping starts at positions $1$ through $N$.

For singularity, [mean rigidity](LambertDigits/Rigidity.lean) along factorial shifts lets us bound the mass of every measure dominated by both the limiting law and Lebesgue measure. Each such measure has mass zero. If every word had the uniform frequency, the distribution function on the unit interval would agree with Lebesgue measure on the entire interval.

## Numerical scope

[`prime_bounds`](LambertDigits/Certified.lean) proves the interval $[0.383422,0.385089]$ for the limiting frequency of ones. The argument uses the same [rounding identity](LambertDigits/Grid.lean) and [carry estimate](LambertDigits/Enclosure.lean) as the paper. Lean checks a different finite calculation so that the proof can be replayed by the kernel.

1. Round each contribution down on a grid of $M=16384$ cells. Use the primes through 30,000. The [initial sum](LambertDigits/Squares.lean) and [eight residue classes modulo 30](LambertDigits/Wheel.lean) bound the mean error by $0.47/M + 1/110000$.
2. Start with the 36 pairs of phases for 2 and 3. For each larger prime $p$, exactly $p^2-14$ phases give zero displacement. The other fourteen give the shifts $1,2,4,\ldots,8192$ in grid cells. [Chinese remaindering](LambertDigits/Sampling.lean) and the [sieve proof](LambertDigits/Sieve.lean) account for every prime and every residue.
3. Let $v$ be the mean fractional grid value and let $w$ be the probability of reaching the last 465 cells. The two quantities $1-v$ and $v+1-w$ are means of nonnegative scores. [Discarding terms](LambertDigits/Increments.lean) with more than seven nonzero shifts from primes above 3 gives lower bounds for both means. The denominator still counts all choices.
4. The [packed calculation](LambertDigits/Numbers.lean) groups the remaining terms by their number of nonzero shifts. [The score identities](LambertDigits/Weights.lean) justify the integer computation. The [multiplicities](LambertDigits/Counts.lean) and [averaging argument](LambertDigits/Estimate.lean) give $1-v\ge 0.614949$ and $v+1-w\ge 1.384813$. Applying the carry estimate with $q=465/M$ yields the claimed interval.

The [original calculation](../checks/certify_frequency.py) and [cross-check](../checks/crosscheck.py) reproduce the manuscript's estimates with the 12,000 cutoff. The proof of the final interval requires neither program. [`propagation`](LambertDigits/Bounds.lean) also gives the general implication for the original choice of 682 cells.

## Verification

The project uses Lean and Mathlib 4.36.0. Keep the [sibling project](../../sparse-lambert-sums/lean/README.md) in the same checkout. It supplies the rationality criterion and estimates on translated series.

From this directory run

```sh
lake exe cache get
lake --wfail build LambertDigitsSolution
sh compare.sh
make -C .. check
```

The [solution](LambertDigitsSolution.lean) uses only propositional extensionality, classical choice and quotient soundness. The separate Challenge contains statement placeholders for Comparator. The final command runs the two numerical checks with Python and NumPy.
