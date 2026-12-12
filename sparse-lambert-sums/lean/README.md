# Rational relations among sparse Lambert sums

[Hexagon 2611.01392v1](https://hexagonmath.org/2611.01392v1) · [Paper](../output/pdf/sparse-lambert-sums.pdf) · [Statements](SparseLambertChallenge.lean) · [Proofs](SparseLambert/) · [Provenance](formalization.yaml)

For any integer base $b\ge 2$ and signed integer coefficients with $\sum_{d\ge 1}|a_d|/d<\infty$, the series $\sum_{d\ge 1} a_d/(b^d-1)$ is rational exactly when only finitely many coefficients are nonzero. The proof uses the paper's summability hypothesis and allows unbounded coefficients.

## Results

| Paper | Lean proof | Conclusion |
| --- | --- | --- |
| Theorem 1 | [absolute and rational_iff](SparseLambert/Rational.lean) | Absolute convergence and the finite-support criterion in both directions. |
| Corollary 2 | [difference](SparseLambert/Sets.lean) | If the symmetric difference has finite reciprocal sum, the two selections have rational difference exactly when they differ finitely often. Neither selection needs a finite reciprocal sum. |
| Section 1 | [relations](SparseLambert/Relations.lean) | A finite rational linear combination is rational exactly when the combined coefficient vanishes at every sufficiently large exponent. |
| Corollary 5 | [plus](SparseLambert/Plus.lean) and [negative](SparseLambert/Negative.lean) | The same criterion holds separately for $b^d+1$ and $(-b)^d-1$. |

[Definitions](SparseLambert/Definitions.lean) uses natural indices. At zero the ordinary and negative-base terms, and the term in the summability hypothesis, vanish by Lean's convention for division by zero. The plus sum starts at one explicitly. Changing one coefficient at zero cannot affect finiteness of support.

## How the proof isolates a coefficient

Suppose the sum has denominator $Q$. The [translation identity](SparseLambert/Grid.lean) keeps each integer translate in $Q^{-1}\mathbb Z$. For each large $d$ the proof constructs a signed sum of translates on this same grid.

1. A [period estimate](SparseLambert/Average.lean) and a [bound for incomplete samples](SparseLambert/Prefix.lean) give a [finite choice of a translate](SparseLambert/Select.lean) in each prescribed residue class with an arbitrarily small tail.
2. One [coprime multiplier](SparseLambert/Choices.lean) selects all shifts. A [pairing of subsets](SparseLambert/Cancel.lean) cancels each exponent that is not divisible by $d$. The other corners have a [gap](SparseLambert/Separation.lean) exceeding the integer square root of $d$.
3. With $h=3(\lfloor\log_2 d\rfloor+1)$, [detection](SparseLambert/Detection.lean) bounds the error after scaling by $b^h$ by $(1+2S(a))/d^2$. A nonzero coefficient would produce a nonzero grid point of magnitude less than $1/Q$. The [contradiction](SparseLambert/Obstruction.lean) forces eventual vanishing.

This finite argument replaces the use of the full limiting grid lemma. The exact progression mean, the particular shifts of Lemma 4, the partition application and the examples outside the summability assumption are outside the target list.

## Verification

From this directory with Lean 4.36.0 run

```sh
lake exe cache get
lake build SparseLambertSolution
sh compare.sh
```

The [solution](SparseLambertSolution.lean) imports the proofs. Only the separate Challenge contains proof placeholders. The [Comparator configuration](comparator.json) checks fifteen statements with the standard axioms of propositional extensionality, classical choice and quotient soundness.
