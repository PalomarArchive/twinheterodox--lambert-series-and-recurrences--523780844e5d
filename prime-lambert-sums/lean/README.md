# Signed prime Lambert sums and independence in arithmetic progressions

[Hexagon 2611.01221v1](https://hexagonmath.org/2611.01221v1) · [Manuscript](../paper/prime-lambert-sums.tex) · [Independent statements](PrimeLambertChallenge.lean) · [Metadata](formalization.yaml)

**Theorem 1 is conditional in this project.** Lean proves the finite contradiction from the sampling estimates in [Definitions](PrimeLambert/Definitions.lean). The paper supplies the analytic argument for those estimates. The common-modulus identity and its finite correction hold unconditionally.

For instance, $P_2(3)-P_5(6)=1/3$. The exceptional prime is 2. The theorem [correction](PrimeLambert/Refine.lean) evaluates the difference directly from the exact decomposition.

## Proof guide

| Source | Proof | Checked statement |
| --- | --- | --- |
| Section 2 | [Series](PrimeLambert/Series.lean), [Bits](PrimeLambert/Bits.lean), [Tails](PrimeLambert/Tails.lean) | Absolute convergence, expansion by distinct prime factors and integrality of all binary tails when the original sum is integral. |
| Section 2 | [Dilation](PrimeLambert/Dilation.lean), [Cube](PrimeLambert/Cube.lean) | Multiplication by a prime gives an exact square-divisibility correction. An involution cancels terms with equal shifts and opposite signs. |
| Lemma 2 | [Interpolation](PrimeLambert/Interpolation.lean), [Covariance](PrimeLambert/Covariance.lean) | Any $m$ distinct real nodes recover every count below $m$, including the 102-node case. Correlation errors for centered powers transfer to counts with factor $(\sum_j |c_j|)^2$. |
| Section 3 | [Residues](PrimeLambert/Residues.lean), [Cube](PrimeLambert/Cube.lean) | Distinct residues imply the one-hit law. Pairing signs gives symmetry. The second moment in angular units is $(2\pi w_q)^2(1-4^{-H})/(3\cdot 2^K q)$. |
| Section 4 | [Taylor](PrimeLambert/Taylor.lean), [Moments](PrimeLambert/Moments.lean) | The cosine Taylor remainder for any phase offset gives the finite discrepancy bound through an even moment. |
| Section 4 | [Tilt](PrimeLambert/Tilt.lean), [Model](PrimeLambert/Model.lean) | Exponential tilting bounds the top moment. Independence and symmetry give an absolute phase bound of $\exp(-V/4)$ for total angular variance $V$. |
| Theorem 1 | [Criterion](PrimeLambert/Criterion.lean), [Weights](PrimeLambert/Weights.lean) | Under the sampling hypothesis, bounded integer weights nonzero on a whole reduced class give irrationality. This covers arbitrary signs using modulus 1 and gives rational independence with 1 by clearing denominators. |
| Corollary 3 | [Partition](PrimeLambert/Partition.lean), [Refine](PrimeLambert/Refine.lean) | Exact decomposition for every positive common multiple. With independence at that modulus, rationality is equivalent to vanishing of all reduced weights, and the rational value is the exceptional sum. |

## Scope of the sampling hypothesis

For each such weight, `ClassEstimates` asks for one sufficiently good finite sample and independent model. The definition `Estimates` specifies the primes, signed vertices, tail indices, retained terms and model law. Angles include the factor $2\pi$. The bounds used in the proof are

- total average absolute error at most $1/4$ from discarded terms, a fixed phase and square corrections,
- independent symmetric residue contributions with magnitude at most $1/2$,
- $V\ge 8$ and $32\exp(4V)\le 2^M$ at an even order $M$,
- the sum of absolute moment discrepancies divided by the corresponding factorials through degree $M$ at most $1/8$.

Constructing these samples remains open in Lean. This includes the Tao–Teräväinen prime cube and two-point input, the bounds for omitted prime ranges, the progression-to-model comparison and the reciprocal-prime estimates using Williams. The positive-density extension and infinite-dimensional consequence are outside the target list.

## Verification

From this directory with Lean 4.36.0 run

```sh
lake exe cache get
lake build PrimeLambertSolution
sh compare.sh
```

The [solution](PrimeLambertSolution.lean) imports the proofs. Only the separate Challenge contains proof placeholders. The [Comparator configuration](comparator.json) checks nineteen statements with the standard axioms of propositional extensionality, classical choice and quotient soundness.
