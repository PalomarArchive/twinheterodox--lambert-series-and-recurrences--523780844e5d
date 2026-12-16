# Signed prime Lambert sums and independence in arithmetic progressions

[Hexagon 2611.01221v1](https://hexagonmath.org/2611.01221v1) · [Manuscript](../paper/prime-lambert-sums.tex) · [Statements](PrimeLambertChallenge.lean) · [Proofs](PrimeLambert/) · [Metadata](formalization.yaml)

Every choice of signs gives an irrational sum over primes. At any modulus the reduced class sums and $1$ are linearly independent over the rationals. The proof in Lean uses a stronger result from [Prime Lambert sums at powers of one base](../../prime-lambert-sums-at-powers/lean/README.md).

## The proof in Lean

[Weights](PrimeLambert/Weights.lean) sets the base to $2$ and the index set to $\{1\}$ in [the finite-support criterion](../../prime-lambert-sums-at-powers/lean/PrimePowersLambert/Powers.lean). For bounded integer weights, rationality would force the weights to vanish at all sufficiently large primes. This gives `infinite_support` and all of the following consequences.

| Result | Declaration | Argument |
| --- | --- | --- |
| Theorem 1(i) | `signs` | A sign is nonzero at every prime. |
| Theorem 1(ii) | `classes` | Clear the denominators. Dirichlet’s theorem supplies arbitrarily large primes in any reduced class with nonzero coefficient. |
| Sections 1 and 4 | [`positive_share`, `square_mass`](PrimeLambert/Mass.lean) | Either lower bound forces infinite support. The first uses divergence of the reciprocal sum over primes. The second uses divergence of the iterated logarithm. |
| Section 1 | [`independent_classes`, `binary_count`, `infinite_dimension`](PrimeLambert/Dimension.lean) | The modulus $2^{k+1}$ supplies $2^k$ independent sums. No finite-dimensional rational subspace contains all of them. |
| Corollary 3 | [`refinement`](PrimeLambert/Partition.lean), [`rational_iff`, `correction`](PrimeLambert/Refine.lean) | Refine to any positive common multiple. The reduced weights must all vanish for rationality. The rational value is then the contribution of primes dividing that multiple. |

For instance, $P_2(3)-P_5(6)=1/3$. The exceptional prime is $2$.

## Additional checks of the paper’s argument

The paper proves Theorem 1 by sampling primes and comparing with independent residues. The theorem `nonintegral` in [Criterion](PrimeLambert/Criterion.lean) checks the last step under explicit finite [estimates](PrimeLambert/Definitions.lean). Constructing the sampling interval, proving the correlation bounds and comparing the full model with the prime sample lie outside this argument in Lean. None of the main results use these assumptions.

| Source | Proof | Checked statement |
| --- | --- | --- |
| Section 2 | [Series](PrimeLambert/Series.lean), [Bits](PrimeLambert/Bits.lean), [Tails](PrimeLambert/Tails.lean) | Absolute convergence, expansion by distinct prime factors and integrality of all binary tails when the original sum is integral. |
| Section 2 | [Dilation](PrimeLambert/Dilation.lean), [Cube](PrimeLambert/Cube.lean) | Multiplication by a prime gives an exact square-divisibility correction. An involution cancels terms with equal shifts and opposite signs. |
| Lemma 2 | [Interpolation](PrimeLambert/Interpolation.lean), [Covariance](PrimeLambert/Covariance.lean) | Any $m$ distinct real nodes recover every count below $m$, including the 102-node case. Correlation errors for centered powers transfer to counts with factor $(\sum_j |c_j|)^2$. |
| Section 3 | [Residues](PrimeLambert/Residues.lean), [Cube](PrimeLambert/Cube.lean) | Distinct residues imply the one-hit law. Pairing signs gives symmetry. The second moment in angular units is $(2\pi w_q)^2(1-4^{-H})/(3\cdot 2^K q)$. |
| Section 4 | [Taylor](PrimeLambert/Taylor.lean), [Moments](PrimeLambert/Moments.lean) | The cosine Taylor remainder for any phase offset gives the finite discrepancy bound through an even moment. |
| Section 4 | [Tilt](PrimeLambert/Tilt.lean), [Model](PrimeLambert/Model.lean) | Exponential tilting bounds the top moment. Independence and symmetry give an absolute phase bound of $\exp(-V/4)$ for total angular variance $V$. |

## Verification

Check out the repository with the sibling [sparse Lambert](../../sparse-lambert-sums/lean/README.md) and [prime-power](../../prime-lambert-sums-at-powers/lean/README.md) projects. With Lean 4.36.0, LeanExport and Comparator installed, run the following from this directory.

```sh
lake exe cache get
lake --wfail build PrimeLambertSolution
sh compare.sh
```

The [solution](PrimeLambertSolution.lean) imports the proofs. [Comparator](comparator.json) checks 25 statements against a separate Challenge that imports only Mathlib. Only the Challenge uses proof placeholders. The allowed axioms are propositional extensionality, classical choice and quotient soundness.
