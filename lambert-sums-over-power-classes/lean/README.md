# Dependence for Lambert sums with signed bases

[Paper on Hexagon](https://hexagonmath.org/2612.03097v1) · [Statements](PowerClassesChallenge.lean) · [Proofs](PowerClasses.lean) · [Scope and credits](formalization.yaml)

The two sufficient conditions in Corollary 6 each give a rational relation. If every selected exponent is even, the two signs give equal sums. If the nonzero level polynomials coincide and divide 1 − z^r, the quotient supplies explicit coefficients at powers of the positive base. The coefficient at the negative base is one.

## Verified results

- `PowerClasses.odd_free` — If no odd exponent belongs to A, the two signed sums are equal. Corollary 6, case (i), sufficiency.
- `PowerClasses.relation` — For any real b ≥ 2 and positive period r, a common level polynomial P and rational quotient Q with P Q = 1 − z^r give the relation with coefficient polynomial 2(1 − z)Q − 1 at positive bases and coefficient one at −b. Corollary 6, case (ii), sufficiency.

## Proof

L uses positive exponents. The summand at zero vanishes in Lean. The proof bounds the summands at a positive base by a geometric sequence and reindexes along doubling. On coefficient sequences, D inserts zeros at odd positions and moves each entry from n to 2n. Writing O for the odd part of the indicator of A, the level pattern gives (1 − D^r) 1_A = P(D) O. Multiplication by Q(D) and cancellation by strong induction on positive indices recover O = Q(D) 1_A. For odd exponents the identity 1/(−x − 1) = −1/(x − 1) + 2/(x² − 1) then gives the stated relation between convergent series.

## Scope

For whole r-th power classes, membership is unchanged on multiplication by 2^r. Pattern uses just this periodicity and records the support S of P. Its constant coefficient is one because P is nonzero with zero-one coefficients and divides a polynomial with constant term one. Thus each odd t has either all levels absent or precisely S selected according as t is absent or present. The proof works for any set with this pattern. The finite sum uses the coefficients of Q directly, so no choice of a nontrivial relation is left implicit. Necessity, the independence and quantitative variation theorems, sparse edits, deletion criteria and separate examples remain outside this proof.

## Reproduce the checks

From this directory with the pinned Lean 4.36.0 and Mathlib dependencies, run

```sh
lake --wfail build PowerClassesSolution
sh compare.sh
```

The second command requires the Comparator and Lean export tools on the search path. The comparison uses the [target list](comparator.json). Only the separate Challenge uses statement placeholders. The proof was replayed independently with Lean, con-ron and nanoda. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Prepared with OpenAI Codex. The [metadata](formalization.yaml) distinguishes the paper preparation and audits from the subsequent Lean work.
