# Simultaneous half-integer shifts and Lambert subseries

[Hexagon 2612.01404v1](https://hexagonmath.org/2612.01404v1) · [Paper](../output/pdf/signed-semiprime-lambert-sums.pdf) · [Statements](SignedPairsChallenge.lean) · [Proofs](SignedPairs.lean) · [Metadata](formalization.yaml)

Lean proves a simultaneous half-integer shift bound for finite families of real vectors. It derives the difference criterion and the integer relation test for almost disjoint subseries from Theorem 1.

## Scope

The shift argument uses the explicit inequality card(I) times 3^d less than 2^d times 2^(d−t) and gives distance at least t/4. Theorem 1 for bounded integer weights, including convergence, is an input to the subseries results. Its graph construction, sieve and error estimates remain outside the proof.

| Lean theorem | Part of the paper checked |
| --- | --- |
| [`mass`](SignedPairs.lean#L33) | Section 3, total weight of binary choices |
| [`common_bits`](SignedPairs.lean#L41) | Section 3, simultaneous lower bound on matching coordinates |
| [`half_separation`](SignedPairs.lean#L63) | Section 3, a choice between zero and one half |
| [`universal_shift`](SignedPairs.lean#L77) | Section 3, simultaneous distance from every integer vector |
| [`difference`](SignedPairs.lean#L103) | Section 1, rational difference and finite symmetric difference given Theorem 1 |
| [`independent`](SignedPairs.lean#L125) | Section 1, integer relations on infinite sets with finite pairwise intersections given Theorem 1 |

## Reproduce the checks

From this directory, with Lean and Mathlib pinned to 4.36.0, run

```sh
lake exe cache get
lake --wfail build SignedPairsSolution
lake build SignedPairsChallenge
sh compare.sh
```

The [Solution](SignedPairsSolution.lean) imports the proofs. The independent Challenge contains statement placeholders so Comparator can check the [target list](comparator.json) against a separate specification. The proof module contains no placeholders. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [comparison script](compare.sh) needs `leanexport` and the Lake Comparator command. It forwards extra options to Comparator. For independent replay, specify a local configuration with con-ron and nanoda alongside the Lean kernel.
