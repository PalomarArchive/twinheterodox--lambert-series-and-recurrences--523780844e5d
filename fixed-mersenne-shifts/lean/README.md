# Gaps, uniqueness and arbitrary delays for fixed Mersenne shifts

[Paper on Hexagon](https://hexagonmath.org/2612.02532v1) · [Statements](FixedShiftsChallenge.lean) · [Proofs](FixedShifts.lean) · [Scope and credits](formalization.yaml)

For any fixed choice of shifts 1 or 2 from exponent 3 on, every term exceeds the entire following tail. Every subsum has a unique selection. In every open interval and for every N, some rational misses the subsum set at all halving indices from 0 through N.

## Verified results

- `FixedShifts.gap` — At each exponent the sum of all subsequent terms is strictly smaller than that term. Section 1, gap inequality for every allowed list.
- `FixedShifts.unique` — The map from Boolean sequences to real subsums is injective, including finite selections. Section 1, uniqueness.
- `FixedShifts.delay` — For every real a < b and natural N there is a rational x in (a,b) such that x divided by 2^m has no representation for any m from 0 through N. Section 1, unbounded delay in every interval.

## Proof

The Boolean value at n selects exponent n + 1. The first two shift bits are ignored. For the tail after exponent d the geometric majorant at offset i + 1 is 2^(-i-1) / (2^d - 1). The comparison is strict at i = 1. This also proves convergence for every selection. At the first differing bit the entire tail cannot erase the difference. The continuous injection of the compact binary sequence space has closed, totally disconnected image. Successive interval refinements avoid each of its finitely many dilates, then rational density gives a witness.

## Scope

The delay result includes index zero and all real open intervals. The proof avoids one closed set at a time. It does not infer that any rational is missed at all indices. The sparse construction for rational targets, the almost-everywhere result, the greedy survival bound, disagreement and restoration are outside this proof.

## Reproduce the checks

From this directory with the pinned Lean 4.36.0 and Mathlib dependencies, run

```sh
lake --wfail build FixedShiftsSolution
sh compare.sh
```

The second command requires the Comparator and Lean export tools on the search path. The comparison uses the [target list](comparator.json). Only the separate Challenge uses statement placeholders. The proof was replayed independently with Lean, con-ron and nanoda. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Prepared with OpenAI Codex. The [metadata](formalization.yaml) distinguishes the paper preparation and audits from the subsequent Lean work.
