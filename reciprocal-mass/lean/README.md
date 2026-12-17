# Noncancellation of rational dilations on logarithmic blocks

[Paper on Hexagon](https://hexagonmath.org/2612.02914v1) · [Statements](ReciprocalMassChallenge.lean) · [Proofs](ReciprocalMass.lean) · [Scope and credits](formalization.yaml)

A nonzero finite rational combination of dilation indicators has unbounded support if infinitely many primes divide members of the set. The same holds for every infinite subset of the logarithmic blocks enlarged by primes and twice primes.

## Verified results

- `ReciprocalMass.fresh` — For a positive set with unbounded prime divisors, grouping the dilates by exponent produces a nonzero coefficient beyond every cutoff. Section 2, Corollary 3 proof, unbounded prime divisors.
- `ReciprocalMass.blocks` — For every unbounded subset of the logarithmic blocks together with primes and their doubles, each nonzero finitely supported rational multiplier yields nonzero grouped coefficients beyond every cutoff. Section 2, Corollary 3 proof, logarithmic blocks and their enlargement.

## Proof

S is the nonempty finite support of the multiplier. Its indices are positive. At n each j in S contributes c(j) if j divides n and n/j belongs to A. A fresh prime isolates a coefficient by taking the least member divisible by that prime and the least multiplier. For bounded prime factors, factorial multiples create arbitrarily long gaps in allowable block indices. Taking the first member beyond a gap isolates the least multiplier again. The inequalities on the natural logarithm include the left endpoint and exclude the right endpoint of each block.

## Scope

The proof strengthens the arithmetic conclusion by allowing every prime and its double in the enlarged set. It uses a factorial construction in place of the Chinese remainder theorem. No assertion about the mass or irrationality of this larger set is made. The analytic reciprocal mass estimates, the passage from rational Lambert sums to eventual cancellation, linear independence of the sums, counting asymptotics, comparisons with earlier criteria and the generating function characterization are outside this proof.

## Reproduce the checks

From this directory with the pinned Lean 4.36.0 and Mathlib dependencies, run

```sh
lake --wfail build ReciprocalMassSolution
sh compare.sh
```

The second command requires the Comparator and Lean export tools on the search path. The comparison uses the [target list](comparator.json). Only the separate Challenge uses statement placeholders. The proof was replayed independently with Lean, con-ron and nanoda. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Prepared with OpenAI Codex. The [metadata](formalization.yaml) distinguishes the paper preparation and audits from the subsequent Lean work.
