# A support bound for Boolean polynomials and odd faces

[Paper on Hexagon](https://hexagonmath.org/2612.03007v1) · [Statements](LambertVariationChallenge.lean) · [Proofs](LambertVariation.lean) · [Scope and credits](formalization.yaml)

For a Boolean polynomial in squarefree form with integer weight not divisible by 2^j, some nonempty family of its monomials has size plus the number of uncovered coordinates at most j. On at least jk coordinates this forces a face of dimension exactly k with odd weight, for every positive k.

## Verified results

- `LambertVariation.covering` — Some nonempty family F has at most j members and misses at most j − |F| coordinates. Odd numbers of selected corners, covering lemma.
- `LambertVariation.odd_face` — For any positive k and at least jk coordinates, the same weight condition yields disjoint free and fixed-one sets inside the cube, with exactly k free directions and odd parity. Growing directions corollary, extraction of a face.

## Proof

Coordinates are natural labels. A point is the finite set of coordinates equal to one. Its bit is the parity of the number of monomials whose support it contains. Expanding the product of signs over the integers and counting completions gives a factor of two for every selected monomial and every missed coordinate. The constant term cancels. An odd support face exists because summing bits over a support recovers its coefficient modulo two. Splitting an odd face into two halves preserves oddness on at least one half.

## Scope

The joint bound strengthens the two separate inequalities of the lemma. The second result proves the finite extraction step for the full range of dimensions allowed by that bound. Labels can be any finite set of natural numbers, including prime coordinates. The Lambert series estimates, production of the divisor arrays, quantitative prime and shift results, coloring, examples and applications are outside this proof.

## Reproduce the checks

From this directory with the pinned Lean 4.36.0 and Mathlib dependencies, run

```sh
lake --wfail build LambertVariationSolution
sh compare.sh
```

The second command requires the Comparator and Lean export tools on the search path. The comparison uses the [target list](comparator.json). Only the separate Challenge uses statement placeholders. The proof was replayed independently with Lean, con-ron and nanoda. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Prepared with OpenAI Codex. The [metadata](formalization.yaml) distinguishes the paper preparation and audits from the subsequent Lean work.
