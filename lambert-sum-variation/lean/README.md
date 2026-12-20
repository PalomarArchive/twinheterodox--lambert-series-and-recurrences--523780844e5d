# Variation of the coefficients of a rational Lambert sum

[Paper on Hexagon](https://hexagonmath.org/2612.03007v1) · [Statements](LambertVariationChallenge.lean) · [Proofs](LambertVariation.lean) · [Scope and credits](formalization.yaml)

Lean proves the prime coloring in the abstract and the Boolean covering and odd face results. It derives all three variation bounds in the abstract from the relative hypergraph removal lemma of Conlon, Fox and Zhao.

## Statements

- `variation` — Abstract, variation. For bounded nonnegative integer coefficients of infinite support with rational Lambert sum in any integer base b ≥ 2 there are δ > 0 and B such that for every large X all shifts up to X^δ cause at least X^δ changes. Except for at most B primes p ≤ X^δ, the difference f(pn) − f(n) is nonzero at least X^δ times and changes at least X^δ times under each such shift, with all arguments at most X.
- `prime_coloring` — Abstract, prime coloring. For a binary indicator with infinite support and rational Lambert sum in base two, outside finitely many primes a finite coloring gives one sequence Y tending to infinity per color. For each fixed Q > 1 supported on that color, at least Y^(1−ε) positive n ≤ Y/Q have odd sum of f(nd) over unitary divisors d of Q, eventually for every ε > 0.
- `covering` — Some nonempty family F has at most j members and misses at most j − |F| coordinates.
- `odd_face` — For any positive k and at least jk coordinates, the same weight condition yields disjoint free and fixed-one sets inside the cube, with exactly k free directions and odd parity.

[Findings](LambertVariation/Findings.lean) gives the two abstract statements. The series uses natural number indices with the zero term equal to zero by Lean’s division convention. The hypotheses at zero can always be met by extending the sequence by zero there. All counts use positive indices.

In variationAt, regular f 1 measures changes of f itself. For a prime p, regular f p measures changes of f(pn) − f(n). The separate count altered measures where that difference is nonzero. The same exceptional set works for both counts at each X. Its size bound and the exponent are independent of X.

In prime_coloring only primes above L matter. Fixing the color fixes the entire sequence of cutoffs before Q and ε are chosen. The divisors in successful are exactly the d dividing Q that are coprime to Q/d. The theorem includes every monochromatic Q with repeated prime factors. The trivial upper bound Y completes the exponent asymptotic.

## One external hypothesis

Only variation uses [the relative hypergraph removal lemma](https://arxiv.org/pdf/1305.5440v2) of Conlon, Fox and Zhao, Definition 2.8 and Theorem 2.12. Its [Lean statement](LambertVariation/Removal.lean) is a theorem parameter. Lean proves the required prime distribution estimate.

Mesh.Removal. For every k ≥ 3 and ε > 0, some η > 0 works for all sufficiently large equal finite vertex classes. For the k edges omitting one coordinate each, let 0 ≤ g ≤ v be edge weights. If every subproduct of the doubled v edges has mean within η of one and the product of the g edges has mean at most η, there are deletion sets covering every tuple with deleted g mass at most ε on each edge.

Each edge j omits coordinate j. The two labels for the omitted coordinate give the same edge, so the doubled family uses one representative. The functions are extended to natural arguments and averaged over finite boxes. The deletion predicates are complements of the surviving edge sets. Their complexity bound is unused. The single tolerance η is the finite form of the asymptotic condition. If no such tolerance and size threshold worked, failures with tolerance 1/m and side length at least m would give a sequence satisfying the linear forms condition and violating Theorem 2.12.

## Main steps

[Expansion](LambertVariation/Expansion.lean) converts the Lambert sum to an ordinary series of divisor sums. Clearing denominators makes each shifted reading integral. [Supply](LambertVariation/Supply.lean) finds many pairwise coprime products with a large contribution while bounding larger contributions outside a fixed exceptional set. [Message](LambertVariation/Message.lean) shows how to recover a chosen bit from a reading.

[Majorant](LambertVariation/Majorant.lean) and [Primes](LambertVariation/Primes.lean) implement the finite sieve and the removal argument for prime configurations with growing modulus. [Roster](LambertVariation/Roster.lean) makes many shifts coincide. [Traffic](LambertVariation/Traffic.lean) bounds the loss when comparing their divisor sums. [Capacity](LambertVariation/Capacity.lean) proves the available residues cannot encode all bit patterns. [Exceptions](LambertVariation/Exceptions.lean) turns a failure of the variation bounds into such an encoding.

[Common](LambertVariation/Common.lean) proves the coloring separately using parity, a finite obstruction to disjoint bad tests and a common sequence chosen by diagonalization.

Coordinates are natural labels. A point is the finite set of coordinates equal to one. Its bit is the parity of the number of monomials whose support it contains. Expanding the product of signs over the integers and counting completions gives a factor of two for every selected monomial and every missed coordinate. The constant term cancels. An odd support face exists because summing bits over a support recovers its coefficient modulo two. Splitting an odd face into two halves preserves oddness on at least one half.

## Scope and credits

The additional lower cutoff for n, the variation bounds for higher prime powers, the valuation restrictions, the block theorem, the prescribed starting sequences and further refinements of the coloring, examples and applications lie outside this selection.

Expansion, Sample and Allowed adapt series expansions, counts on progressions and a reciprocal sum estimate from [Reciprocal mass](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/8b4f784a1eb93c2dd57edaf1a9309e0db9540f5d/reciprocal-mass/lean/ReciprocalMass), including material from Ordered prime colors and Reciprocal Fibonacci and Lucas sums. Strings adapts digit packing and image counting from [Prime pairs](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/e8cccdc506d3cc83f84038ac1bdb0da6571eea96/arbitrary-prime-pair-subseries/lean/PrimePairs/Digits.lean). These earlier projects are by twinheterodox. The adapted proofs compile here.

## Reproduce the checks

From this directory with the pinned Lean 4.36.0 and Mathlib dependencies, run

```sh
lake --wfail build LambertVariationSolution
sh compare.sh
```

The second command requires the Comparator and Lean export tools on the search path. The comparison uses the [target list](comparator.json). Only the separate Challenge uses statement placeholders. The proof was replayed independently with Lean, con-ron and nanoda. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Prepared with OpenAI Codex. The [metadata](formalization.yaml) distinguishes the paper preparation and audits from the subsequent Lean work.
