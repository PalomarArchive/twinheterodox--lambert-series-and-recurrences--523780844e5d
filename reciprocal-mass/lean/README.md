# Reciprocal mass of rational Lambert sums

[Paper on Hexagon](https://hexagonmath.org/2612.02914v1) · [Statements](ReciprocalMassChallenge.lean) · [Proofs](ReciprocalMass.lean) · [Scope and credits](formalization.yaml)

Lean proves the reciprocal mass bound, a localized bound for polynomial mass, the dilation criterion at lower normalized mass zero, the fresh-prime consequence and the composite example including counting, mass and independence for every infinite subset. The arithmetic noncancellation proof also covers the enlarged blocks.

All ten results use only the stated mathematical hypotheses. There are no extra literature assumptions.

## Results

- `lower` — Theorem 1. For any integer base b ≥ 2 and bounded signed integer sequence of infinite support, rationality of the Lambert sum forces support mass at least c T/log T for all sufficiently large x, where T = log log x.
- `restricted_mass` — Polynomial-mass conclusion after Theorem 2. If the support mass is eventually at most T^k, the same lower bound holds on exponents with a prime above (log x)² and small-prime part at most C (log T)³, with multiplicity. The cutoff tends to infinity and eventually exceeds this bound for every fixed C.
- `dilation` — Corollary 3. When the lower limit of normalized support mass is zero, a finite rational combination at positive powers of b is rational exactly when its grouped coefficients vanish eventually.
- `fresh_independent` — Corollary 3. Under the same mass condition, unbounded prime divisors of the positive support imply rational linear independence of the sums together with 1.
- `composite` — Section 2.1. Every member of the logarithmic blocks A₀ is composite.
- `block_count` — Section 2.1. The count of members of A₀ through x is asymptotic to x/log x.
- `block_mass` — Section 2.1. The reciprocal mass of A₀ differs from log log x by at most 10 for every sufficiently large x.
- `block_independent` — Section 2.1 and Corollary 3. For every infinite subset of A₀ the Lambert sums at all positive powers of b, together with 1, are linearly independent over the rationals.
- `fresh` — For a positive set with unbounded prime divisors, grouping the dilates by exponent produces a nonzero coefficient beyond every cutoff.
- `blocks` — For every unbounded subset of the logarithmic blocks together with primes and their doubles, each nonzero finitely supported rational multiplier yields nonzero grouped coefficients beyond every cutoff.

## Reading the statements

The series are indexed by natural numbers. The term at zero contributes zero under Lean’s division convention. Support mass counts each positive index once, whatever its coefficient. The finite set S lists positive powers of the base. Independence with 1 means that every nonempty finite combination of those sums with nonzero rational coefficients is irrational. Removing zero coefficients gives this form for any nontrivial relation involving a sum.

Thin means that the normalized mass is below each positive tolerance at arbitrarily large real cutoffs. The ratio is eventually nonnegative, so this expresses lower limit zero. Polynomial uses an eventual bound by a natural power of T. A larger exponent absorbs any fixed multiplicative constant and any fixed real exponent.

The restricted sum counts each qualifying index once. Its factorization is h v, with h positive and at most C (log T)³, v greater than 1 and every prime dividing v above the cutoff. The cutoff eventually exceeds the bound for h. Consequently h contains exactly the prime powers below or at the cutoff, including repeated factors. This proves the suitable-cutoff claim in the abstract by a different choice of cutoff from the paper.

## Proof route

[Results](ReciprocalMass/Results.lean) collects the main estimates and applications. Multiplying the sequence by a common denominator makes each shifted base expansion integral. [Record](ReciprocalMass/Record.lean) finds an exponent where replacing a single prime power changes the central digit. [Separate](ReciprocalMass/Separate.lean) proves that two lists agreeing around that place cannot both give readings close to integers.

[Transfer](ReciprocalMass/Transfer.lean) compares a sieve on an arithmetic progression with the periodic model. [Scale](ReciprocalMass/Scale.lean) picks endpoints controlling total, restricted and weighted mass. [Approximation](ReciprocalMass/Approximation.lean) sums bounds for the initial digits, later digits and the infinite tail. If the restricted mass were too small, [Obstruction](ReciprocalMass/Obstruction.lean) would give the forbidden pair of readings. The unrestricted bound follows by splitting according to whether total mass exceeds T.

[Count](ReciprocalMass/Count.lean) and [BlockMass](ReciprocalMass/BlockMass.lean) treat the explicit example. [Dilation](ReciprocalMass/Dilation.lean) clears rational denominators and groups by exponent. [Restricted](ReciprocalMass/Restricted.lean) bounds the restricted mass of a finite union of dilated blocks. The localized theorem forces eventual cancellation in a rational relation, and [Basic](ReciprocalMass/Basic.lean) excludes it.

S is the nonempty finite support of the multiplier. Its indices are positive. At n each j in S contributes c(j) if j divides n and n/j belongs to A. A fresh prime isolates a coefficient by taking the least member divisible by that prime and the least multiplier. For bounded prime factors, factorial multiples create arbitrarily long gaps in allowable block indices. Taking the first member beyond a gap isolates the least multiplier again. The inequalities on the natural logarithm include the left endpoint and exclude the right endpoint of each block.

## Scope and provenance

The full variable-J assertion and specific cutoff formula of Theorem 2, the analytic conclusions for blocks enlarged by primes and their doubles, the generating function characterization, other examples and comparisons with earlier criteria are outside this selection.

[Sample](ReciprocalMass/Sample.lean) adapts progression counts from [CoprimeSums](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/00c263ff11582d777c3cfa222ecdbfcd77471b2c/coprime-fibonacci-lucas/lean/CoprimeSums). [Expansion](ReciprocalMass/Expansion.lean) adapts series and tail arguments from [PrimeWords](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/ccb6f0e7ae511351a5a24dac88c8b9b85c39e50a/ordered-prime-lambert-sums/lean/PrimeWords). Both are earlier projects by twinheterodox. The adapted proofs compile in this package.

## Reproduce the checks

From this directory with the pinned Lean 4.36.0 and Mathlib dependencies, run

```sh
lake --wfail build ReciprocalMassSolution
sh compare.sh
```

The second command requires the Comparator and Lean export tools on the search path. The comparison uses the [target list](comparator.json). Only the separate Challenge uses statement placeholders. The proof was replayed independently with Lean, con-ron and nanoda. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Prepared with OpenAI Codex. The [metadata](formalization.yaml) distinguishes the paper preparation and audits from the subsequent Lean work.
