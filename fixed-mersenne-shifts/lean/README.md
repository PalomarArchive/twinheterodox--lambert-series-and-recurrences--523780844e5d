# Rational subsums with fixed sparse Mersenne shifts

[Paper on Hexagon](https://hexagonmath.org/2612.02532v1) · [Statements](FixedShiftsChallenge.lean) · [Proofs](FixedShifts.lean) · [Scope and credits](formalization.yaml)

Lean proves all eight selected results as stated. They include a single sparse pattern for all positive rationals, a logarithmic bound for finite lists, the polynomial bound for ordinary greedy search, the strict gap, uniqueness, unbounded delay, almost-everywhere infinite representation and the restoration criterion.

## Gap, representation and restoration

- `FixedShifts.gap` — At each exponent the sum of all subsequent terms is strictly smaller than that term.

- `FixedShifts.unique` — The map from Boolean sequences to real subsums is injective, including finite selections.

- `FixedShifts.delay` — For every real a < b and natural N there is a rational x in (a,b) such that x divided by 2^m has no representation for any m from 0 through N.

- `FixedShifts.almost_every` — Section 1. For every fixed pattern of changes and Lebesgue-almost every positive real x, every sufficiently late halving of x has an infinite representation.

- `FixedShifts.restore` — Corollary 10. For any rational subsum with the changed indices of summable reciprocal mass, restoring the original denominators with the same selection gives a rational number exactly when only finitely many selected terms were changed.

## Sparse constructions and the greedy bound

The full ordinary Lambert sum ∑_{d ≥ 1} 1/(2^d − 1) is irrational. This is the theorem on page 63 of [On arithmetical properties of Lambert series](https://www.renyi.hu/~p_erdos/1948-04.pdf), with t = 2.

[FullSum](FixedShifts/FullSum.lean) proves irrationality by applying the [coloring lemma](FixedShifts/LambertVariation/Common.lean) to the constant sequence 1. If the sum were rational, then for any sufficiently large prime p the lemma with ε = 1 would give an index n for which the sum over unitary divisors of p is odd. Those divisors are 1 and p. The two coefficients at n and np add to 2.

- `FixedShifts.all_rationals` — Theorem 1. For any g tending to infinity and any prescribed unchanged initial segment, a single pattern with finite reciprocal mass and eventually at most g(N) floor(log₂ N) changes through N represents every sufficiently late halving of each positive rational by infinitely many terms.

- `FixedShifts.finite_list` — Theorem 1, finite list. Given a finite set of rationals and any prescribed unchanged initial segment, one pattern with finite reciprocal mass and at most C floor(log₂ N) changes through N for every N gives infinite representations of all sufficiently late halvings of each positive member.

- `FixedShifts.ordinary_horizon` — Theorem 2. For each positive rational x some δ > 0 works for all sufficiently large m. After every step through floor(m^(1+δ)), the ordinary greedy remainder for x/2^m is bounded above by the entire unused tail after that step.

## Reading the statements

The index i starts at zero and represents exponent d = i + 1. The shift bit E i lowers the denominator by one for i ≥ 2. The selection bit D i chooses the term. The filter in through E N counts bits with i < N, exactly the exponents through N for a pattern with the first two bits off. Choose b ≥ 2 in either construction. The condition light E uses reciprocal indices. For i ≥ 2 the inequalities 1/(i+1) ≤ 1/i ≤ 2/(i+1) give the same summability condition as for reciprocal exponents.

The pattern is chosen before x in the first construction. The starting halving can depend on x. Uniqueness follows from the second result for either construction. For a real cutoff X, one may use the eventual lower envelope of g on each interval [N,N+1) to obtain the integer allowance, setting it arbitrarily on the initial intervals. This envelope still tends to infinity. The count through X equals the count through floor(X).

## How the proofs work

The Boolean value at n selects exponent n + 1. The first two shift bits are ignored. For the tail after exponent d the geometric majorant at offset i + 1 is 2^(-i-1) / (2^d - 1). The comparison is strict at i = 1. This also proves convergence for every selection. At the first differing bit the entire tail cannot erase the difference. The continuous injection of the compact binary sequence space has closed, totally disconnected image. Successive interval refinements avoid each of its finitely many dilates, then rational density gives a witness.

[Almost](FixedShifts/Almost.lean) proves the result for real targets by excluding small intervals where a finite greedy step could leave a gap. Summable bounds on the measures make the exceptional set null. Keeping a strictly positive remainder gives infinitely many choices. [Restore](FixedShifts/Restore.lean) expresses twice the change in the sum as a sparse series with coefficients supported on the changed positions and their predecessors. The checked sparse Lambert theorem and the parity of those coefficients detect finite use.

For the rational targets the first obstruction is a finite selected sum in an extremely short interval. [Readout](FixedShifts/Readout.lean) bounds errors from reading the selected terms at different spacings. The construction chooses many test positions at once. A divisor sieve controls conflicting choices and protects previously fixed changes. [Schedules](FixedShifts/Schedules.lean) handles the two counting bounds.

[Threshold](FixedShifts/Threshold.lean) excludes arbitrarily large obstructions by taking a limit. The sampling positions become divisible by each fixed period. Rationality places the corrected readings on a discrete lattice. The irrationality proved in [FullSum](FixedShifts/FullSum.lean) excludes a degenerate limit. Doubling relations and the overlap inequalities then give a contradiction. [ListsOfTargets](FixedShifts/ListsOfTargets.lean) applies this to the two sparse constructions. [Horizon](FixedShifts/Horizon.lean) uses the same obstruction argument within the polynomial range where the ordinary weights suffice.

## Limits of the result

The disagreement result for different halvings, the variant allowing a new selection after restoration, the exact measure of the tail set and the computational examples are outside this selection. The general subsum problem remains open.

## Reused proofs

The following proof modules come from earlier papers by twinheterodox. The only changes are the module paths of local imports. They are compiled and checked in this project.

- [LambertVariation](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/25d47ed5e5d0888c54073a71532dd15c456c47c9/lambert-sum-variation/lean/LambertVariation) has 70 modules here.
- [SparseLambert](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/b61826511db4708f5494c2aab2b1e928a757b65d/sparse-lambert-sums/lean/SparseLambert) has 17 modules here.
- [CoprimeSums](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/00c263ff11582d777c3cfa222ecdbfcd77471b2c/coprime-fibonacci-lucas/lean/CoprimeSums) has 4 modules here.
- [PrimeWords](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/ccb6f0e7ae511351a5a24dac88c8b9b85c39e50a/ordered-prime-lambert-sums/lean/PrimeWords) has 12 modules here.

Several new modules adapt proof arguments from the linked PrimeWords project. RatioDiv and DivMean generalize Ratio and Moments to all divisors. Radius adapts Sift, Sites, Strata and Mass to a variable radius. Reserve adapts Select to a cardinality estimate.

## Reproduce the checks

From this directory with the pinned Lean 4.36.0 and Mathlib dependencies, run

```sh
lake --wfail build FixedShiftsSolution
sh compare.sh
```

The second command requires the Comparator and Lean export tools on the search path. The comparison uses the [target list](comparator.json). Only the separate Challenge uses statement placeholders. The proof was replayed independently with Lean, con-ron and nanoda. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Prepared with OpenAI Codex. The [metadata](formalization.yaml) distinguishes the paper preparation and audits from the subsequent Lean work.
