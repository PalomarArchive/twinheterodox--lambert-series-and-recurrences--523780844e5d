# Sparse binary digits and rare repetitions in Mersenne subsums

[Paper on Hexagon](https://hexagonmath.org/2612.03199v1) · [Statements](RareRepeatsChallenge.lean) · [Proofs](RareRepeats.lean) · [Scope and credits](formalization.yaml)

Lean proves the interval lemma and both lower bounds on common lists. With a prime number theorem error bound it constructs representations of every sufficiently small positive real using separated repeats. With the additional inputs of Erdős on irrationality and Ringer on thin series, it proves the sparse binary and divergence results and constructs disjoint Liouville pairs at the stated rational distances.

## Constructions

- `listed` — Theorem 1 and the divergence consequence of Proposition 2. After any finite initial decisions, continuum many distinct Liouville sums have O(log log X) binary ones through X. All sufficiently late ones can be required to lie among primes, among squares or on one fixed list as in the repeat result. The selected exponents in each sum have divergent reciprocal sum. The same fixed list works for both constructions.
- `common_repeats` — Theorem 3, small targets. One list with O((log X)²) entries through X and one δ > 0 suffice to write every sufficiently small positive real as an infinite Mersenne subsum with a second copy allowed only on the list. Repeats i < j satisfy j > i^(1+δ) and each representation uses O(log log X) repeats through X.
- `signed` — Theorem 5, existence. For every rational x of even reduced denominator with 0 < x < W there are disjoint infinite selections whose sums are Liouville numbers and whose first sum minus the second equals x.

[Ordinary](RareRepeats/Ordinary.lean) gives an injection from infinite Boolean sequences into the resulting **values**. [BinaryDigits](RareRepeats/BinaryDigits.lean) reads the i-th digit from the parity of the integer part of 2^i times the sum. [SparseDigits](RareRepeats/SparseDigits.lean) counts these positions and uses long gaps between them to contradict the thin-series bound if the reciprocal sum converges.

A possible repeat and a possible binary digit both lead to a finite test of the remaining sum. [Early](RareRepeats/Early.lean) and [Late](RareRepeats/Late.lean) bound the failures. [Available](RareRepeats/Available.lean) supplies two surviving choices. [Catalogue](RareRepeats/Catalogue.lean) and [ListSize](RareRepeats/ListSize.lean) build a single list by selecting a prime in each dyadic cell where possible and using the left endpoint otherwise. [Represent](RareRepeats/Represent.lean) proves the infinite representation and the count of repeats.

[Signed](RareRepeats/Signed.lean) first chooses a finite signed prefix. If ordinary choices fail, [ForcedSign](RareRepeats/ForcedSign.lean) applies the repeat construction to the complement. If they succeed forever, [MassWindow](RareRepeats/MassWindow.lean) finds a zero followed by a one and another nearby one. [FreeSign](RareRepeats/FreeSign.lean) uses those positions to introduce a negative term. [Approximate](RareRepeats/Approximate.lean) proves the Liouville property for sparse sums and their rational translates.

## Literature hypotheses

The repeat result uses only the first input. The continuum and signed results use all three.

PrimeEstimate. For θ(x) the sum of log p over primes p ≤ x, every ε > 0 satisfies |θ(x) − x| (log x)² ≤ εx for all sufficiently large real x.

T. Trudgian, [Updating the error term in the prime number theorem](https://arxiv.org/pdf/1401.2689v2), Theorem 1 on page 3, taking the asymptotic consequence.

The full sum W = ∑_{n ≥ 1} 1/(2ⁿ − 1) is irrational.

P. Erdős, [On arithmetical properties of Lambert series](https://www.renyi.hu/~p_erdos/1948-04.pdf), J. Indian Math. Soc. 12 (1948), theorem on page 63 at t = 2.

ThinObstruction. If the reciprocals of the selected positive indices have finite sum, a rational Mersenne subsum has odd reduced denominator. An irrational such subsum y satisfies |y − p·2^(−h)| > 2^(−2h) for every integer p and all sufficiently large h.

S. Ringer, [The Erdős–Borwein constant and the digits of Lambert series](https://hexagonmath.org/2612.01141v1), Proposition 9.5(i), base two, Boolean coefficients and η = 1, including the rational consequence.

For the first input the exponential decay in the square root of log x dominates every fixed power of log x. In the last input an odd clearing denominator is equivalent to an odd reduced denominator. Integers already have denominator one. The index zero contributes zero and is absent from all counts.

## Unconditional results

- `RareRepeats.hole` — Every closed interval of length 0 < s ≤ 1 contains a closed interval of length s²/8192 at distance at least s²/8192 from any one prescribed translate of the ordinary subsum set. Lemma 11.
- `RareRepeats.local_bound` — For every δ > 0 and all sufficiently large integers n, E contains at least η log₂ n − 1 − δ positions in (n, 2n]. Theorem 4, first inequality.
- `RareRepeats.total_bound` — For all sufficiently large real X, E contains at least (η/2)(log₂ X)² − (3 + 3η/2) log₂ X positions in [1, X]. Theorem 4, second inequality.

### Lower bound proof

Write $w_n=1/(2^n-1)$ and let $R_n$ be the sum of all terms after $n$. Two successive comparisons of a term with twice its successor give $w_n-R_n \ge (5/8)4^{-n}$. Comparing finite prefixes shows that other prefixes cannot fill this gap. This gives the interval in Lemma 11.

Consider dyadics strictly between $R_n+(9/16)4^{-n}$ and $R_n+(10/16)4^{-n}$. For large $n$ the first repeat must lie in $(n,2n]$, and all later repeats together contribute at most the tail after $\lfloor n^{1+\eta}\rfloor$. Each of the $k$ possible first repeats gives a translate of the ordinary subsum set. Applying Lemma 11 once per translate leaves an interval far enough from every translate to force $n^{1+\eta}<(2n+17)2^k$ by dyadic density. Taking logarithms gives the local estimate. Summing over disjoint intervals with $n$ a power of two gives the cumulative estimate.

## Scope and credits

The stronger quantitative mass estimate, larger repeat targets, the prescribed grid formula and exponent, higher powers, and the multiplicity and avoidance refinements for signed differences are outside this selection.

The early argument adapts propagation and record lemmas from [Sparse Mersenne shifts](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/8325e9fe93c86865a27f9044797193641685acb6/sparse-mersenne-shifts/lean/MersenneShifts). The sieve adapts estimates from [Variation](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/25d47ed5e5d0888c54073a71532dd15c456c47c9/lambert-sum-variation/lean/LambertVariation). Both are by twinheterodox and the adaptations compile here.

## Reproduce the checks

From this directory with the pinned Lean 4.36.0 and Mathlib dependencies, run

```sh
lake --wfail build RareRepeatsSolution
sh compare.sh
```

The second command requires the Comparator and Lean export tools on the search path. The comparison uses the [target list](comparator.json). Only the separate Challenge uses statement placeholders. The proof was replayed independently with Lean, con-ron and nanoda. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Prepared with OpenAI Codex. The [metadata](formalization.yaml) distinguishes the paper preparation and audits from the subsequent Lean work.
