# How many repeat positions must a common list offer?

[Paper on Hexagon](https://hexagonmath.org/2612.03199v1) · [Statements](RareRepeatsChallenge.lean) · [Proofs](RareRepeats.lean) · [Scope and credits](formalization.yaml)

Represent each sufficiently small positive dyadic rational as a sum of terms 1/(2ⁿ − 1), using each term at most twice. Suppose that beyond a fixed cutoff the repeats must lie in one common list E and consecutive repeats must satisfy i′ > i^(1+η) for some fixed η > 0. Even allowing finite sums, E must offer at least (η/2)(log₂ X)² − (3 + 3η/2) log₂ X positions through X for all sufficiently large X.

## Verified results

- `RareRepeats.hole` — Every closed interval of length 0 < s ≤ 1 contains a closed interval of length s²/8192 at distance at least s²/8192 from any one prescribed translate of the ordinary subsum set. Lemma 11.
- `RareRepeats.local_bound` — For every δ > 0 and all sufficiently large integers n, E contains at least η log₂ n − 1 − δ positions in (n, 2n]. Theorem 4, first inequality.
- `RareRepeats.total_bound` — For all sufficiently large real X, E contains at least (η/2)(log₂ X)² − (3 + 3η/2) log₂ X positions in [1, X]. Theorem 4, second inequality.

## Proof

Write $w_n=1/(2^n-1)$ and let $R_n$ be the sum of all terms after $n$. Two successive comparisons of a term with twice its successor give $w_n-R_n \ge (5/8)4^{-n}$. Comparing finite prefixes shows that other prefixes cannot fill this gap. This gives the interval in Lemma 11.

Consider dyadics strictly between $R_n+(9/16)4^{-n}$ and $R_n+(10/16)4^{-n}$. For large $n$ the first repeat must lie in $(n,2n]$, and all later repeats together contribute at most the tail after $\lfloor n^{1+\eta}\rfloor$. Each of the $k$ possible first repeats gives a translate of the ordinary subsum set. Applying Lemma 11 once per translate leaves an interval far enough from every translate to force $n^{1+\eta}<(2n+17)2^k$ by dyadic density. Taking logarithms gives the local estimate. Summing over disjoint intervals with $n$ a power of two gives the cumulative estimate.

## Scope

The proof uses only the hypotheses in Theorem 4. Two Boolean sequences select the first and second copies of each term, with second copies allowed only at selected positions. Both finite and infinite selections are permitted. Requiring the spacing inequality for every later repeat is equivalent to requiring it for the next one, which is the least later repeat. The cutoff is common to all targets. The local bound expresses the vanishing loss using arbitrary positive δ. The constructions of sparse binary expansions, representations with repeats and signed differences, the sieve, the reciprocal mass estimate, the Liouville results and the remaining examples and corollaries are outside this proof.

## Reproduce the checks

From this directory with the pinned Lean 4.36.0 and Mathlib dependencies, run

```sh
lake --wfail build RareRepeatsSolution
sh compare.sh
```

The second command requires the Comparator and Lean export tools on the search path. The comparison uses the [target list](comparator.json). Only the separate Challenge uses statement placeholders. The proof was replayed independently with Lean, con-ron and nanoda. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Prepared with OpenAI Codex. The [metadata](formalization.yaml) distinguishes the paper preparation and audits from the subsequent Lean work.
