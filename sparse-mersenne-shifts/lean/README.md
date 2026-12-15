# When must the denominators change?

[Paper on Hexagon](https://hexagonmath.org/2612.02147v1) · [Manuscript](../paper/sparse-mersenne-shifts.tex) · [Statements](MersenneShiftsChallenge.lean) · [Proofs](MersenneShifts/) · [Metadata](formalization.yaml)

At each exponent we can skip the term, use the ordinary reciprocal $1/(2^n-1)$, or change the shift in the denominator. The **19 unconditional Lean statements** cover all parts of Theorems 1 and 2, Propositions 3 and 12, Corollary 13, Lemmas 4–6 and the accompanying consequences. The question of whether any infinite ordinary subseries is rational remains open.

For shifts 1 and 4, doubling works for every positive target at most the ordinary tail after 3, and also for $1/2$. Even allowing $2a-1$ after a change at $a$, for every starting exponent $s$ at least 5 there is a target with a unique expansion whose changes occur precisely at $s,2s,4s,\ldots$.

With arbitrary real shifts up to $B$, the sharp bound under doubling is $11/3$. Without a spacing restriction, $B=3$ permits coverage but forces a positive proportion of changes for some targets. A uniform sublinear bound exists exactly when $B>3$.

| Lean declaration | Source and scope |
| --- | --- |
| [`doubling`](MersenneShifts/Doubling.lean#L11) | Theorem 1(i) and the construction in Section 3 for 11/3 ≤ b ≤ 4 |
| [`unique_doubling`](MersenneShifts/Unique.lean#L74) | Theorem 1(ii), including uniqueness under the relaxed spacing rule |
| [`sparse_changes`](MersenneShifts/Sparse.lean) | Theorem 1(iii), uniform $O(\log X / \log\log X)$ with spacing $2a-2$ |
| [`doubling_count`](MersenneShifts/Consequences.lean) | The bound $1+\lfloor\log_2 X\rfloor$ under doubling |
| [`below_log`](MersenneShifts/Consequences.lean) | The sublogarithmic consequence of Theorem 1(iii) |
| [`endpoint`](MersenneShifts/Counts.lean#L65) | Section 4, coverage at B = 3 without a bound on the number of changes |
| [`force_block`](MersenneShifts/Obstruction.lean#L140) | Section 4, a forced positive proportion for n = 3k and X = 4k |
| [`logarithmic`](MersenneShifts/Counts.lean#L74) | Theorem 2(i), explicit uniform count for the shifts 1 and min(B,4) |
| [`sparse_threshold`](MersenneShifts/Counts.lean#L98) | Theorem 2(i), necessary and sufficient condition for a uniform sublinear count |
| [`forbidden`](MersenneShifts/Obstruction.lean#L126) | Proposition 3, excluded rational targets below the doubling threshold |
| [`doubling_threshold`](MersenneShifts/Doubling.lean#L31) | Theorem 2(ii), least bound on the allowed shifts under doubling |
| [`forced_interval`](MersenneShifts/FullBlock.lean) | Section 4, all shifts exceed two from $n+1$ through $\lfloor 3n/2\rfloor-1$ |
| [`spaced_correction`](MersenneShifts/Spacing.lean) | Proposition 12, irrationality of the total correction |
| [`restore_spaced`](MersenneShifts/Restore.lean) | Section 12, irrationality of the restored sum under spacing |
| [`restore_sparse`](MersenneShifts/Restore.lean) | Corollary 13, the rational and Liouville cases without spacing |
| [`rational_subseries_iff`](MersenneShifts/RationalTail.lean) | Section 12, equivalence with the existence of a rational ordinary subseries |
| [`restore_half`](MersenneShifts/Consequences.lean) | Section 12, the restored sum for $1/2$ is rational exactly when changes stop |
| [`comparison_table`](MersenneShifts/Table.lean) | Lemmas 4 and 5, residual bounds and the run of ordinary terms for both comparison tables |
| [`forced_prefix`](MersenneShifts/Interval.lean) | Lemma 6, the forced prefix for every continuation in the interval |

## Why one more position matters

When a change at $a$ permits another at $2a-2$, [Theorem 1(iii)](MersenneShifts/Sparse.lean) gives a single expansion per target and a single constant and cutoff valid for all targets. The [stage argument](MersenneShifts/StageCount.lean) counts the cost of advancing by a factor proportional to $\sqrt{\log m}$ from exponent $m$.

The [second continuation](MersenneShifts/Backup.lean) of Lemma 7 changes one ordinary digit to four. The [comparison of continuations](MersenneShifts/Horizon.lean) and the [reduction to separation](MersenneShifts/Reduction.lean) implement the advance in Lemma 8. If every affordable switch fails, [short binary records](MersenneShifts/Choices.lean) bound the number of eligible positions as in Lemma 9.

The paper uses factorial alignment and clusters in Lemmas 10 and 11. Lean takes a different route to the same conclusion of Theorem 1(iii). It [traces a difference back to a change](MersenneShifts/Trace.lean) by induction. A long run of discrepancies would force an impossible [two-step recurrence](MersenneShifts/Persistence.lean) for the integer carry.

For the final comparison, [a central binomial estimate](MersenneShifts/ManyPrimes.lean) gives more than 600 primes in $(n,2n]$ for $n\ge 2^{256}$. [One prime avoids interference](MersenneShifts/Avoid.lean), so the [first change is detectable](MersenneShifts/Endgame.lean). This rules out simultaneous failure of the two continuations. The [assembly argument](MersenneShifts/Assembly.lean) passes from finite prefixes to an infinite expansion.

## Restoring the denominators

Replacing each shift of four by one subtracts a positive correction. The [common denominator](MersenneShifts/Denominators.lean) combines the first corrections using a least common multiple. Even if the changes eventually follow $s'=2s-1$, a Mersenne factor recurs and forces this denominator to shrink relative to the inverse error. This rules out a rational total correction. With a sublogarithmic count, [large jumps](MersenneShifts/LargeJumps.lean) instead give rational approximations of arbitrarily high order.

## How the proof counts changes

For $b=\min(B,4)>3$, the [residual rule](MersenneShifts/Rule.lean) uses shift $b$ whenever the remainder exceeds the full ordinary tail. The [run bound](MersenneShifts/Slack.lean) measures the distance from the remainder to the ordinary term in units of $4^{-n}$. Each change increases this normalized distance by at least $b-3$. At a change the distance is less than 2, and once a run stops there can be no further change in the same dyadic interval.

Consequently, any positive integer $K$ with $K(b-3)\ge 2$ works for every $0<x\le 1/8$. The count through any integer $X\ge 1$ is at most $K(1+\lfloor\log_2 X\rfloor)$. The same expansion works for all cutoffs. For instance, at $B=7/2$ one can take $K=4$. This direct argument gives an explicit version of the bound in Section 4.

## Reproduce the verification

With Lean and Mathlib pinned to 4.36.0, run these commands from this directory.

```sh
lake exe cache get
lake --wfail build MersenneShiftsSolution
lake build MersenneShiftsChallenge
sh compare.sh
```

[Comparator](comparator.json) compares the [Solution](MersenneShiftsSolution.lean) with an independent statement file. Only the Challenge has statement placeholders. The Solution uses only `propext`, `Classical.choice` and `Quot.sound`. The [script](compare.sh) requires LeanExport and Lake Comparator. To repeat the independent checks, configure con-ron and nanoda as external kernels and pass the configuration to the script with `--config`.
