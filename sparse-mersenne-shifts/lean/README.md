# When must the denominators change?

[Paper on Hexagon](https://hexagonmath.org/2612.02147v1) · [Manuscript](../paper/sparse-mersenne-shifts.tex) · [Statements](MersenneShiftsChallenge.lean) · [Proofs](MersenneShifts/) · [Metadata](formalization.yaml)

At each exponent we can skip the term, use the ordinary reciprocal $1/(2^n-1)$, or change the shift in the denominator. The eight Lean targets cover **Theorem 1(i–ii), Theorem 2, Proposition 3 and selected results of Section 4**. Each proof is unconditional. The sharper count in Theorem 1(iii) and the restoration results in Proposition 12 and Corollary 13 remain outside this project.

## What the statements mean

In [the definitions](MersenneShifts/Basic.lean), a zero digit means omission. Every other digit is the shift, so the denominator is strictly positive. An expansion has infinitely many selected exponents and its series has the specified sum. The doubling rule requires each changed exponent to be at least twice the preceding one.

For shifts 1 and 4, doubling works for every positive target at most the ordinary tail after 3, and also for $1/2$. Even allowing $2a-1$ after a change at $a$, for every starting exponent $s$ at least 5 there is a target with a unique expansion whose changes occur precisely at $s,2s,4s,\ldots$.

With arbitrary real shifts up to $B$, the sharp bound under doubling is $11/3$. Without a spacing restriction, $B=3$ permits coverage but forces a positive proportion of changes for some targets. A uniform sublinear bound exists exactly when $B>3$.

| Lean declaration | Source and scope |
| --- | --- |
| [`doubling`](MersenneShifts/Doubling.lean#L11) | Theorem 1(i) and the construction in Section 3 for 11/3 ≤ b ≤ 4 |
| [`unique_doubling`](MersenneShifts/Unique.lean#L70) | Theorem 1(ii), including uniqueness under the relaxed spacing rule |
| [`endpoint`](MersenneShifts/Counts.lean#L65) | Section 4, coverage at B = 3 without a bound on the number of changes |
| [`force_block`](MersenneShifts/Obstruction.lean#L140) | Section 4, a forced positive proportion for n = 3k and X = 4k |
| [`logarithmic`](MersenneShifts/Counts.lean#L74) | Theorem 2(i), explicit uniform count for the shifts 1 and min(B,4) |
| [`sparse_threshold`](MersenneShifts/Counts.lean#L98) | Theorem 2(i), necessary and sufficient condition for a uniform sublinear count |
| [`forbidden`](MersenneShifts/Obstruction.lean#L126) | Proposition 3, excluded rational targets below the doubling threshold |
| [`doubling_threshold`](MersenneShifts/Doubling.lean#L31) | Theorem 2(ii), least bound on the allowed shifts under doubling |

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
