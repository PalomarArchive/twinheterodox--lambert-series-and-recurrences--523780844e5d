# Higher weighted Lucas sums and even q-beta values

[Hexagon 2611.00942v1](https://hexagonmath.org/2611.00942v1) · [Paper](../../output/pdf/higher-weight-lucas-sums.pdf) · [Statements](HigherLucasChallenge.lean) · [Proof library](HigherLucas/) · [Metadata](formalization.yaml)

For every positive integer $a$, set $B_j(a)=\sum_{n\ge1} n^{2j-1}/L_{2an}$. Lean proves that for some $2\le j\le10$ the three numbers $1,B_1(a),B_j(a)$ are linearly independent over the rationals. The span of all these weighted sums has infinite dimension.

The same proof works at every integral trace $b+b^{-1}=t$ with $b>1$. Here $q=1/b$ and $A=2m+1$. The rational rank through weight 20 is at least three. The lower limit of the rank divided by $\sqrt A$ is at least $\pi/\sqrt{\pi^2+24}$.

## What Lean proves

| Source | Declarations | Scope |
| --- | --- | --- |
| Section 1 | [converges, as_q_beta](HigherLucas/Convergence.lean), [trace_root, recurrence_eq](HigherLucas/Applications.lean) | Absolute convergence, the even q-beta series, the smaller root for $t\ge3$ and the trace recurrence. |
| Lemmas 3 and 4 | [inversion](HigherLucas/Inversion.lean), [center](HigherLucas/Center.lean) | The algebraic implications for a combined residue presentation and simultaneous polynomial clearing at two embeddings. The direct construction below supplies its own descent. |
| Sections 2–4 | [small_forms](HigherLucas/Applications.lean), [nesterenko](HigherLucas/Rank.lean) | Integer forms for every $1\le r\le m$ and the quadratic-rate criterion with a constant coordinate. |
| Section 4 and Theorem 2 | [rank_bound, rank_three](HigherLucas/Bounds.lean), [triple](HigherLucas/Triple.lean) | The manuscript's full rank inequality, its specialization at $A=21$ and an independent triple. The first pair uses the proved [weight-two exclusion](../../lean/WeightedLucas/Theorem.lean). |
| Theorem 2 | [asymptotic, infinite](HigherLucas/Main.lean) | Eventual lower bounds for every smaller constant, along all odd weights, and infinite rational dimension. |
| Theorem 1 | [stride_converges](HigherLucas/Applications.lean), [stride_value, lucas](HigherLucas/Main.lean) | Absolute convergence, the identification at even powers of the golden ratio and both conclusions for every positive stride. |

## How the proof obtains the rank bound

The proof uses a different family of rational functions from the one in the paper. For $k\ge2$ put $N=2kr$ and $d=kA-N-1$. Evaluate the following function at $T=b^{-2j}$ with alternating signs, starting at $j=1$.

$$
R(T)=\frac{T^d(1-T^2)\prod_{i=1}^N(1-b^{2i}T)(1-b^{-2i}T)}
{\prod_{i=1}^k ((1-b^{2i-1}T)(1-b^{1-2i}T))^A}.
$$

1. [Partial fractions](HigherLucas/Resolve.lean) and [inversion](HigherLucas/Symmetry.lean) pair the poles. Summing the [shifted kernels](HigherLucas/Correction.lean) gives a [linear form](HigherLucas/Combination.lean) in 1 and the first $m$ even q-beta values.
2. Write $D_i=b^i-b^{-i}$. The clearing multiplier is
   $(2m)!D_1^{k+1}(\prod_{i=1}^{2k}D_i\prod_{i=k+1}^{2k}D_i)^A$.
   [Gaussian products](HigherLucas/Gaussian.lean) and [local coefficient clearing](HigherLucas/EntryClear.lean) control the two embeddings. [Descent](HigherLucas/Descent.lean) gives [ordinary integer coefficients](HigherLucas/Vector.lean).
3. The first $N$ samples vanish. [Tail domination](HigherLucas/Dominance.lean) prevents cancellation at the next one. On the scale $4k^2\log b$, the logarithm of the absolute form tends to $-r(A-2r)+7A/8$. The logarithm of the largest absolute coefficient has upper limit at most $r^2+5A/8$. See the [two-sided estimate](HigherLucas/DecayBound.lean) and the [coefficient bound](HigherLucas/VectorBound.lean).
4. [Comparison](HigherLucas/Compare.lean) recovers the paper's rank inequality whenever its right side exceeds two. Independence of the first pair covers the other cases. [Optimization](HigherLucas/Scale.lean) gives the stated asymptotic constant.

The construction proves the conclusions without assuming the original cyclotomic degree and residue estimates. Those particular intermediate calculations in the paper are outside this proof.

## Reproduction

Clone the full repository so Lake can find [WeightedLucas](../../lean/) and its [algebraic-base dependency](../../../algebraic-base-lambert-values/lean/). Run these commands from this directory with Lean 4.36.0.

```sh
lake exe cache get
lake build HigherLucasSolution
sh compare.sh
```

[Comparator](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`. Only the separate statement file contains proof placeholders. The [solution](HigherLucasSolution.lean) imports the proofs independently.

The simultaneous approximation, coordinate and error arguments adapt the Apache-2.0 [even beta independence project](https://github.com/twinheterodox/dirichlet-series/tree/baff58e0d2a8b2afff6901cf280bb9865feb407b/even-beta-independence/lean). The weight-two library and its dependencies retain their upstream notices.
