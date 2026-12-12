# Higher weighted Lucas sums and even q-beta values

[Hexagon 2611.00942v1](https://hexagonmath.org/2611.00942v1) · [Manuscript](../../paper/higher-weight-lucas-sums.tex) · [Statements](HigherLucasChallenge.lean) · [Metadata](formalization.yaml)

The main applications are **conditional**. The input is a family of real linear forms satisfying explicit identities and bounds. Lean proves how these data yield ordinary integer forms and how the forms force independent Lucas sums.

## Scope of the ten targets

| Source | Lean declarations | What is checked |
| --- | --- | --- |
| Section 4 | [nesterenko](HigherLucas/Rank.lean) | A quadratic-rate independence criterion for a real vector containing 1. The argument uses simultaneous approximation, fixed rational coordinates and a first crossing. |
| Lemma 3 | [inversion](HigherLucas/Inversion.lean) | Odd-index reflection of a combined residue sum, including the exchanged tails of the constant term. |
| Lemma 4 | [center](HigherLucas/Center.lean) | A reciprocal multiplier and simultaneous clearing at two embeddings give an integer at an integral trace. [Trace](HigherLucas/Trace.lean) writes both evaluations with the same two integer coordinates. |
| Sections 2 to 4 | [forms_of_inputs, rank_bound, rank_three](HigherLucas/Bounds.lean) | Assembly of the integer forms, the rank inequality and its specialization at $A=21$, $r=3$. |
| Theorem 2 | [triple](HigherLucas/Triple.lean) | Some higher weight through twenty is independent of 1 and the weight-two value. This uses the [weight-two exclusion](../../lean/WeightedLucas/Theorem.lean). |
| Theorems 1 and 2 | [asymptotic, infinite, lucas](HigherLucas/Main.lean) | The lower limit $\pi/\sqrt{\pi^2+24}$, infinite dimension and the Lucas specialization for every positive stride. [Scale](HigherLucas/Scale.lean) handles the integer part in the optimizing choice of $r$. |

## Hypotheses

[Values](HigherLucas/Values.lean) sets $b=1/q$, $A=2m+1$ and $n=2k+1$. Index zero is the constant 1. The other coordinates are real series expressed with the denominator $b^i+b^{-i}$. The proof uses total sums and does not establish convergence of the higher-weight series.

For each error tolerance, `Inputs` requires data at every sufficiently large $k$. These include the residue presentations at both embeddings, a reciprocal identity for the product, simultaneous clearing by integer polynomials, and exponential estimates for the centered multiplier including $q^e$, the coefficients and the value of the form. The estimates use the $k^2$ scale. The construction of the Jouhet–Mosaki forms, the cyclotomic identities and the analytic estimates remain external. The finite conclusion uses one pair of parameters. `Family` supplies the inputs for all $1\le r\le m$.

## Reproduction

Clone the full repository so Lake can find [WeightedLucas](../../lean/) and its [algebraic-base dependency](../../../algebraic-base-lambert-values/lean/). Run these commands from this directory with Lean 4.36.0.

```sh
lake exe cache get
lake build HigherLucasSolution
sh compare.sh
```

[Comparator](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`. Only the separate statement file contains proof placeholders. The [solution](HigherLucasSolution.lean) imports the proofs independently.

The simultaneous approximation, coordinate and error arguments adapt the Apache-2.0 [even beta independence project](https://github.com/twinheterodox/dirichlet-series/tree/baff58e0d2a8b2afff6901cf280bb9865feb407b/even-beta-independence/lean). The weight-two library and its dependencies retain their upstream notices.
