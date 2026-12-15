# Coprime Fibonacci and Lucas sums from periodic coefficients

[Hexagon 2612.01343v1](https://hexagonmath.org/2612.01343v1) · [Paper](../output/pdf/coprime-fibonacci-lucas.pdf) · [Statements](CoprimeSumsChallenge.lean) · [Proofs](CoprimeSums.lean) · [Metadata](formalization.yaml)

Lean derives the weighted criterion and joint independence over the quadratic field from the period-four case of Theorem 3. It also verifies recovery from triangular divisor records.

## Scope

The input periodicInput includes convergence and the finite-support criterion on the odd indices at the golden ratio. The sampling, growth and counting estimates establishing Theorem 3 and the construction of the divisor records remain outside the proof.

| Lean theorem | Part of the paper checked |
| --- | --- |
| [`lucas_formula`](CoprimeSums.lean#L45) | Section 2, Lucas recurrence and closed formula |
| [`binet`](CoprimeSums.lean#L54) | Section 2, period-four expansion at odd indices |
| [`even_exception`](CoprimeSums.lean#L72) | Section 2, at most one even index |
| [`weighted_criterion`](CoprimeSums.lean#L80) | Theorem 2 from the period-four input |
| [`independence`](CoprimeSums.lean#L140) | Theorem 1 from the period-four input |
| [`recover`](CoprimeSums.lean#L165) | Section 3, uniqueness from divisor rows with nonzero diagonal |
| [`record_bound`](CoprimeSums.lean#L194) | Sections 3 and 4, cardinality comparison from separating counts and records |

## Reproduce the checks

From this directory, with Lean and Mathlib pinned to 4.36.0, run

```sh
lake exe cache get
lake --wfail build CoprimeSumsSolution
lake build CoprimeSumsChallenge
sh compare.sh
```

The [Solution](CoprimeSumsSolution.lean) imports the proofs. The independent Challenge contains statement placeholders so Comparator can check the [target list](comparator.json) against a separate specification. The proof module contains no placeholders. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [comparison script](compare.sh) needs `leanexport` and the Lake Comparator command. It forwards extra options to Comparator. For independent replay, specify a local configuration with con-ron and nanoda alongside the Lean kernel.
