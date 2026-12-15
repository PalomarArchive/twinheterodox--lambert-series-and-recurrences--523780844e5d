# Signed rows and mark isolation for ordered prime colors

[Hexagon 2612.01396v1](https://hexagonmath.org/2612.01396v1) · [Paper](../output/pdf/ordered-prime-lambert-sums.pdf) · [Statements](PrimeWordsChallenge.lean) · [Proofs](PrimeWords.lean) · [Metadata](formalization.yaml)

Lean constructs twelve signed rows per four depths and proves cancellation and separation for any number of blocks. It isolates the top mark coefficient by inclusion and exclusion.

## Scope

The polynomial identity takes a finite monomial expansion in the binomial basis with bounded total degree. The conversion from words to that expansion, the prime sampling and tail estimates and the resulting independence theorems remain outside the proof.

| Lean theorem | Part of the paper checked |
| --- | --- |
| [`combine`](PrimeWords.lean#L45) | Section 4, combining signed configurations at separated scales |
| [`six`](PrimeWords.lean#L103) | Section 4, six-row pattern for three projections |
| [`twelve`](PrimeWords.lean#L132) | Section 4, twelve-row pattern for four consecutive projections |
| [`compressed`](PrimeWords.lean#L138) | Section 4, compressed construction with 12^g rows up to any depth cap |
| [`isolate`](PrimeWords.lean#L154) | Section 3, inclusion and exclusion for a binomial expansion |

## Reproduce the checks

From this directory, with Lean and Mathlib pinned to 4.36.0, run

```sh
lake exe cache get
lake --wfail build PrimeWordsSolution
lake build PrimeWordsChallenge
sh compare.sh
```

The [Solution](PrimeWordsSolution.lean) imports the proofs. The independent Challenge contains statement placeholders so Comparator can check the [target list](comparator.json) against a separate specification. The proof module contains no placeholders. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [comparison script](compare.sh) needs `leanexport` and the Lake Comparator command. It forwards extra options to Comparator. For independent replay, specify a local configuration with con-ron and nanoda alongside the Lean kernel.
