# Independent Lambert sums over prescribed prime classes

[twinheterodox · Hexagon 2612.01085v1](https://hexagonmath.org/2612.01085v1) · [Paper](../output/pdf/prime-products-by-class.pdf) · [Statements](PrimeClassesChallenge.lean) · [Proofs](PrimeClasses/)

Fix an integer base $b\ge 2$ and finitely many disjoint infinite sets of primes. A pattern specifies how many distinct primes to take from each set. For every nonzero pattern, sum $1/(b^m-1)$ over the squarefree products $m$ with exactly those counts and no other prime factors. Lean proves that all these sums and $1$ are linearly independent over the rationals.

The main result covers both hypotheses of Theorem 1, the finite reciprocal case in Section 2 and the stronger statement of [the later paper on arbitrary prime classes](https://hexagonmath.org/2612.01273v1). In particular, at base two, the sum over distinct prime pairs whose product is congruent to $3$ modulo $4$ is irrational.

## What Lean checks

The [nine targets](comparator.json) are in the namespace `PrimeClasses`. All have complete proofs.

| Reference | Declaration | Statement |
| --- | --- | --- |
| Section 2 | [coefficient](PrimeClasses/Counting.lean) | The divisor count is a product of binomial coefficients. |
| Section 2 | [convergence](PrimeClasses/Expansion.lean) | The original sum and the coefficient expansion converge. |
| Section 2 | [expansion](PrimeClasses/Expansion.lean) | The two sums agree. |
| Theorem 1 and Section 2 | [independent](PrimeClasses/Independence.lean) | Every finite rational relation is trivial for arbitrary disjoint infinite prime classes. |
| Theorem 1(ii) | [growing](PrimeClasses/Applications.lean) | The reciprocal lower bound at all sufficiently large integer arguments suffices. |
| Section 1 | [difference](PrimeClasses/Applications.lean) | Subtracting a rational multiple of a different pattern sum gives an irrational number. |
| Corollary 2 | [grouped](PrimeClasses/Grouping.lean) | Grouping patterns by total factor count and product residue gives the indicated subseries. |
| Corollary 2 | [residue_independent](PrimeClasses/Grouping.lean) | The sums for all positive counts and reduced residues are independent together with $1$. |
| Section 1 | [mixed](PrimeClasses/Grouping.lean) | The base-two sum over prime pairs with product congruent to $3$ modulo $4$ is irrational. |

## How the proof works

A rational relation would make the [shifted series](PrimeClasses/Tails.lean) integral after clearing denominators. The proof uses the signed array from [Prime Lambert sums at powers of one base](../../prime-lambert-sums-at-powers/lean/) and the divisor estimate from [Lambert sums over products of distinct primes](../../prime-product-lambert-sums/lean/).

1. [Retest the prime supply](PrimeClasses/Retest.lean) at progressively larger endpoints. Each class either supplies enough primes for every row or has few primes in the entire sampling interval.
2. [Separate the patterns](PrimeClasses/Weights.lean) by assigning positive integer weights to the classes with enough primes. At the selected position, prescribe a different power of a common parameter for each of those classes. Fix the remaining counts using a single squarefree integer. This gives a [dominant term](PrimeClasses/Dominant.lean) with a quantitative lower bound.
3. [Choose the denominators](PrimeClasses/Dilations.lean) and [sample a starting point](PrimeClasses/Sample.lean). The Chinese remainder theorem makes the early terms cancel in every class. A divisor estimate controls extra factors while excluding a finite set of primes. The [error bound](PrimeClasses/Isolation.lean) then contradicts integrality. This deterministic argument replaces the moment calculation in the paper.
4. Consequently, each class occurring in a nonzero coefficient would have [summable prime reciprocals](PrimeClasses/Sparse.lean). A [finite Euler product](PrimeClasses/Products.lean) transfers summability to squarefree products. The [sparse Lambert criterion](../../sparse-lambert-sums/lean/) forces finite support, whereas every selected pattern occurs arbitrarily far out.

The [residue argument](PrimeClasses/Residues.lean) uses Dirichlet's theorem from Mathlib. Unique factorization counts each product once. The numerical tests, the moment formulas and the density example are outside the targets.

## Reproduction

Use a checkout of the whole repository. The three sibling Lean projects are relative Lake dependencies. With Lean 4.36.0 and the pinned Mathlib revision, run these commands from this directory.

```sh
lake exe cache get
lake --wfail build PrimeClasses PrimeClassesSolution
sh compare.sh
```

The last command requires LeanExport and Comparator. It builds the independent Challenge and the Solution, exports both and compares the nine statements. Only the Challenge contains placeholders. The proofs use propositional extensionality, classical choice and quotient soundness. See the [formalization metadata](formalization.yaml) for the source links, attribution and proof scope.
