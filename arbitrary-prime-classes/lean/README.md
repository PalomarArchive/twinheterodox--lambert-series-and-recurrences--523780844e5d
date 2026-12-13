# Linear independence of Lambert sums for arbitrary disjoint sets of primes

[Paper on Hexagon](https://hexagonmath.org/2612.01273v1) · [Manuscript](../paper/arbitrary-prime-classes.tex) · [Statements](DisjointPrimesChallenge.lean) · [Provenance](formalization.yaml)

Choose pairwise disjoint infinite sets of primes. A pattern specifies how many distinct primes to take from each set. For each nonzero pattern $k$ of finite support, let $A_k$ be the set of resulting products. For every integer $b\ge 2$, the numbers

$$
1,\qquad L_k(b)=\sum_{m\in A_k}\frac{1}{b^m-1}
$$

are linearly independent over the rationals. The sets need not cover all primes. No lower bound on their density or reciprocal sums is needed.

## What Lean proves

| Result | Theorems in `DisjointPrimes` | Proof |
| --- | --- | --- |
| Theorem 1 | `finiteClasses` | [Apply finite-class independence](DisjointPrimes/Restrict.lean) |
| Corollary 2 | `pairIndex`, `pairSum` | [Identify pairs with their products and reindex the sums](DisjointPrimes/Pairs.lean) |
| Corollary 2 | `twoColors`, `mixedIrrational` | [Prove independence with 1 and irrationality of the mixed sum](DisjointPrimes/Corollary.lean) |
| Corollary 3 | `allClasses` | [Restrict to the union of the supports in a relation](DisjointPrimes/Restrict.lean) |

The [previous Lean project](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/a3980c54d90aa5ecbadd0b9b4ede93a7948caa50/prime-products-by-class/lean) already proves the full finite-class theorem as `PrimeClasses.independent`. Its formal proof uses the argument of this paper to remove the growth assumption of the earlier paper.

For Corollary 2, Lean sums over pairs of primes. A same-color pair has its smaller member first. A mixed pair has its red member first, regardless of size. Unique factorization makes the map to exponents bijective in each case.

For Corollary 3 the index set can be arbitrary. A rational relation involves finitely many patterns, each supported on finitely many classes. Lean proves that deleting the remaining classes preserves all sums in that relation.

## Reproduction

Use a checkout of the complete repository so the four relative Lake dependencies are available. Run these commands here with Lean and Mathlib 4.36.0.

```sh
lake exe cache get
lake --wfail build DisjointPrimes DisjointPrimesSolution
./compare.sh
```

The last command requires LeanExport and Comparator. It builds and exports the independent Challenge and Solution, then compares [six targets](comparator.json). The Challenge alone contains placeholders. All six proofs use only propositional extensionality, classical choice and quotient soundness. The [finite checks](../checks/verify.py) can be run separately.
