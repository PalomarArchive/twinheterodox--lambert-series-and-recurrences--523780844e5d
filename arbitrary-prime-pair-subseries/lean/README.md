# Every infinite selection of prime pairs gives an irrational Lambert sum

[Hexagon 2612.01288v1](https://hexagonmath.org/2612.01288v1) · [Paper](../output/pdf/arbitrary-prime-pair-subseries.pdf) · [Statements](PrimePairsChallenge.lean) · [Proofs](PrimePairs.lean)

For any integer base $b \ge 2$, choose infinitely many unordered pairs of distinct primes. Lean proves that the sum of $1/(b^{pq}-1)$ over the chosen pairs is irrational. There is no restriction on the number of partners of a prime.

| Result | Theorem in `PrimePairs` | Proof |
| --- | --- | --- |
| Theorem 1 for a set of exponents | `irrational` | [Split according to convergence of the reciprocal sum](PrimePairs/Infinite.lean) |
| Unique representative of a product | `product_injective` | [Use primality and the ordering $p < q$](PrimePairs/Pairs.lean) |
| Theorem 1 for a set of pairs | `pairIrrational` | [Reindex the series by the product map](PrimePairs/Pairs.lean) |
| Base-two consequence | `baseTwo` | [Specialize the exponent statement](PrimePairs/Pairs.lean) |

## How the proof works

[Expansion](PrimePairs/Expansion.lean) uses the sparse Lambert criterion if the reciprocal sum converges. In the other case, [Shells](PrimePairs/Shells.lean) finds arbitrarily large scales with enough selected pairs. The rest of the argument assumes rationality and clears one common denominator.

1. [Deletion](PrimePairs/Deletion.lean) splits the divisibility count using two coprime composite divisors. An exponent meeting both divisors has used up its two distinct prime factors.
2. [Construction](PrimePairs/Construction.lean) and [Budget](PrimePairs/Budget.lean) build two arrays of shifts. Keeping the early divisor counts modulo a power of the base requires fewer records than there are assignments of one bit to each row.
3. [Center](PrimePairs/Center.lean), [Retest](PrimePairs/Retest.lean) and [Marks](PrimePairs/Marks.lean) select disjoint sets of primes, with at most one shared center. They bound the contribution of additional prime factors.
4. [Sample](PrimePairs/Sample.lean) combines simultaneous congruences with a divisor average from the [prime-class project](../../prime-products-by-class/lean/README.md). [Count](PrimePairs/Count.lean) and [Readback](PrimePairs/Readback.lean) put each scaled tail within a quarter of zero or one half, according to its bit.
5. [Collision](PrimePairs/Collision.lean) shows that two different bit assignments with the same record contradict integrality. [Dense](PrimePairs/Dense.lean) and [Infinite](PrimePairs/Infinite.lean) verify all the parameter bounds.

This is an alternate proof of the paper’s assertion. It uses composite denominators and a divisor average in place of the manuscript’s use of Green–Tao and a sieve. The examples and the [compression](../checks/check_compression.py) and [audit](../checks/verify_audit.py) programs are separate from the proof.

## Reproduction

Use a checkout of the complete repository so the four relative Lake dependencies are available. Run these commands here with Lean and Mathlib 4.36.0.

```sh
lake exe cache get
lake --wfail build PrimePairs PrimePairsSolution
./compare.sh
```

The last command requires LeanExport and Comparator. It builds and exports the independent Challenge and Solution, then compares [four targets](comparator.json). The Challenge alone contains placeholders. All four proofs use only propositional extensionality, classical choice and quotient soundness.
