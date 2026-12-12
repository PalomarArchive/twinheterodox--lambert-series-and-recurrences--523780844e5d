# Prime Lambert sums at powers of one base

[Hexagon 2611.01468v1](https://hexagonmath.org/2611.01468v1) · [Paper](../output/pdf/prime-lambert-sums-at-powers.pdf) · [Statements](PrimePowersLambertChallenge.lean) · [Proofs](PrimePowersLambert/) · [Provenance](formalization.yaml)

Fix an integer base $b\ge 2$. A finite sum of prime Lambert series at powers of $b$ with uniformly bounded integer weights is rational exactly when only finitely many weights are nonzero. Each power can use its own set of primes. No density or reciprocal summability hypothesis is required.

## Results

| Paper | Lean proof | Conclusion |
| --- | --- | --- |
| Theorem 1 | [rational_powers](PrimePowersLambert/Powers.lean) | The finite-support criterion for the denominators $b^{jp}-1$. |
| Corollary 2 | [independent_powers](PrimePowersLambert/Independence.lean) | The constant 1 and the sums over infinite prime sets at distinct powers are linearly independent over the rationals. |
| Theorem 3 | [periodic_criterion](PrimePowersLambert/Criterion.lean) | For uniformly bounded periodic contributions to a sum over prime divisors, rationality is equivalent to finiteness of the active prime set. |
| Lemma 4 | [configuration](PrimePowersLambert/Configuration.lean) | The $12^g$ signed pairs cancel every early projection and have distinct projections up to any chosen later depth, with an explicit radix bound. |
| Section 6 | [rational_numerators](PrimePowersLambert/Rotation.lean) | A numerator polynomial of degree below $d$ can vary with the prime. Its bounded integer coefficients must vanish eventually for rationality. |
| Corollary 5 and its extension | [independent_cyclotomic and rational_cyclotomic](PrimePowersLambert/Cyclotomic.lean) | Independence holds for distinct cyclotomic denominators. The formalization also proves the bounded integer weight criterion. |

Both independence statements quantify over every finite set of positive indices, with a rational coefficient at each index and a separate rational constant. The [definitions](PrimePowersLambert/Definitions.lean) assign zero to nonprime terms of the Lambert series. The periodic criterion represents residue functions by periodic sequences on natural numbers. One may extend the family by zero at nonprimes.

## Proof of the periodic criterion

Clearing denominators makes every translated tail an integer. A prime is active if its periodic function is nonzero somewhere.

1. If the active primes have divergent reciprocal sum, the [signed arrays](PrimePowersLambert/Blocks.lean) cancel the first $4g$ depths. A [finite prime interval](PrimePowersLambert/Window.lean) gives a lower bound on the distance from integers by comparing second and fourth moments. The [bounds for the omitted terms](PrimePowersLambert/Contradiction.lean) contradict it. Lean uses depth $16g$ for truncation and proves the required [parameter choice](PrimePowersLambert/Divergent.lean).
2. For convergent reciprocal sum, [two finite samples](PrimePowersLambert/Selection.lean) approximate the effect of changing just one large prime residue. The [isolated contribution](PrimePowersLambert/Isolation.lean) is too small to be a nonzero integer and too large to be zero. This step uses the [sparse Lambert project](../../sparse-lambert-sums/lean/README.md) in this repository.
3. If only finitely many primes are active, a common period repeats the tail. The [translation identity](PrimePowersLambert/Tails.lean) then gives a rational value.

The [divisibility masks](PrimePowersLambert/Masks.lean) include primes dividing the common period by using its square. The [cyclotomic argument](PrimePowersLambert/Cofactors.lean) evaluates cofactors at primitive roots of unity. The explicit radix bound in the configuration theorem supplies the size estimate used in the proof. The logarithmic restatement, numerical experiments and worked examples are outside the target list.

## Verification

Check out the repository with both this project and its sibling sparse Lambert project. Run these commands from this directory with Lean 4.36.0.

```sh
lake exe cache get
lake build PrimePowersLambertSolution
sh compare.sh
```

The [Comparator configuration](comparator.json) names 17 targets. Only the [Challenge](PrimePowersLambertChallenge.lean) has proof placeholders. The [Solution](PrimePowersLambertSolution.lean) uses the standard axioms of propositional extensionality, classical choice and quotient soundness.
