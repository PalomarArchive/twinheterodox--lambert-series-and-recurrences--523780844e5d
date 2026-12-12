# Lambert sums over products of distinct primes

[twinheterodox · Hexagon 2612.00132v1](https://hexagonmath.org/2612.00132v1) · [Paper](../output/pdf/prime-product-lambert-sums.pdf) · [Statements](PrimeProductsChallenge.lean) · [Proofs](PrimeProducts/)

Fix an integer base $b\ge 2$. For each $j\ge 1$, let $S_j(b)$ be the sum of $1/(b^m-1)$ over squarefree $m$ with exactly $j$ prime factors. Lean proves that $1,S_1(b),S_2(b),\ldots$ are linearly independent over the rationals. In particular, the sum over all prime pairs $p<q$ at base two is irrational.

## What Lean checks

The [seven targets](comparator.json) are in the namespace `PrimeProducts`. All are unconditional.

| Reference | Declaration | Statement |
| --- | --- | --- |
| Section 1 | [coefficient](PrimeProducts/Counting.lean) | The number of layer-$j$ divisors of $n>0$ is $\binom{\omega(n)}{j}$. |
| Section 1 | [convergence](PrimeProducts/Expansion.lean) | The Lambert sum and its coefficient expansion converge. |
| Section 1 | [expansion](PrimeProducts/Expansion.lean) | The two sums agree. |
| Theorem 1 | [independent](PrimeProducts/Obstruction.lean) | In every finite rational relation, the constant and all coefficients vanish. |
| Section 4 | [pairs_sub_prime](PrimeProducts/Pairs.lean) | $S_2(b)-cS_1(b)$ is irrational for every rational $c$. |
| Section 1 | [pairs](PrimeProducts/Pairs.lean) | $S_2(b)$ is irrational. Each unordered pair contributes once by unique factorization. |
| Polynomial formulation | [polynomial_irrational](PrimeProducts/Polynomial.lean) | For every nonconstant rational polynomial $P$, the sum of $P(\omega(n))b^{-n}$ over positive $n$ is irrational. |

## How the proof works

The [expansion](PrimeProducts/Expansion.lean) counts squarefree divisors. [Forward differences](PrimeProducts/Polynomial.lean) express any polynomial in the binomial basis. The [linear case](PrimeProducts/Linear.lean) uses the prime theorem from the [prime powers project](../../prime-lambert-sums-at-powers/lean/). Clearing denominators in a putative relation makes every [shifted tail](PrimeProducts/Tails.lean) an integer.

For degree $d\ge2$, the proof keeps the paper's signed cancellation construction. It uses [the same array of $12^g$ shifts](../../prime-lambert-sums-at-powers/lean/PrimePowersLambert/Configuration.lean) and [simultaneous congruences](PrimeProducts/Congruences.lean) to cancel the first $4g$ positions. The [prime allocation](PrimeProducts/Loss.lean) equalizes the number of distinct prime factors lost in dividing each common numerator.

### A deterministic alternative to the moment argument

The formalization selects the marked term by size. This avoids the paper's comparison of the second and fourth moments. Three estimates make the choice possible.

1. **Count small divisors.** For $0<n\le N^2$, let $u$ count prime divisors of $n$ outside the primes dividing the progression step $W$. Pair each subset of those primes with its complement. At least half of the $2^u$ subset products are at most $N$. Each such divisor $a$ is coprime to $W$, so divisibility along the progression selects at most $N/a+1$ of the first $N$ indices. The [mean bound](PrimeProducts/DivisorMean.lean) and [selection lemma](PrimeProducts/Select.lean) control many prime counts at once.
2. **Isolate a term.** Set $g=dr+C$ and prescribe $T=b^{4r}$ distinct primes at one position of depth $4g+1$. The [window construction](PrimeProducts/Window.lean) gives a prime count between $T$ and $T+g^4$ there, and at most $g^4$ everywhere else through depth $g^4$ after cancellation.
3. **Separate consecutive multiples.** Scale by $b^{4g+1}=b^{4C+1}T^d$. The [leading term estimate](PrimeProducts/Leading.lean) bounds the magnitude of the marked contribution above and below by positive constants times $T^d$. Choose $C$ large enough that the upper bound lies strictly below the next nonzero multiple of the scale. The [remaining terms](PrimeProducts/Isolation.lean) contribute at most a constant times $12^g g^{4d}$. This is $o(T^d)$ because $12<b^4$. For large $r$ the [scaled sum](PrimeProducts/Obstruction.lean) can equal neither zero nor any nonzero integer multiple of the scale.

The proof establishes the stated irrationality results. The intermediate moment formulas and finite numerical experiments in the paper are outside these targets.

## Reproduce the verification

Check out the whole repository so Lake can find the sibling [sparse Lambert](../../sparse-lambert-sums/lean/) and [prime powers](../../prime-lambert-sums-at-powers/lean/) projects. From this directory, use Lean 4.36.0 and the pinned Mathlib revision.

```sh
lake exe cache get
lake --wfail build PrimeProducts PrimeProductsSolution
sh compare.sh
```

The last command requires LeanExport and Comparator. It builds and exports the [Challenge](PrimeProductsChallenge.lean) and [Solution](PrimeProductsSolution.lean) separately. Only the Challenge contains statement placeholders. The seven proofs depend on propositional extensionality, classical choice and quotient soundness. The [metadata](formalization.yaml) records dependencies, attribution and proof scope.
