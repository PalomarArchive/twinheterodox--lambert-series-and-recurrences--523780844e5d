# A signed sum of reciprocal Fibonacci squares

[Paper](../output/pdf/signed-fibonacci-squares.pdf) · [Hexagon 2612.00644v1](https://hexagonmath.org/2612.00644v1) · [Statements](SignedSquaresChallenge.lean) · [Solution](SignedSquaresSolution.lean) · [Source record](formalization.yaml)

The reciprocal squares of the even Fibonacci numbers, taken with the repeating weights $+1,-1,0$, have a sum outside $\mathbb Q(\sqrt5)$.

$$
\sum_{k\ge 0}\left(\frac{1}{F_{6k+2}^2}-\frac{1}{F_{6k+4}^2}\right)
=1-\frac{1}{9}+\frac{1}{441}-\frac{1}{3025}+\cdots
$$

## The nine checked statements

| Paper | Lean declarations | Conclusion |
| --- | --- | --- |
| Theorem 1 | [`fibonacci` and `irrational`](SignedSquares/Fibonacci.lean) | The displayed sum is outside the quadratic field and is irrational. |
| Section 1 | [`paired` and `signed`](SignedSquares/Lambert.lean) | The paired series and the series with the character modulo three both converge to $\xi(b)$ for every real $b>1$. |
| Theorem 1 | [`fib_identity`](SignedSquares/Fibonacci.lean) | The sum equals $5\xi(\varphi^4)$ for the golden ratio $\varphi$. |
| Theorem 2 | [`exclusion`](SignedSquares/Theorem.lean) | If $b>1$ is a real algebraic integer with all other conjugates in the closed unit disk, then $\xi(b)$ lies outside $\mathbb Q(b)$. |
| Corollary 3 | [`trace_identity` and `traces`](SignedSquares/Traces.lean) | For every integer trace $T\ge3$, the recurrence yields the stated Lambert identity and exclusion from $\mathbb Q(\sqrt{T^2-4})$. |
| Corollary 3 | [`strides`](SignedSquares/Fibonacci.lean) | The exclusion from $\mathbb Q(\sqrt5)$ holds for every positive stride through the even Fibonacci indices. |

Here $\xi(b)=\sum_{m\ge1}m/(b^m+1+b^{-m})$. The two series indexed by the character include a zero term at index zero. The Fibonacci numbers are Mathlib's `Nat.fib`. The integer recurrence starts at $0,1$ and uses $U_{n+2}=T U_{n+1}-U_n$.

## Proof

1. [Specialization](SignedSquares/Specialize.lean) and [integrality](SignedSquares/Integral.lean) produce polynomials over the integers that work at every complex base of modulus greater than one. The proof uses [Krisman's determinant](QChi3/Denom/Generic.lean) with $\lfloor 7K/8\rfloor$ poles.
2. A [monic basis](SignedSquares/Basis.lean) uses double roots at nodes with index prime to three. The [decay](SignedSquares/Decay.lean) and [denominator bound](SignedSquares/Cost.lean) give a positive cubic saving of $147/128+1/4-138/100=59/3200$.
3. A [singular determinant](SignedSquares/Singular.lean) gives zeros at the pole positions and vanishing moments at infinity. [Interpolation](SignedSquares/Chain.lean) combines both conditions to relate consecutive singular sizes. The [moment argument](SignedSquares/Moments.lean) then forces [nonvanishing at arbitrarily large sizes](SignedSquares/Nonvanishing.lean).
4. The [disk bound](SignedSquares/Disk.lean) controls the remaining embeddings, including those on the unit circle. Together with the [norm argument](SignedSquares/Theorem.lean), this proves field exclusion.

The sharper numerical saving, the alternative quadratic proof in Section 5 and the [finite checks](../checks/) are outside the nine targets.

## Verification

Keep the [algebraic-base](../../algebraic-base-lambert-values/lean/README.md) and [weighted Lucas](../../weighted-even-lucas-reciprocals/lean/README.md) packages in the same checkout. Use Lean 4.36.0 with the committed Lake manifest. From this directory run

```sh
lake exe cache get
lake build SignedSquares SignedSquaresSolution
sh compare.sh
```

The last command requires LeanExport and Comparator. Only the independent Challenge contains proof placeholders. The [configuration](comparator.json) permits propositional extensionality, classical choice and quotient soundness.

The [source credits](NOTICE) describe the adaptation of [QChi3](https://github.com/telaviv/q-chi3-irrationality/tree/e271c569cd13b782e4955c153922501b30950bec). See the [original notices](UPSTREAM-NOTICE), [upstream credits](NOTICE_UPLIFT.md) and [license](LICENSE).
