# Linear independence of two odd-index Lambert sums

**twinheterodox** · [Hexagon 2612.00222v1](https://hexagonmath.org/2612.00222v1) · [Paper](../output/pdf/odd-index-lambert-sums.pdf) · [Lean statements](OddLambertChallenge.lean)

For every integer $b\ge 2$, define

$$
A_b=\sum_{k\ge0}\frac{1}{b^{2k+1}-1},\qquad
B_b=\sum_{k\ge0}\frac{(2k+1)^2}{b^{2k+1}-1}.
$$

Theorem 1 says that $1,A_b,B_b$ are linearly independent over the rationals. In particular, the sum $1+9/7+25/31+\cdots$ is irrational.

## What Lean proves

The [definitions](OddLambert/Defs.lean) use the positive odd integers in increasing order. All six [targets](comparator.json) in the namespace OddLambert are proved in [Relations.lean](OddLambert/Relations.lean).

| Declaration | Statement |
| --- | --- |
| **has_linear** | For real $u,v$, the series with weight $u+vd^2$ converges to $uA_b+vB_b$. |
| **irrational_integer** | Every nonzero integer pair gives an irrational value. |
| **irrational_linear** | The same holds for rational pairs. |
| **independent** | A rational relation $r+uA_b+vB_b=0$ forces $r=u=v=0$. |
| **irrational_shift** | The series with weight $d^2-r$ is irrational for every rational $r$. |
| **square_two** | $B_2$ is irrational. |

## Proof

The identity $u+v(2k+1)^2=4v k(k+1)+(u+v)$ turns a putative relation into a pair of integer moments after denominators are cleared. [Expansion](OddLambert/Expansion.lean) evaluates their generating functions. [Double](OddLambert/Double.lean) justifies exchanging the two sums for signed coefficients by proving summability on the product.

[Determinant](OddLambert/Determinant.lean) combines nonvanishing and decay with [divisibility at primes dividing the base](LucasB/BAdic/Content.lean) and the denominator estimates for [even](LucasB/Even/Cap.lean) and [odd](LucasB/Odd/Integrality.lean) orders. At order one the proof allows one additional factor $b-1$. The [cost estimate](LucasB/Cost/CostNew.lean) uses $1055/1000<19/18$, enough to force a nonzero integer of absolute value less than one. The paper's exact evaluation of the cubic coefficient and its finite computations are outside these targets.

The [LucasInd](LucasInd/) and [LucasB](LucasB/) directories adapt Shawn Krisman's [mixed determinant](https://github.com/telaviv/lucas-reciprocal-independence/tree/56f890cf97e2e2a2e260929cf6ce8d6b90476014) and [integer-base estimates](https://github.com/telaviv/lucas-b-irrationality/tree/51aae2c919b2d295fd15a8d74e32bd33c81c0a57). The main extension is to prove the latter estimates with both moments present and arbitrary signs. See [NOTICE](NOTICE), the [license](LICENSE) and the [source record](formalization.yaml).

## Verification

Run these commands here with Lean 4.36.0 and the committed Lake manifest.

~~~sh
lake exe cache get
lake build OddLambert OddLambertSolution
sh compare.sh
~~~

The final command requires LeanExport and Comparator. It exports the [Challenge](OddLambertChallenge.lean) and [Solution](OddLambertSolution.lean) separately. Only the Challenge contains statement placeholders. The proofs use propositional extensionality, classical choice and quotient soundness.
