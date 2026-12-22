# Weighted reciprocal Lucas sums

## Higher weighted Lucas sums and even q-beta values

Write $B_j=\sum_{m\ge1}m^{2j-1}/L_{2m}$. For some $2\le j\le10$, the numbers $1,B_1,B_j$ are linearly independent over $\mathbb Q$. The family contains an infinite linearly independent subfamily. Both conclusions hold with $L_{2am}$ in the denominator for every fixed positive integer $a$.

[Read the paper (PDF)](output/pdf/higher-weight-lucas-sums.pdf) · [LaTeX source](paper/higher-weight-lucas-sums.tex) · [Exact coefficient checker](checks/check_higher_weight_forms.py) · [Hexagon 2611.00942v1](https://hexagonmath.org/2611.00942v1) · [Lean proof](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/d7adc1a5db78e1057b097d5b9b1891093c771418/weighted-even-lucas-reciprocals/higher/lean/README.md)

Lean proves both theorems for all the stated parameters, including every positive Lucas stride. The proof constructs a different family of integer forms and proves its own growth estimates. The guide explains how they yield the paper’s rank bound.

### Rank criterion and series identities

The proof of [`nesterenko`](higher/lean/HigherLucas/Rank.lean) adapts Nesterenko’s linear independence criterion in the quadratic-rate form of [Jouhet and Mosaki, Proposition 1.4](https://doi.org/10.1090/S0002-9947-2010-05236-5), as in Section 4 of the paper. The Lean statement explicitly singles out a coordinate equal to $1$.

For $j \ge 1$, the paper uses [`as_q_beta`](higher/lean/HigherLucas/Convergence.lean) with $0 < q < 1$ and [`stride_value`](higher/lean/HigherLucas/Main.lean) with integer stride $a \ge 1$. Both series identities then compare absolutely convergent sums. For $q > 1$ the first series also converges, since replacing $q$ by $1/q$ leaves each term unchanged.

The identities themselves allow $q=1$ and $a=0$, respectively. At either boundary the terms on both sides are $n^{2j-1}/2$ for $n \ge 1$, so they fail to tend to zero. Lean’s `tsum` assigns zero to a divergent series. The boundary identities therefore say only $0=0$. The rank and independence theorems exclude both boundaries.

### Checking the coefficients

Run `python3 -B checks/check_higher_weight_forms.py` from this paper’s directory to check five cases by exact arithmetic at both quadratic embeddings. [Build instructions](README.txt) · [Expected output](checks/higher-weight-expected.json)

## A weighted reciprocal Lucas sum lies outside ℚ(√5)

For each fixed positive integer $a$, the sum $\sum_{n\ge1} n/L_{2an}$ lies outside $\mathbb Q(\sqrt5)$ and is therefore irrational. The paper proves this from a theorem for the weight-two value $\beta_{1/b}(2)$ at real algebraic integer bases greater than one whose other conjugates have modulus at most one.

[Hexagon 2611.00639v1](https://hexagonmath.org/2611.00639v1) · [Read the paper (PDF)](output/pdf/weighted-even-lucas-reciprocals.pdf) · [LaTeX source](paper/weighted-even-lucas-reciprocals.tex) · [Lean proof](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/f6baa1c6125ae7a29bb9af216c3e97a76a045421/weighted-even-lucas-reciprocals/lean/README.md)

From this paper’s directory, run `python3 -B tools/build_paper.py` to build the paper or `python3 -B checks/check_three_poles.py` to reproduce the exact size-three calculation at both Lucas embeddings. [Requirements and instructions](README.txt) · [Expected output](checks/reference-results.json) · [Review scope](review/audit-scope.json)

The manuscripts and explanatory text are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The software is distributed under [Apache-2.0](LICENSE).
