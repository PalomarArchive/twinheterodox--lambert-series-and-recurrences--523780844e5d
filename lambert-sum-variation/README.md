# Variation of the coefficients of a rational Lambert sum

**twinheterodox**<br>
Prepared with Codex

[Read the paper](output/pdf/lambert-sum-variation.pdf) · [LaTeX source](paper/lambert-sum-variation.tex) · [Verification archive](output/pdf/lambert-sum-variation-checks.zip) · [Exact checks](checks/README.md) · [Sources](sources/README.md) · [Review scope](review/README.md)

## Lean

[Verified statements and proof sources](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/be8381cabd7c6740a0120322773d89e00a7f39a6/lambert-sum-variation/lean/README.md) · [Current project](lean/README.md)

For a Boolean polynomial in squarefree form with integer weight not divisible by 2^j, some nonempty family of its monomials has size plus the number of uncovered coordinates at most j. On at least jk coordinates this forces a face of dimension exactly k with odd weight, for every positive k. The Lambert series estimates, production of the divisor arrays, quantitative prime and shift results, coloring, examples and applications are outside this proof.

[Erdős problem 257](https://www.erdosproblems.com/257) asks whether every infinite selection of the terms $1/(2^n-1)$ has irrational sum. What would the decisions to keep or drop terms have to look like in a counterexample?

## Taking half the terms

Take two, skip two. Take four, skip four, twice. Take eight, skip eight, three times. At stage $j$ repeat a run of $2^j$ selected integers and $2^j$ omitted integers exactly $j$ times.

This set has density one half. Yet up to $X$ the decision changes only $O((\log X)^2)$ times. **The corresponding sum is irrational.** The same proof works for any infinite selection changing this rarely, whatever its density.

## When the shift can grow

Put $X_0=0$ and $X_j=2^{j!}$ for $j\ge1$. On each interval $(X_{j-1},X_j]$ start afresh, taking $j$ integers and skipping $j$ repeatedly. Every fixed shift gives $X^{1-o(1)}$ changes through $X$. But the shift $2j$ preserves every decision inside the last stage, so at $X_j$ it gives at most $X_j^{1/j}$ changes for $j\ge2$. **Theorem 1 rules out a rational sum.**

At $X_4=16{,}777{,}216$, the [checker](checks/check.py) counts **4,194,309** changes for a shift of one and **38** for a shift of eight.

## What rationality would force

Let $b\ge2$ be an integer and $f$ a bounded sequence of nonnegative integers with infinite support. Suppose

$$
\sum_{n\ge1}\frac{f(n)}{b^n-1}\in\mathbb Q.
$$

**Theorem 1** gives constants $\delta>0$ and $B$ such that the following hold for every sufficiently large $X$. All inputs to $f$ are at most $X$, and all starting integers $n$ exceed $X^\delta$.

- For each $1\le h\le X^\delta$, the values at $n$ and $n+h$ disagree at least $X^\delta$ times.
- Outside at most $B$ exceptional primes, every prime power $q=p^r\le X^\delta$ gives at least $X^\delta$ nonzero differences $f(qn)-f(n)$ with $v_p(n)<(b-1)r$. At base two and $r=1$ this means $p$ does not divide $n$.
- For the same powers, the difference $f(qn)-f(n)$ itself changes at least $X^\delta$ times under every one of the shifts $h$. Here the starting valuation is unrestricted.

**Theorem 2** treats disjoint groups of prime powers. For a fixed prime outside a finite exceptional set, every fixed power produces $X^{1-o(1)}$ changes along some sequence of cutoffs, as a consequence of Proposition 9. The sequence may depend on the power.

## A parity test in every dimension

For a binary selection $f=\mathbf1_A$ at base two, **Theorem 3** gives a finite coloring after finitely many primes are discarded. Take any distinct primes $p,q$ of one color. For infinitely many $n$, an odd number of

$$
n,\quad np,\quad nq,\quad npq
$$

belong to $A$. This holds for every fixed number of primes in the color and for all fixed positive powers. Along scales common to the color, the number of successes through $Y$ is $Y^{1-o(1)}$. The proof also gives tests of growing dimension at each large cutoff, allowing the primes to vary.

For example, mark any unordered pairs of distinct primes. Keep an integer when it contains an odd number of marked pairs, counting each pair once. **Every infinite selection of this kind gives an irrational sum.** With three varying primes, every marked pair ignores at least one of them. The eight corners therefore have even total parity.

These are necessary conditions for rationality. The unrestricted question remains open in this work.

## Reproduce the files

From this directory in the repository, run

~~~sh
python3 checks/check.py
python3 tools/build_paper.py
~~~

The second command needs Python 3.10 or later, pdfLaTeX with the packages used by the [source](paper/lambert-sum-variation.tex), and Poppler's `pdfinfo`. It compiles twice from clean directories, checks the final logs and PDF author, constructs the verification ZIP twice and replays the extracted program. The [build record](paper/build-record.json) includes the compiler, page count and SHA-256 hashes.

Project-owned material is available under the [Apache License 2.0](../LICENSE).
