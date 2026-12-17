# Linear independence of Lambert sums over power classes

**twinheterodox**<br>
Prepared with Codex

[Read the paper](output/pdf/lambert-sums-over-power-classes.pdf) · [LaTeX source](paper/lambert-sums-over-power-classes.tex) · [Verification archive](output/pdf/lambert-sums-over-power-classes-checks.zip) · [Exact checks](checks/README.md) · [Sources](sources/README.md) · [Review scope](review/README.md)

## Lean

[Verified statements and proof sources](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/22b0a0035954e473ee26e74afac42827c4ba9fe9/lambert-sums-over-power-classes/lean/README.md) · [Current project](lean/README.md)

The two sufficient conditions in Corollary 6 each give a rational relation. If every selected exponent is even, the two signs give equal sums. If the nonzero level polynomials coincide and divide 1 − z^r, the quotient supplies explicit coefficients at powers of the positive base. The coefficient at the negative base is one. Necessity, the independence and quantitative variation theorems, sparse edits, deletion criteria and separate examples remain outside this proof.

Color 2 red and 3 blue. Color every other squarefree positive integer red or blue however you like. Give each integer the color of its squarefree part. Thus 8 and 18 are red, while 12 and 27 are blue.

Sum $1/(2^n-1)$ separately over the red and blue exponents to obtain $R$ and $B$. Can you choose the colors to make $R-B$ rational?

**No.** For every such coloring, $1,R,B$ are linearly independent over the rationals. You can even recolor all the powers of two afterwards.

## Power classes and changes of color

For integers $b\ge 2$ and $r\ge 1$, write

$$
L_b(A)=\sum_{n\in A}\frac{1}{b^n-1}.
$$

An $r$-th power class consists of the numbers $uk^r$ with $k\ge1$ for one fixed $u$ divisible by no $r$-th power of a prime. Color any collection of whole classes. Theorem 1 proves linear independence of $1$ and the sums for all colors used. Corollary 4 allows changes in each color set at up to $X^{o(1)}$ positions through $X$.

Section 2 gives a short proof for exact symmetries. The rest of the paper asks how often a symmetry must fail if a bounded integer sequence $a$ of infinite support gives a rational Lambert sum. Count the failures of $a(p^r n)=a(n)$ through $n\le Y$ for each prime $p$ between $Z$ and $2Z$.

- Theorem 3(i) finds more than $Z^\delta$ failures through $Y=Z^C$ with fewer than $\varepsilon Z/\log Z$ exceptional primes, for suitable $C,\delta>0$ depending on the prescribed tolerance and the initial data.
- Theorem 3(ii) searches through $Y=\exp((\log Z)^{126})$. Fewer than $Z^{1-c}$ primes have at most $Z^c$ failures, where $c=1/(10^7rb)$.

Both conclusions hold at every sufficiently large scale. The signed coefficients allow the test to detect cancellation between colors.

## What happens when the base changes sign?

Take all the squares as exponents. The sums at the distinct powers of $b$ and $-b$ satisfy an explicit linear relation. Add the exponents $6k^2$ and the resulting sums, together with $1$, are linearly independent. Section 3.3 gives an exact test for every nonempty union of power classes.

Section 3.4 gives a density-one example. Delete any selection of powers of two from the positive integers. The sums at all distinct powers of both bases, together with $1$, are independent **exactly when infinitely many powers of two are deleted and infinitely many are kept**. For example, deleting $2^{k^2}$ for every $k\ge1$ gives independence. Deleting every $2^k$ for $k\ge1$ gives dependence.

More generally, start with the perfect $r$-th powers and change membership only at integers whose odd parts lie in a fixed finite set. Corollary 7 shows that independence holds exactly when $n$ and $2^r n$ have different membership for infinitely many $n$.

Why restrict the odd parts? Delete $1,3,9,27,\ldots$ instead. Every deleted integer has its double in the remaining set. Yet a relation survives because cubing the base moves each deleted term to the next one. The end of §3.4 gives the relation explicitly.

## Reproduction

From this directory run

```sh
python3 checks/check.py
python3 tools/build_paper.py
```

The checks use Python 3.9 or later and its standard library. The build also uses pdfLaTeX with the New TX fonts and Poppler's `pdfinfo`. It compares two clean builds, reproduces the verification archive and runs the checks from a fresh extraction. The [build record](paper/build-record.json) gives the compiler, page count and SHA-256 hashes.

The [Apache License, Version 2.0](../LICENSE) covers the project-owned material here and in the verification archive.
