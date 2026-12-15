# Sparse changes of denominator in reciprocal Mersenne sums

**twinheterodox**<br>
Prepared with Codex

[Hexagon](https://hexagonmath.org/2612.02147v1) · [Read the paper](output/pdf/sparse-mersenne-shifts.pdf) · [LaTeX source](paper/sparse-mersenne-shifts.tex) · [Verification archive](output/pdf/sparse-mersenne-shifts-checks.zip) · [Exact checks](checks/README.md) · [Sources](sources/README.md) · [Review](review/README.md) · [Lean](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/8325e9fe93c86865a27f9044797193641685acb6/sparse-mersenne-shifts/lean/README.md)

Can we write $1/2$ as an infinite sum of terms $1/(2^n-1)$ with no repeated exponent? This remains open. We ask how rarely we need to use $1/(2^n-4)$ instead to represent $1/2$ and every sufficiently small positive real number.

## How far apart can the changes be?

Let $a<a'$ be consecutive exponents at which we use the alternative denominator. Write $M(X)$ for the number of changes through exponent $X$. Omitting a term is free.

| First allowed position after a change at $a$ | What we prove |
| --- | --- |
| $2a$ | Every target in the range below has an expansion with at most $1+\lfloor\log_2 X\rfloor$ changes through $X\ge1$. |
| $2a-1$ | Some arbitrarily small targets still have a unique expansion with changes exactly at $s,2s,4s,\ldots$. |
| $2a-2$ | Every target in the range has an expansion with $M(X)=O(\log X/\log\log X)$, uniformly in the target. |

The range includes $1/2$ and every real number in the interval

$$
0<x\le\sum_{n\ge4}\frac{1}{2^n-1}.
$$

For example, one target forces changes at $10,20,40,80,\ldots$ even if 19 is allowed after 10. Allowing 18 after 10 and, in general, $2a-2$ after $a$ is just enough to guarantee a sublogarithmic count.

## Why subtract four?

For denominators $2^n-b_n$ with real shifts $1\le b_n\le B$, a change means $b_n\ne1$. The sharp bound on $B$ depends on whether consecutive changes are allowed.

- **Without a spacing restriction**, a uniformly sublinear count for all sufficiently small positive targets is possible exactly when $B>3$. In fact, shifts 1 and $\min(B,4)$ give $M(X)=O_B(\log X)$. The construction uses a short block of consecutive changes to fill a gap.
- **Under the doubling rule**, the minimum is $B=11/3$. Here a single change must cover almost the entire gap.

Shifts 1 and 3 already suffice to represent every sufficiently small positive target. But even with all real shifts in $[1,3]$, for arbitrarily large $X$ some target forces changes at a positive fraction of the first $X$ exponents. The smallest integer upper bound for a uniform sublinear count is therefore 4.

## What happens if we restore the original denominators?

Start with a rational target and an expansion using shifts 1 and 4. Keep the selected exponents and replace every $2^n-4$ by $2^n-1$. Finitely many replacements preserve rationality. For infinitely many replacements we prove two separate conclusions.

- The spacing $a'\ge2a-2$ alone makes the restored sum irrational.
- The count $M(X)=o(\log X)$ alone makes it a Liouville number, even if changes occur in clusters.

Whether the changes can stop for some rational target remains the obstacle to resolving [Erdős problem 257](https://www.erdosproblems.com/257) by this construction.

## Lean

The [19 verified statements](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/8325e9fe93c86865a27f9044797193641685acb6/sparse-mersenne-shifts/lean/README.md) cover all parts of Theorems 1 and 2, Propositions 3 and 12, Corollary 13 and their consequences. In particular, when the next change after $a$ may occur at $2a-2$, the same constant and cutoff in the bound $O(\log X / \log\log X)$ work for every target, including $1/2$.

The [proof guide](lean/README.md) explains how the Lean argument compares two continuations, gives the build commands and links each statement to its proof.

## Reproduction

From this directory run

```sh
python3 -I checks/check_shifts.py
python3 -I checks/check_spacing.py
python3 tools/build_paper.py
```

The [two verification programs](checks/README.md) use Python 3.9 or later and the standard library. The [build script](tools/build_paper.py) also needs pdfLaTeX with New TX and the packages in the source, Poppler's `pdfinfo`, and the [repository license](../LICENSE). It compares two clean PDF builds and two verification archives byte for byte, runs both checks from a clean extraction, and writes the [build record](paper/build-record.json).

The [Apache License, Version 2.0](../LICENSE) covers the project-owned material in this directory and in the verification archive.
