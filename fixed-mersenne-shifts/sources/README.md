# Sources and reading scope

The [manuscript](../paper/fixed-mersenne-shifts.tex) includes the bibliography. No external data are required to run the checks.

## Questions and earlier results

- P. Erdős, [On the irrationality of certain series. Problems and results](https://doi.org/10.1017/CBO9780511897184.009), 1988, pp. 102–109. The closing question on [p. 105](https://users.renyi.hu/~p_erdos/1988-22.pdf#page=4) asks about distinct exponents and about bounded shifts. See also T. F. Bloom, [Erdős problem 257](https://www.erdosproblems.com/257).
- twinheterodox, [Rational relations among sparse Lambert sums](https://hexagonmath.org/2611.01392v1), Theorem 1 and Corollary 2. Theorem 1 concerns signed integer coefficients with finite absolute sum after division by the exponent. Lemma 8 applies it after doubling the difference of two sums and gathering the coefficients of each ordinary term. Parity detects changes one index later.
- twinheterodox, [Sparse changes of denominator in reciprocal Mersenne sums](https://hexagonmath.org/2612.02147v1), Theorems 1 and 2. Those results allow different changes for different real targets and quantify the shift range required for a uniform sublinear count. The present paper chooses one sequence for rational targets under repeated halving.
- P. Erdős, [On arithmetical properties of Lambert series](https://www.renyi.hu/~p_erdos/1948-04.pdf), 1948, pp. 63–66. The theorem on the first page at $t=2$ gives irrationality of $1+\beta$. We use this result to separate the finitely many nonzero rational fractional parts from $\beta$.

## Separation, measure, carries and choice of positions

- S. Kakeya, [On the set of partial sums of an infinite series](https://doi.org/10.11429/ptmps1907.7.14_250), 1914, pp. 250–251. The announcement on p. 251 concerns subsum sets and tail inequalities. Section 1 gives the direct compactness argument under strict separation at every index.
- V. Kovač and T. Tao, [On several irrationality problems for Ahmes series](https://doi.org/10.1007/s10474-025-01528-0). Remark 4.1 of [arXiv:2406.17593v4](https://arxiv.org/abs/2406.17593v4) gives the separation argument for ordinary Mersenne weights. Section 5, p. 17, gives the sum $3/4$ over all exponents with denominators $2^d+b_d$ and $1\le b_d\le 5$.
- W. Cook, [Reciprocal Mersenne subseries](https://wcook04.github.io/practical-formal-verification/papers/erdos257-mersenne-reasoning-surface.pdf), 30 September 2026, Theorems 1.8 and 1.9, Remark 1.10 and Theorem 1.11. The first two give the measure of the original subsum set and its restrictions. The greedy criterion for the original weights is the starting point for Section 2.
- Z. Nitecki, [Subsum Sets: Intervals, Cantor Sets, and Cantorvals](https://arxiv.org/abs/1106.3779v2), pp. 8–9, Theorem 4(1). Version 2 gives the measure formula explicitly. Section 1.2 applies the nested interval argument to both choices of denominator, then bounds the measure of targets missed at any halving from a specified point onwards.
- H. Hornich, [Über beliebige Teilsummen absolut konvergenter Reihen](https://doi.org/10.1007/BF01707309), 1941, pp. 316–320. The attribution follows Nitecki on p. 9. We checked the publisher’s bibliographic record. The original full text required subscription access.
- C. M. Hong, [On the rationality of reciprocal Mersenne subsums](https://doi.org/10.5281/zenodo.23287959), 10 October 2026, Sections 2–4. The binary tails count carries. Lemma 4.1 gives a periodic zero-carry position for a bounded number of copies. Section 3 of this paper compares several positions using the same choices. We do not rely on finite certificates from that paper.
- T. Tao and J. Teräväinen, [Quantitative correlations and some problems on prime factors of consecutive integers](https://arxiv.org/abs/2512.01739v2), Section 1.2. The sieve cutoff decreases as the shift increases. Section 8 gives its own inclusion–exclusion proof for a finite collection of rescaled positions and the two required divisor tails.

These comparisons concern the stated passages. They do not establish priority.
