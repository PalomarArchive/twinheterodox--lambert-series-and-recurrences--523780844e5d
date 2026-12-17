# Sources and reading guide

The [manuscript](../paper/mersenne-subsums.tex) contains the full bibliography. The comparisons concern the passages below. They do not establish priority.

## The original series

- P. Erdős, [On the irrationality of certain series](https://users.renyi.hu/~p_erdos/1988-22.pdf#page=4), p. 105, asks the question for distinct exponents and also considers bounded shifts. [Problem 257](https://www.erdosproblems.com/257) supplies the modern numbering.
- P. Erdős, [On arithmetical properties of Lambert series](https://www.renyi.hu/~p_erdos/1948-04.pdf), pp. 63–66. We use the divisor expansion and the irrationality of the full sum at base two. This excludes cofinite choices for rational targets.
- S. Kakeya, [On the set of partial sums of an infinite series](https://doi.org/10.11429/ptmps1907.7.14_250), p. 251, compares terms with their tails. V. Kovač and T. Tao, [Remark 4.1](https://arxiv.org/abs/2406.17593v4), explain uniqueness for reciprocal Mersenne sums.
- W. Cook, [Reciprocal Mersenne subseries](https://wcook04.github.io/practical-formal-verification/papers/erdos257-mersenne-reasoning-surface.pdf), September 30, 2026, Theorems 1.8 and 1.11, gives the geometry and greedy criterion. Our right endpoint convention asks for infinitely many selected terms.
- C. M. Hong, [On the rationality of reciprocal Mersenne subsums](https://doi.org/10.5281/zenodo.23287959), Lemma 4.1, gives a periodic carry reset. Here the recorded equal bits constrain carries of differences between two finite words.
- P. Erdős, [Representations of real numbers as sums and products of Liouville numbers](https://users.renyi.hu/~p_erdos/1962-18.pdf), pp. 59–60, treats sums and products without imposing the common series and disjointness conditions of Theorem 5.

## Comparing trials

- Our [Sparse changes of denominator in reciprocal Mersenne sums](https://hexagonmath.org/2612.02147v1), particularly Section 8, Lemma 9, compares choices by following a disagreement to a prime multiple. Our [Rational subsums with fixed sparse Mersenne shifts](https://hexagonmath.org/2612.02532v1), Section 3.1 (7), Lemma 3 and Section 8, uses a short arc and controls unwanted contributions. Here the three residues come from reading ten known entries of three different words at one position.
- P. Erdős, [Beweis eines Satzes von Tschebyschef](https://users.renyi.hu/~p_erdos/1932-01.pdf), p. 194, states Bertrand's postulate. T. Trudgian, [Updating the error term in the prime number theorem](https://doi.org/10.1007/s11139-014-9656-6), Theorem 1, gives more than the error bound needed for prime intervals of length comparable to $R/\log^2 R$. We use its consequence for the reciprocal sum over primes between $u$ and $u^2$ as well.
- T. Tao and J. Teräväinen, [Section 1.2](https://arxiv.org/abs/2512.01739v2), explain varying the prime cutoff with the shift. See also our [Variation of the coefficients of a rational Lambert sum](https://hexagonmath.org/2612.03007v1), Section 3. Section 5 of the present paper proves the required estimates including the ten forced primes and the extra divisibility condition.

## The size of the selected set

- S. Ringer, [The Erdős–Borwein constant and the digits of Lambert series](https://hexagonmath.org/2612.01141v1), Proposition 9.5(i), rules out the close dyadic approximations from Theorem 1 when the exponents have convergent reciprocal sum. Appendix F.11.1 supplies the prime power change used in the earlier mass argument.
- Our [Reciprocal mass of rational Lambert sums](https://hexagonmath.org/2612.02914v1), Sections 3–7, gives two large sets of positions before using exact integrality. Section 7 here uses that estimate for $q=2^\ell-1$ when the digits rarely change under a shift by $\ell$. Section 7.3 adjusts both prime cutoffs in that proof to retain a larger sample. Section 9 uses the earlier Theorem 1 directly for signed rational sums.
