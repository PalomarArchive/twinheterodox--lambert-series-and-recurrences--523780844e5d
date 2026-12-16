# Sources and scope of the comparisons

The [manuscript](../output/pdf/reciprocal-mass.pdf) gives the proofs of the reciprocal mass estimates, the sieve bounds and the applications. The main external estimates used in the proof are classical bounds on primes. The other works below supply the question, earlier results and points of comparison.

## The question and its history

- [Erdős, On the irrationality of certain series. Problems and results (1988)](https://doi.org/10.1017/CBO9780511897184.009), p. 105, poses the question about an arbitrary infinite selection. See also [Erdős problem 257](https://www.erdosproblems.com/257).
- [Erdős, On arithmetical properties of Lambert series (1948)](https://www.renyi.hu/~p_erdos/1948-04.pdf), pp. 63–64, expands the full series in divisor counts and uses congruences at consecutive arguments.
- [Erdős, On the irrationality of certain series (1968, issued 1969)](https://www.renyi.hu/~p_erdos/1969-09.pdf), pp. 222–223, proves the pairwise coprime case and states the extension to reciprocal summability. Equation (3) uses the restricted divisor count.

## What can be deduced from earlier criteria?

- [Cook, Irrationality criteria for Lambert subseries](https://wcook04.github.io/practical-formal-verification/papers/erdos-257-mersenne-support-subseries.pdf), 30 September 2026. Theorem A.1 gives the proof without coprimality. Theorems 1.2, 3.1 and 4.1 concern a finite-prime weight, divisor covers and their combination. Section 2.1 of our paper uses Cook's Section 5.1, equation (7), to test the cover condition.
- [Ringer, The Erdős–Borwein constant and the digits of Lambert series](https://hexagonmath.org/2612.01141v1). Theorem 9.6 uses the vanishing fractional moments in (9.2). Appendix F.11.1, especially pp. 134–135, changes one prime-power coordinate. Section 3.2 of our paper uses a record prime power to isolate a single signed coefficient. See also [Cook's companion manuscript](https://wcook04.github.io/practical-formal-verification/papers/erdos257-mersenne-reasoning-surface.pdf), Lemma 6.57, 30 September 2026.
- [Rational relations among sparse Lambert sums](https://hexagonmath.org/2611.01392v1), Theorem 1, Corollary 2 and §2. Our earlier summability result allows unbounded integer coefficients when the weighted absolute sum converges. It already handles the case in which all prime factors belong to a fixed finite list.
- [Tao and Teräväinen](https://arxiv.org/abs/2512.01739v2), Theorem 1.3, gives irrationality over the primes at base two. [Prime Lambert sums at powers of one base](https://hexagonmath.org/2611.01468v1), Theorem 1 and Corollary 2, treats arbitrary infinite prime sets. The growth hypothesis in Corollary 3 of the present paper allows composite exponents and does not apply to the full set of primes.
- [Every infinite Lambert subseries with at most three prime factors per exponent is irrational](https://hexagonmath.org/2612.01341v1), Theorem 1 and §1.2. The blocks in the present paper allow unbounded numbers of prime factors.

The comparisons for the enlarged example concern direct application of the indicated criteria. They do not rule out every argument combining earlier results. The search was targeted and does not establish priority.

## Estimates on primes

- [Mertens, Ein Beitrag zur analytischen Zahlentheorie (1874)](https://doi.org/10.1515/crll.1874.78.46), [p. 52, equation (13)](https://gdz.sub.uni-goettingen.de/download/pdf/PPN243919689_0078/LOG_0005.pdf#page=8). We use the asymptotic for the sum of the reciprocals of the primes, including the constant and an error tending to zero when taking differences.
- [Villarino, Mertens' proof of Mertens' theorem](https://arxiv.org/abs/math/0504289v3), Theorem 11, gives the Chebyshev bound used for the size of a record and the modulus of the two progressions.
