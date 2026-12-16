# Sources and scope

The [paper](../output/pdf/lambert-sum-variation.pdf) gives the sampling estimates, the simultaneous prime construction, the divisibility arguments and the transfer from rationality to variation. It uses the prime number theorem and the relative hypergraph removal lemma as external theorems. The comparisons below identify what earlier work supplies. No priority claim rests on the literature search.

## The question and earlier criteria

- Erdős and Graham, [Old and New Problems and Results in Combinatorial Number Theory](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf), p. 62, (iii), ask the question for arbitrary increasing sequences of exponents. See also [Erdős (1988)](https://doi.org/10.1017/CBO9780511897184.009), p. 105, and [Erdős problem 257](https://www.erdosproblems.com/257).
- [Luca and Tachiya](https://doi.org/10.1142/S1793042113501121), Theorem 1.1, prove irrationality for nonzero periodic integer coefficients at integral bases of absolute value greater than one. We checked the statement in the [authors’ later paper](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/2014-14.pdf), Theorem A, p. 139. We did not have the full publisher text of the original article. Section 1 of the present paper explains the roles of the sign assumption, an increasing range of shifts and sparse failures of a period.
- [Cook, Irrationality criteria for Lambert subseries](https://wcook04.github.io/practical-formal-verification/papers/erdos-257-mersenne-support-subseries.pdf), Theorems 1.2, 3.1, 4.1 and Appendix A. The comparison concerns direct application of the finite-prime weight, divisor cover and combined criteria.
- [Ringer, The Erdős–Borwein constant and the digits of Lambert series](https://hexagonmath.org/2612.01141v1), Theorem 9.6, condition (9.2). A tail of the support with positive density prevents the requisite fractional moment from tending to zero.
- Our earlier [Reciprocal mass of rational Lambert sums](https://hexagonmath.org/2612.02914v1), Theorem 1, gives a lower bound for the harmonic sum of a counterexample. Both selections of density one half here have harmonic sum asymptotic to half the logarithm of the cutoff.

## How the divisor comparisons arise

- [Erdős (1948)](https://www.renyi.hu/~p_erdos/1948-04.pdf), pp. 63–64, uses the divisor expansion and consecutive congruences. [Erdős (1968)](https://www.renyi.hu/~p_erdos/1969-09.pdf), pp. 222–223, uses a restricted divisor count. Cook’s Theorem A.1 gives the summable-support argument without coprimality. Section 4.1 uses positivity to supply many disjoint prime products with a common bounded factor.
- [Tao and Teräväinen](https://arxiv.org/abs/2512.01739v2), Theorem 1.3 and §§5.1–5.2, combine the integer tails after translating and dilating. Section 2 explains how replacing a prime divisor by a nearby one allows us to locate changes of the coefficients.
- Our [prime-pairs paper](https://hexagonmath.org/2612.01288v1), §§4–7, and [paper on three prime factors](https://hexagonmath.org/2612.01341v1), Lemma 2 and §§4–6, share early contributions between tests and use a common sample. The present proof estimates the entire divisor count after a prescribed part has been removed. The number of prime factors of a selected exponent is unrestricted.
- [Carlet](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf), pp. 179–180, discusses weight divisibility for bounded Boolean degree. Section 6 keeps track of the variables in the monomials contributing to the parity expansion, allowing one finite coloring to serve all fixed dimensions.

## Prime labels

- [Green and Tao](https://doi.org/10.4007/annals.2008.167.481) give the prime progression theorem. [Tao and Ziegler](https://arxiv.org/abs/1409.1327v2), Theorem 5, treats fixed polynomial patterns, and [Shao](https://arxiv.org/abs/2611.23488v1), Theorem 1.1, gives a polylogarithmic step for arithmetic progressions. In Section 7 a prescribed divisor of the step may grow faster than any fixed power of the logarithm.
- [Conlon, Fox and Zhao, A relative Szemerédi theorem](https://arxiv.org/abs/1305.5440v2), Definition 2.8 and Theorem 2.12. Section 9 uses the relative removal result with one edge type for each omitted coordinate. The proof checks the required doubled linear forms condition in that setting.
- [Tao’s note on Goldston–Yildirim estimates](https://www.math.ucla.edu/~tao/preprints/Expository/gy-corr.dvi) and [Conlon, Fox and Zhao, The Green–Tao theorem](https://arxiv.org/abs/1403.2957v4), Proposition 8.3 and §§8–9, supply the smooth divisor majorant and the Fourier calculation. We track the missing Euler factors and residue counting error uniformly in the growing modulus.
- [Zagier’s exposition of the prime number theorem](https://doi.org/10.2307/2975232) supplies the elementary prime counts used in Sections 6 and 9.
