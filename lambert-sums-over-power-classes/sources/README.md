# Sources and reading guide

[Manuscript](../output/pdf/lambert-sums-over-power-classes.pdf) · [Review scope](../review/README.md)

The references below identify the results used in the paper and the comparisons checked for the 16 December 2026 draft. The search was targeted. It does not establish priority.

## The question and the class of exponents

- [Erdős and Graham, *Old and new problems and results in combinatorial number theory*](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf), p. 62, question (iii), is the source of the problem. [Erdős problem 257](https://www.erdosproblems.com/257) gives its current numbering.
- [Luca and Tachiya](https://doi.org/10.1142/S1793042113501121), Theorem 1.1, treat nonzero periodic integer coefficients with signs. We used the authors' restatement in [Theorem A, p. 139](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/2014-14.pdf). We did not have the original publisher text in full. Theorem 2 here recovers their positive-base conclusion by taking the power to be Euler's totient of the period.
- [Duverney and Tachiya](https://doi.org/10.1515/forum-2018-0299), [Examples 1.1 and 1.2 in the authors’ manuscript](https://danielduverney.fr/documents/theorie-des-nombres/DuverneyTachiya190522.pdf#page=4), give two different precedents. The squarefree integers take the first member of each square class. The sums of two squares form an infinite union of whole classes. For the latter, Example 1.2 gives independence at powers of any one fixed integer base of absolute value greater than one. Section 3.3 shows the relation that appears when the two signs are combined.
- Krisman at [even bases](https://hexagonmath.org/2612.01113v1), Theorem C, and [odd bases](https://hexagonmath.org/2612.01218v1), Theorem 1.1, treats squarefree exponents. The odd-base theorem includes both signs.

## Divisor sums and earlier results

- [Erdős (1948)](https://www.renyi.hu/~p_erdos/1948-04.pdf), pp. 63–64, uses the divisor expansion and consecutive congruences. [Erdős (1968)](https://www.renyi.hu/~p_erdos/1969-09.pdf), pp. 222–223, uses restricted divisor sums for pairwise coprime supports and states an extension. [Cook](https://wcook04.github.io/practical-formal-verification/papers/erdos-257-mersenne-support-subseries.pdf), Appendix A, Theorem A.1, supplies the argument without coprimality. Section 5 here must find many witnesses despite cancellations.
- [Ringer, Appendix F.11.1, p. 134](https://hexagonmath.org/pdf/2612.01141v1#page=134), changes one prime coordinate by $p^{\alpha-1}\lfloor p/2\rfloor$. At the center this replaces the divisors of $t$ by those of $t/p$. The divisor sets agree at shifts with $0<|s|<p^\alpha/3$. Our [reciprocal mass paper, §3.2](https://hexagonmath.org/2612.02914v1), makes this comparison at a record prime power to isolate one signed coefficient. Section 5 here repeats the procedure while excluding primes to produce many witnesses with disjoint sets of large prime factors.
- Our [sparse theorem](https://hexagonmath.org/2611.01392v1), Theorem 1, already treats finite unions of square classes. Our [reciprocal mass theorem](https://hexagonmath.org/2612.02914v1), Theorem 1 and §2, supplies the earlier growth criterion for relations at powers of one base.
- Our papers on [prime pairs](https://hexagonmath.org/2612.01288v1), §6, Lemma 3, and [three prime factors](https://hexagonmath.org/2612.01341v1), §6, use related sieve estimates. Section 4 here tracks the character coefficients relative to the surviving proportion, also after deleting primes.
- [Variation of the coefficients of a rational Lambert sum](https://hexagonmath.org/2612.03007v1), Theorem 1(ii) and §3, treats nonnegative sequences and gives the earlier block sieve. Signed differences require a separate argument.

## Analytic inputs

- [Petrow, *Introduction to analytic number theory*](https://metaphor.ethz.ch/x/2018/hs/401-3100-68L/IANTnotes2018.pdf), Theorems 2.15 and 11.2, gives Mertens' estimate and the smoothed Siegel–Walfisz estimate. Section 8 uses the latter with a smooth weight on the von Mangoldt function.
- [Zagier, *Newman's short proof of the prime number theorem*](https://doi.org/10.2307/2975232) supplies the prime count used for the examples in §3.
- [Vaughan, *The large sieve*](https://personal.science.psu.edu/rcv4/LargeSieve.pdf), Theorem 4, gives the multiplicative large sieve for primitive characters used in §8. The passage to products of primes and the conditioning estimates are proved in the paper.
- [Conrad, *Gauss and Jacobi sums*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf), Corollary 2.5 and Theorem 2.6, covers the trivial and nontrivial character cases in §9.

We use the cited theorems as external results. The [finite checks](../checks/README.md) address local identities and small instances of the construction.
