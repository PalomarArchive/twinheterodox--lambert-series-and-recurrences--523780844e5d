# Review guide

[Manuscript](../output/pdf/mersenne-subsums.pdf) · [Finite checks](../checks/README.md) · [Reading guide](../sources/README.md)

Independent AI reviews on 16 December 2026 checked the mathematics and exposition of the 16- and 18-page drafts. Both reviews found no proof gap and reproduced the finite calculations. The first reviewer proposed the fixed shift argument for $\kappa>0.024$. The final review checked the strengthened Proposition 2 for every fixed $\kappa>0$, including both prime cutoffs in Section 7.3, the conditional divisibility estimates and the sample size $M\exp(-o(T))$.

After the final review we clarified the summands in the abstract, identified the source of three equation numbers in Section 7.3 and explained the endpoint convention in the verification guide. The mathematical arguments and verification code are unchanged.

## Points to check together

1. **Section 2.** The right endpoint of the gap is a failure because the selection must be infinite. For repeats the scale depends on the distance to the lower endpoint and may be much larger than the index of the gap.
2. **Section 3.** Check the margins in the choice of prime, support of the two exceptional binary digits, propagation across a recorded zero, and elimination of other proper divisors near the prime multiple.
3. **Sections 4–5.** The trials agree through the scale used for the common prefix. Check which divisors survive, the arc length, and the cost of conditioning on a multiplier that shares primes with the original progression. The number of discarded intervals matters for the thinnest list, even after bounding their total length.
4. **Section 6.** Check the difference between forced and voluntary additions, preservation of the earlier choices and separation of any two infinite branches.
5. **Section 7.** In the proof of [the earlier paper](../../reciprocal-mass/paper/reciprocal-mass.tex), take $q=2^\ell-1$ before fixing the record prime power. Extract the two large samples before the last integrality comparison. For $D=T/\log T$ and $Z=T^7$ recheck (11)–(14), (16)–(20) there and the final mean error estimates. The total reciprocal sum controls the larger class of sifted exponents. The required sample size is $M\exp(-o(T))$.
6. **Section 8.** Check the uniform threshold for small targets and the distinction between a common list and the repeats used by one target. The lower bound uses density of all small dyadics.
7. **Section 9.** Verify the complementary remainders at both endpoints, divergence of the eligible positions before removing a forbidden set, and the asymptotic spacing on each parity subsequence.

The examples at $1/2$ leave open whether a first exception can always be postponed. No counterexample to Erdős problem 257 is claimed.
