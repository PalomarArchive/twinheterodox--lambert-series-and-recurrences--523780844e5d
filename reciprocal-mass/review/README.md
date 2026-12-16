# Review scope

The working arguments for the mass bound and the restriction on prime factors received internal cross-checks during the investigation. The [manuscript](../output/pdf/reciprocal-mass.pdf) combines them in one proof. It gives a direct comparison after deleting a set of primes, tightens the small-factor bound to $J^3$ and includes a block example with reciprocal mass of order $\log\log x$.

On 16 December 2026 another AI model independently reviewed the mathematics and exposition of the 13-page draft dated 15 December. It found no gap in either theorem, Corollary 3 or their applications. It reproduced the finite checks with separate code and reviewed the comparisons with the cited criteria.

The 16 December revision replaces the example in Section 2.1. The old blocks were separated by gaps large enough for a direct rational approximation argument. The reviewer proposed taking the multiples of $k$ in $[e^k,e^{k+1})$ and checked the mass, counting function, gaps and application of Theorem 2.

The final independent audit covered the mathematics and exposition of the revised 14-page draft on 16 December. It found no error or proof gap and reproduced the numerical checks and PDF. It specifically checked both additions below.

- Taking every $i$-th prime in $[\exp(\exp i),\exp(\exp(i+1)))$ preserves the counting asymptotic after the primes and their doubles are added. The doubles suffice to obstruct both earlier criteria even for a set consisting entirely of composites.
- Corollary 3 proves independence for every infinite subset of the enlarged example, including sets involving only finitely many distinct primes. In the latter case, the Chinese remainder theorem forces long runs of missing block indices. The first exponent after such a gap gives a coefficient that survives regrouping.

After the final audit we added the counting and reciprocal mass estimates for the composite example to the abstract, updated the review record and clarified the scope of the 4096 test. The proofs and the checker's arithmetic are unchanged. For the full set $A_0$, individual collisions such as $3\cdot4096=4\cdot3072$ can occur. Corollary 3 rules out cancellation at every sufficiently large exponent.

See the [finite tests](../checks/README.md) and [reproducible builds](../paper/build-record.json). No formal verification is claimed.

## Points checked

- **Theorems 1 and 2.** Failure of the uniform lower bound in Theorem 2 would give a sequence of cutoffs with $JR_*/T\to0$. Allow $J$ to vary. Keep the denominator of the rational sum and the marked prime power fixed before taking limits.
- **Sections 3 and 4.** The change at the record removes exactly one supported divisor at the centre. Check separation from the integers uniformly over good lifts. The estimate on the higher digits controls the sizes of the first $J$ entries and the mean number of compatible positions. Choose the lift before the endpoint in Lemma 4.
- **Lemma 4.** Check all four measures, including the two translated ones. The short intervals at the top of the sample compensate for shrinking the sieve cutoff at the other endpoint.
- **Lemmas 5 and 6.** Different positions can compete for one prime. After deleting that prime from all tests, the relaxed event is independent of its residue. Bound the cost of restoring all the deleted tests by requiring every deleted prime to miss the first $J$ positions.
- **Lemmas 7 and 8.** A fixed divisor leaves a shorter progression. Its step can share primes with the tests. Drop those primes before applying the uniform estimate for arbitrary events. Check the truncation error after summing over exact hit sets and dividing by the probability of survival.
- **Section 7.** The cost of the intermediate prime exclusions cancels in ratios. Above $M_0$ the proof instead pays the full cost and uses the estimate at the upper endpoint. For positions beyond $J$ check the geometric decay at base two.
- **Section 2.** For the block part of the example, only indices $k\le J^3$ can contribute to (4). The primes and doubles add $O(\log T)$ in mass. Check that both estimates persist for each fixed finite union of dilates. In the last step of Corollary 3, check both the least exponent with a prime outside the finite list and the first exponent after a gap.

See the [source notes](../sources/README.md) for the comparisons with earlier results. The unrestricted question for reciprocal Mersenne sums remains open in this work.
