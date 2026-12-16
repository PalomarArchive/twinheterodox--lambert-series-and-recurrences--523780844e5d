# Review scope

[Paper](../output/pdf/lambert-sums-over-power-classes.pdf) · [Source notes](../sources/README.md) · [Exact checks](../checks/README.md) · [Build record](../paper/build-record.json)

Two independent AI reviews on 16 December 2026 examined the mathematics and exposition. Neither found a mathematical error or proof gap.

- **22-page draft.** The first review covered Theorems 1–3, Corollaries 4–6 and all six lemmas. It reproduced the nine finite checks independently and rebuilt the PDF. The reviewer proposed the two examples that led to Corollary 7.
- **24-page draft.** The second review covered Theorems 1–3, Corollaries 4–7 and Lemmas 8–13, including both parameter regimes of Theorem 3. It verified both directions of Corollary 7, reproduced all eleven checks independently, and rebuilt the PDF and verification archive byte for byte. The independent computations included 368,640 geometric coefficient comparisons for the changes at odd parts 1 and 3.

## Scope of the final edits

The second reviewer supplied the example of deleting powers of three at the end of §3.4 and checked its first 8,192 coefficients. We added it after the review, made the finite-odd-part step explicit and clarified the exceptional-prime bound in §1.2 and the negative-base convention in §3.3. The theorem statements and verification archive are unchanged. The edited text received local checks.

The example distinguishes two kinds of finiteness. The proof of Corollary 7(ii) shows that differences can occur at only finitely many levels if there is a dependence. Finitely many edited odd parts then give finitely many differences altogether. After deleting the powers of three, infinitely many odd parts contribute at the first level alone. The displayed relation follows by canceling successive terms.

## Key points for checking the estimates

The main quantitative issue is how much probability remains after prescribing a residue class and excluding unwanted divisors. The two estimates in Theorem 3 use different orders of limits. In the first, choose a large fixed $J$ and then let $Z$ grow. In the second, $J$ itself grows with $Z$. In particular, check the following steps together.

1. **Sections 4 and 8.** After deleting primes, the error for each character in the block sieve must be measured relative to the surviving proportion. Check the reduction to primitive characters, the cost of an additional deleted prime and the estimate at small conductors in each range.
2. **Sections 7 and 9.** Check that the modulus fitting the paired products is affordable before prescribing the other positions. At each assigned prime the congruence must admit a nonsingular solution avoiding the other positions. The lift must give the required exact valuation.
3. **Section 10.** After fixing one drawn prime, compare both its numerator and the full conditioning probability with the same survival factor. Check the weight for repeated prime factors and the uniformity in $J$ of the initial tail bound.
4. **Section 11.** Check the split at small, large and very large exceptional inputs. For the longer search, the estimate after deleting sieve primes dividing the modulus must still pay for every exceptional input and every short position.

## Algebraic and arithmetic checks

- **Sections 1–2.** Verify that a selected divisor sum survives arbitrary signs and that the neighboring congruences force enough powers of the base even for composite bases. This proof of the exact case can be read on its own.
- **Section 3.** Check the support remaining after sparse changes, the passage from a relation at several bases to an eventual convolution identity, and both directions of Corollary 6. The negative bases contribute only odd powers. This makes their multiplier constant in the variable recording powers of two.
- **Sections 5–6.** A record prime power need not be a prime. Check that the witnesses have disjoint large prime factors, that the exceptional contributions agree in both readings, and that the finite difference identity remains valid when the multiplier and the original argument share prime factors.

The paper uses the external results in the [reading guide](../sources/README.md). No formal verification is claimed.
