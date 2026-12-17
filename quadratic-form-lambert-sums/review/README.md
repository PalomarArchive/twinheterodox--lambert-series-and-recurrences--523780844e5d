# Review guide

[Manuscript](../output/pdf/quadratic-form-lambert-sums.pdf) · [Source notes](../sources/README.md) · [Finite checks](../checks/README.md) · [Build record](../paper/build-record.json)

An independent audit of the 17 December 2026 draft covered all eight results, their exposition and the finite checks. The auditor reproduced the original PDF and verification archive. No result needed a change of statement.

The revised proof of Theorem 8 excludes primes dividing $2q_1\cdots q_r$ before applying Cox's criterion. For instance, 2 splits completely in the ring class field for $x^2+7y^2$ but the form does not represent 2. This finite exclusion leaves every density unchanged. The revised abstract states the density conclusion, and §6.1 incorporates the auditor's example $319=11\cdot29$. The [checker](../checks/README.md) now verifies the example for every index through six. The independent audit covered the preceding draft. There is no claim of Lean verification.

## Points covered by the audit

1. **Lemma 3.** The two signs serve different purposes. In the forward direction one must avoid a vector zero modulo the prime. In the reverse direction one must find such a vector before dividing. Check the case where the original vector is already zero modulo the prime and where the quotient is still divisible by it.
2. **Lemma 4.** Verify the use of the index of the quadratic order in the finite modulus and of all real places to give a generator of positive norm. Check the split case, the reduction of rank one by a unimodular change and the second coordinate when primitivity is required.
3. **Theorem 1 and Corollary 5.** In the earlier estimate the cutoff applies to $n$. The upper bound on exceptional positions must therefore allow $p^2n$ as large as $4Z^{C+2}$. The small exponent for counting changes is chosen after $C$ and $\delta$. A fixed nonzero coefficient repeats at enough distinct arguments to survive the changes.
4. **Corollary 6.** The positive definite classification concerns all represented integers. Both forms also represent zero. The statement makes no assertion about equality of representation counts.
5. **Theorem 7.** Check normalization by content, the separate split and inert prime for each competing form, exact first powers after the simultaneous congruences, and preservation of the exclusions when the coordinates are divided by their gcd.
6. **Theorem 8.** Verify the common splitting and inertness conditions. Each excluded quadratic field has a ramified odd prime unramified in the compositum of the required ring class fields and all the other excluded quadratic fields. A witness prime larger than the largest index isolates the least index.

The finite tests do not substitute for these arguments. The analytic estimate, class field theory, Chebotarev and the positive definite value-set classification are external mathematical inputs.
