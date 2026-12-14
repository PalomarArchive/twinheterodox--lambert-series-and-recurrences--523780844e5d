# Review of the combined manuscript

[Paper](../output/pdf/sparse-mersenne-shifts.pdf) · [LaTeX](../paper/sparse-mersenne-shifts.tex) · [Exact checks](../checks/README.md) · [Build record](../paper/build-record.json) · [Sources](../sources/README.md)

The independent AI audit of 14 December 2026 covered the **16-page draft**. The reviewer found no substantive error or gap. We reproduced the independent checks on that version, including the extended test of 16,000 fallback intervals and 4,056,500 decisions.

The **17-page revision** incorporates the reviewer's three proposed extensions. We checked the arguments locally and added finite tests for Sections 4 and 12. The revised proofs have yet to receive an independent audit. The proof of the spacing bound uses Bertrand’s postulate and the prime number theorem. The comparison with the literature is limited to the results in the [source notes](../sources/README.md). We have not established priority for the extensions.

## Shift size and spacing

- **Shift size.** In Section 2 the gap after exponent $n$ has leading term $(2/3)4^{-n}$. The first possible change gains $(b-1)4^{-n}/4$ to leading order. Under doubling, all later gains together are $O_B(16^{-n})$. The equality case $b=11/3$ needs the higher coefficients in Lemma 4.
- **Consecutive changes allowed.** For $3<b\le4$ a block of $k$ changes gives leading coefficient $(b-1)(1-4^{-k})/3$. Choose $k$ so that the coefficient is strictly between $2/3$ and 1. Once $n$ is large enough the block covers the gap at $n$ and leaves a positive remainder even after taking every ordinary term through $2n$. At $b=3$ the maximum tail leaves only $O(8^{-n})$ to spare for the target $\xi_n$.
- **Two versions of the decision rule.** The proof for $x\le R_3$ starts with the exact tail $U_n=R_n$. The finite rational algorithm uses $U_n=T_n$ and starts with at most $T_3$. At $r=U_n$ the rule omits the term. At $r=w_n$ it uses the change at $n+1$ to keep a positive remainder. Both versions give the ordinary block in Lemma 5. Section 6 returns to the exact tail for the endpoint error in a failed trial.
- **Quantifiers.** With shifts at most 3 the obstruction to a uniform sublinear count uses a rational target that varies with the cutoff. Under $a'\ge2a-1$ the logarithmic count in Theorem 1(ii) holds for one fixed target for each $s$. The endpoints of the nested intervals are rational. The proof leaves the rationality of their common point undecided.
- **The last position in a block.** Lemma 6 allows a change at $2s-1$. The remainder is at most the ordinary term there, so even the ordinary choice would prevent an infinite expansion. Under $a'\ge2a-2$ the term at $2s-2$ itself becomes available for a change. Lemma 7 explains how to proceed if this first attempt fails.

## Checks on the sublogarithmic bound

- **The alternative exponent.** At an exact hit the endpoint error is zero. The first failed trial's endpoint is also a valid ordinary prefix before the extra change. The second failure, if it occurred, would put the residue of the first two scaled terms in $(2.72,3.70)$. The case $t=N+1$ is separate. In the other cases the closest larger residue is $15/4$. The spacing checker encloses every allowed endpoint error at the sampled indices.
- **Uniform prime comparison.** The record size depends on $K$, with $K=\lfloor\sqrt{\log N}\rfloor$. The gap argument allows multipliers up to $2C$ with $C=20K$. The width of the intervals contributes at most $J/50$, and the extra margins cost $O(K^2)=o(J)$. The recorded zero breaks a possible run of carries of magnitude one. Spacing the trial exponents by three keeps the second changed term below $1/32$ in the final comparison.
- **Few runs.** The wait in the second continuation is the only part outside the standard blocks that can contain many ineligible ordinary terms. Its binary integer differs from the corresponding one in the first continuation by a bounded amount. At aligned multiples the second multiplier contributes $1/3$ in absolute value and all larger ones together contribute at most $2/7$. The factorial grid has spacing $N^{o(1)}$.
- **The last prime.** A separated cluster of sources contributes zero by the two empty intervals beside it. Retaining sources even when their coefficients cancel allows the descent to a changed position. Its error stays smaller than the separation at the final prime. A first power would contradict the full block and the small number of differences. An interfering higher power from a selection difference would trace to a composite multiplier. The remaining signed sum at the prime multiplier has a strictly dominant first term.
- **Iteration.** The choice of the absolute number of standard starts precedes all large-index thresholds. The resulting expansion works for all cutoffs, and its remainder remains strictly positive at every completed stage. The alternative for rational targets follows from reduced rational approximations with positive errors.

## Restoring denominators

These conclusions apply to rational targets represented using shifts 1 and 4. A finite number of replacements preserves rationality.

- **Spacing alone.** Proposition 12 assumes $s_{k+1}\ge2s_k-2$ for the infinite sequence of changes. We compare the common denominator $D_k$ with $4^{2s_k}$, which controls the tail regardless of the next permitted step. At $2s_k-2$ the shared factor $2^{s_k-2}-1$ gives a contraction for large $k$. At $2s_k-1$ the ratio is less than one. If this last rule persists, a fixed Mersenne factor recurs infinitely often. These estimates force irrationality.
- **Count alone.** Corollary 13 assumes $M(X)=o(\log X)$ and allows arbitrarily close changes. The ratio of the next exponent to the sum of all previous change exponents is unbounded. Along a suitable subsequence this controls even the product of all previous denominators and gives the Liouville approximation.

Neither conclusion settles Erdős problem 257.

## Exposition and reproduction

The introduction states the ordinary question independently of the abstract. The first page gives the three spacing rules. The second page explains why the size of the shift matters. The proof returns to the opening example of $1/15$ in Section 3 and to $1/2$ in Section 12.

The revision explains the grid of mesh $16\cdot4^{-t}$ before the residue bounds, derives the logarithmic gain immediately after Lemma 8 and compares the fifth and sixth multiples in Section 8. The obstruction $\xi_n$ in Proposition 3 is distinct from the fixed target $x_s$ in Theorem 1(ii).

All 17 pages were rendered and inspected. Two clean builds gave identical PDFs and verification archives. All six archive files matched their sources. Both extracted programs reproduced their recorded output. All 124 internal links resolve. The ten external links use HTTPS, and all links use colored text.
