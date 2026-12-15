# Review scope

An independent AI audit of the 15-page draft dated 15 December 2026 found no gap in either theorem or Lemmas 3–7. It covered the proofs, source comparisons, exposition and finite examples, including all 10,922 first failures. The auditor supplied separate arithmetic code and the arguments for the two consequences now in Section 9.

The revised draft combines those arguments in Lemma 8. The author checked the revised proof, both corollaries and the stronger version allowing a new selection. The independent audit preceded these changes and did not cover the final text. The independent arithmetic tests reproduced the recorded output. The [exact checks](../checks/README.md) illustrate finite steps and the [build record](../paper/build-record.json) covers reproducibility.

## Points to check in the proofs

- **Almost every real.** Fix the set of changes before measuring the exceptional set. Check the measure of the tail subsums, the estimate $0<R_n-2^{-n}<4^{-n}$, and the sum of the bounds over all $m\ge M$. Finite selections contribute only countably many targets. The measure argument alone gives no conclusion for any specified rational.
- **First failure.** At $n\le y\le 2n-2$ all nonprimary copies of the appended term remain in the reading, even when the second copy is at $2n-1$. Their sum strictly exceeds the rescaled overshoot. This is needed when the fractional part vanishes after removing the common half contributions.
- **Lemma 3.** Complementation applies to every word below $n$ in the abstract comparison, including words assigned zero at nonintegral positions in the application. Equal-sized contributions from distinct pairs of indices remain distinct after doubling.
- **Lemma 4.** Fix the number of places before discarding a zero-density set of positions. The uniform tail bound then permits passage to limiting words. The descending induction uses that the nonzero eventual fractional parts of a rational are non-dyadic before any common half is subtracted.
- **Lemma 5.** Include both parities of the number of selected earlier changes. Choose the required precision before the grid size. Bound the places between the fixed precision and the increasing cutoff even when the latter exceeds the initial wait.
- **Lemma 6.** The exponent and constant in the mean divisor bound are absolute. The size of the fixed modulus affects how large the scale must be. The sieve excludes zero as well as the negative offsets.
- **Lemma 7.** Check earlier indices against later blocks, later indices against earlier blocks and each new block against itself. Both the changed and protected indices are kept out of all later lists. The count through a given exponent uses the last scale contributing to it.
- **Lemma 8.** A disagreement includes a change of denominator at a selected index. In the coefficient at $r$, the ordinary contribution is even and the changed contribution from $r+1$ belongs to $\{-1,0,1\}$. The signed combination has finite reciprocal norm, even for adjacent changes.
- **Corollary 9.** When $m'>m$, the odd factor $2^{m'-m}-1$ leaves the denominator of the difference divisible by four for large $m'$. A finite signed sum of allowed terms cannot have that denominator.
- **Corollary 10.** The logarithmic cap in Section 7.3 is essential to the inference that the constructed set has finite reciprocal sum. For a new selection $D'$, the disagreement set includes all of $D\cap E$, even if an index also belongs to the symmetric difference.

The comparison with earlier work is described in [Sources](../sources/README.md). The unrestricted question about an infinite rational subsum of the original weights is left open.
