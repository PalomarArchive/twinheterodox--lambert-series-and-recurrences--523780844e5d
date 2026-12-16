# Review scope

On 16 December 2026 another AI model independently audited the mathematics and exposition of the 20-page draft. It reported no substantive error or gap in Theorems 1–3 or their corollaries. The reviewer reproduced every advertised finite check with separate code and reproduced the PDF from a clean build. The reviewer accepted the prime number theorem and relative hypergraph removal as external inputs and checked their applications. The review did not assess priority.

## Changes in the [21-page revision](../output/pdf/lambert-sum-variation.pdf)

- **Introduction.** A second example explains why Theorem 1 allows the shift to depend on the cutoff. The abstract gives the count on scales common to each color, and the example involving pairs of primes states the counting and support conventions.
- **Detecting a change.** Section 4 explains why the selected divisor count needs both a lower and an upper bound. Section 7 compares the two choices of box size.
- **Two qualifications.** Section 5.3 compares the rescaled lower cutoff directly with the lower endpoint of each dyadic interval. Section 6.2 uses an upper bound on the divisibility probability. Section 6.3 separates the losses in the count at the common cutoff.

The revision received targeted local checks, including the counts in the new example, a fresh build and a replay of the extracted archive. The independent audit covered the preceding draft.

## Proof points examined in the audit

- **Sampling, Section 3.** The last band of primes has a different truncation order. The relative error after omitting bands must be uniform in the arithmetic progressions. Beyond the sieve depth the extra factor in the divisor bound is absorbed by geometric decay.
- **Disjoint products, Section 4.** In the varying case all cutoff exponents are fixed before passing far enough along the subsequence. The upper bound for the enlarged products is needed at just one of those exponents. The smaller products must be available at arbitrarily small fixed powers.
- **Recovering bits, Section 4.3.** The unknown factors at the chosen depth have a bounded expected number of prime factors. The error probabilities are per row. The labels and the chosen list of early arrays must be fixed before the bits and the sample are drawn.
- **Fixed blocks, Section 5.3.** The estimate for a proper divisor of the free part uses a sieve with the first bands omitted. Its constants can depend on the blocks. If the whole free part occurs, a base determines the sampled integer up to boundedly many choices.
- **Parity, Section 6.** The powers for the noncoverable sets are chosen simultaneously. Multiples of exponents are used only in the unrestricted case. The refinement for a prescribed assignment can have its own intermediate scales.
- **Mixed differences, Sections 7–8.** The lag divides the step between prime labels. It imposes no further condition on the sample. The walk starts beyond the required threshold and its final multiplicative corner stays within the cutoff. The two interval counts distinguish proper divisors from the entire cofactor.
- **Prime labels, Section 9.** The argument needs a lower bound from the diagonal, the right normalization in relative hypergraph removal, independence of pairs of doubled forms away from the modulus, and control of the Euler products as the modulus varies.

See the [finite checks](../checks/README.md), [source notes](../sources/README.md) and [build record](../paper/build-record.json). The computations do not verify the infinite estimates or the external theorems. No formal proof is claimed.
