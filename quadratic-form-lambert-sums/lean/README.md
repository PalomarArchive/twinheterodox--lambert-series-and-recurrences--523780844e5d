# Prime multipliers for integral binary quadratic forms

[Paper on Hexagon](https://hexagonmath.org/2612.03556v1) · [Statements](FormPrimesChallenge.lean) · [Proofs](FormPrimes.lean) · [Scope and credits](formalization.yaml)

Lemma 3 is proved as stated. For Q(x,y) = ax² + cxy + dy² and Δ = c² − 4ad, let p = u² − Δv² be a prime that does not divide 2Δ. Then Q represents n if and only if it represents pn. The equivalence includes primitive representations and, when u ≡ 1 and v ≡ 0 modulo m, any prescribed pair of residue classes.

## Verified results

- `FormPrimes.prime_invariance` — Both directions hold for every integer n, even when p divides n. The same pair of coordinates meets the residue and primitivity conditions. Lemma 3, Section 2.

## Proof

The maps are uI ± vT, where T sends (x,y) to (−cx − 2dy, 2ax + cy). Their product is pI. On a primitive input at least one image remains nonzero modulo p, since the two images add to 2u times the input and p does not divide 2u. Any common divisor of the chosen image divides p.

For the reverse direction, multiply each coordinate of one image by each coordinate of the other. Each of the four products is an integral linear combination of p and Q(x,y). If p divides Q(x,y), one entire image is divisible by p. Divide it by p. The opposite map takes the quotient back to the original pair, proving the residue and primitivity assertions without division modulo m.

## Scope

Modulus one gives unrestricted residues. A Boolean flag selects primitive pairs, defined by the absence of a common nonunit divisor. Nondivisibility by p forces Δ ≠ 0. The integer formulation also covers nonpositive n. The four product identities replace the argument with a line over the residue field. No additional hypotheses are used. The existence and density of common primes, rationality of Lambert sums, sparse changes, independence results and pattern counts are outside this formalization.

## Reproduce the checks

From this directory with the pinned Lean 4.36.0 and Mathlib dependencies, run

```sh
lake --wfail build FormPrimesSolution
sh compare.sh
```

The second command requires the Comparator and Lean export tools on the search path. The comparison uses the [target list](comparator.json). Only the separate Challenge uses statement placeholders. The proof was replayed independently with Lean, con-ron and nanoda. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Prepared with OpenAI Codex. The [metadata](formalization.yaml) distinguishes the paper preparation and audits from the subsequent Lean work.
