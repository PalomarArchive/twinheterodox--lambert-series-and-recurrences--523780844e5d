# Exact checks for the quadratic form examples

From the directory containing `checks/`, either in the paper directory or after extracting the verification ZIP, run

```sh
python3 checks/check.py
```

Use Python 3.9 or later with assertions enabled. The program uses only the standard library and requires no network access. Compare the output with [the recorded transcript](expected-output.txt). Every test uses integer arithmetic.

## Scope

- **Multiplication and descent, §2.** Evaluate the identities at every vector in $[-45,45]^2$ for the ten tuples in `CASES`. For each positive value at a primitive pair, at least one image must be primitive. For each positive value divisible by the specified prime, at least one choice of sign must permit division. All integral preimages are tested for the correct value, coordinates modulo the indicated modulus and, where applicable, primitivity. The tests include indefinite forms, nontrivial content, split discriminants, values divisible by $p^2$ and pairs zero modulo $p$.
- **Direct enumeration, §2.** For each of five positive definite forms and its specified prime, enumerate every pair representing each integer through $640p$, using $4aQ=(2ax+cy)^2+(4ad-c^2)y^2$. For each $1\le n\le640$ compare the tests at $n$ and $pn$ in every coordinate residue class, both unrestricted and primitive. The moduli are $1,1,3,2,2$. The count is $2\cdot640(1+1+9+4+4)=24{,}320$.
- **Rank one, §3.** For the four displayed prime and modulus pairs in `rank_one_checks`, test primitive vectors in $[-28,28]^2$ with nonzero first coordinate. Check multiplication for $6X^2$ and the repair of the second coordinate when the prime divides it. Also test division when the prime divides the first coordinate.
- **Changes to the sets, §4.** Use signed weights at indices $1,2,4,5$ and toggle membership at all powers of two through 12,000 in the two sets of the introduction. For the indicated sample of primes inert in both quadratic fields, compare $n$ with $p^2n$ through 12,000. Every discrepancy must meet a dilated exceptional set at one of the two arguments.
- **Value sets, §5 and §6.** Compare the two Delone–Watson forms and the relation between $x^2+y^2$ and $x^2+4y^2$ through 12,000. For $k=1,2,3$ find the first primitive witness, coprime to $6!$, up to 4,000 with an inert prime factor of exponent one against each competing form. At each of six indices check all competing contributions at that index and larger indices through six.
- **The fourth form, §6.1.** Verify the primitive representation $319=5^2+6\cdot7^2$ and the separate obstructions modulo 11 and 29. For $1\le j_0,j\le6$, check all 14 integral quotients $319j_0/j$, including the cases $j<j_0$. Each retains both prime factors exactly once and lies outside the value sets for $k=1,2,3$.
- **Patterns, §1 and §6.** Verify the four least exponents, primality and all eight patterns in (8). For each of those eight witnesses $p$ and each $j=1,\ldots,18$, check the coefficient at $jp$ among indices from $j$ through 18.

These checks illustrate the proof. They cannot establish asymptotic prime counts, the external Lambert estimate, or linear independence of the real numbers.

## License

The Apache License, Version 2.0 included at the root of the archive applies to the verification material. In the source repository the license is at the repository root.
