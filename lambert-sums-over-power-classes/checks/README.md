# Finite checks for Lambert sums over power classes

Run the following from the paper directory or from the top of the extracted verification archive. Use Python 3.9 or later with assertions enabled. The program needs only the standard library and reads no external data.

```sh
python3 checks/check.py
```

Compare the eleven lines with [expected-output.txt](expected-output.txt). The [program](check.py) uses integer arithmetic and rational polynomial division.

## What is checked

| Passage | Finite test |
| --- | --- |
| Sections 1–2 | Enumerate each power class from its representative for $1\le r\le5$ and exponents through 4096. Check uniqueness, removal of prime powers, and the two opening rows. |
| Section 3.3 | Check the first 8192 grouped coefficients of the displayed relation for squares. For every ordered pair of binary patterns of each length $2\le r\le6$, except two zero rows, compare Corollary 6 with an ordinary polynomial division test. |
| Sections 3.3–3.4 | Expand the relation for sums of two squares through degree 8192 in $1/b$. Check 368,640 coefficients after changing the membership of numbers with odd parts 1 and 3 for $1\le r\le5$. |
| Section 5 | Use the signed sequence $(-1)^n$ on residues $0,2,3$ modulo six and zero elsewhere through 1200. Check the isolated coefficient at each prime-power record and the two prescribed integers at all shifts $3\lvert s\rvert<P$. |
| Section 6 | Enumerate signed divisor sums in four prime coordinates for 36 central pairs. Compare the two contributions of eight errors dividing 36 at 12,600 paired positions. Check 288 finite differences including repeated primes, shared factors, and composite bases. |
| Section 9 | Check the example at seven. For $b=r=2$, $m=1$, $J=3$, $H=14$ and local residues $t=x=y=1$, assign distinct primes to the required positions. Lift the roots, combine the congruences and check the exact valuations and exclusions at 377 primes. |
| Sections 4 and 10 | Compare the Fourier coefficients of two block polynomials computed by residue patterns and by monomial expansion. Separately enumerate all 20,736 products of four draws and compare the joint counts with a recurrence fixing one draw. |

## How the tests differ from the proofs

For the sign of the base, the two rows of polynomials $A,B$ represent odd parts 1 and 3. Specializing the point mass at 3 to an integer $w$ gives $P=A+wB$. For $w=1,\ldots,r+3$ the program divides $2P(0)(1-z)(1-z^r)$ by $P(z)$ and compares simultaneous zero remainders with the pattern criterion. This tests 5,451 pairs, including 1,407 dependence cases. The fraction-field argument in the paper deals with all odd parts and arbitrary finite multipliers.

For the sums of two squares the program generates the set directly from pairs of squares, counting each positive sum once. It expands both base signs by geometric series.

For Corollary 7(ii), take $D$ supported at 1 and 3 with respective weights 1 and $-2$. This lets two different odd parts contribute at the same index. Use $C=(2(1-z)(1-z^r)-1)D$ as in the proof. For each $r$ the program tries all $2^{12}$ assignments of membership to $2^i$ and $3\cdot 2^i$ for $0\le i\le5$. Elsewhere it keeps the perfect $r$-th powers. For each assignment it checks the geometric coefficient of $(1/b)^{2^i 3^j}$ for $0\le i\le5$ and $0\le j\le2$. Only divisors inside this rectangle can contribute. Summing over the powers of two cancels the difference from the factor $1-z$. The predicted coefficient is then twice the sum over odd divisors of the convolution of $D$ with $g_i$, with $g_0=0$. This test concerns finite portions of the identity. Whether the membership differences eventually vanish is a separate assertion proved in the paper.

The congruence test checks 14 positions in each of six local rows per prime, for 31,668 comparisons. The two members of a pair agree locally. It does not attempt to construct a prime list at the asymptotic sizes of the proof.

The Fourier test uses blocks of three primes, $5,7,11$ and $13,17,19$. Each hit set is the unit residue 1. At a prime with nonprincipal character its sum is 1 on the hit set and $-1$ on the remaining units. This lets the test compare unnormalized coefficients exactly for every set of active primes after deleting zero, one or two primes. The truncation order is two to exercise the error terms. The numerical error margins of Lemma 8 require larger orders.

In the final test 1,157 ordered products lie in class 7 modulo 19, and 364 of these also survive six exclusions. Each first-slot count is checked before and after conditioning. The finite tests do not establish the asymptotic estimates, the cited input theorems, or irrationality.

## License

The project-owned code, transcript and documentation are licensed under the Apache License, Version 2.0. The extracted archive includes the full license in `LICENSE`. In the source repository the same license is at the repository root.
