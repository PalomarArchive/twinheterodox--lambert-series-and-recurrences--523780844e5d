# Exact checks for Reciprocal mass of rational Lambert sums

From the paper directory or the root of the extracted verification archive, run

~~~sh
python3 checks/check.py
~~~

Use Python 3.9 or later with assertions enabled. [The program](check.py) uses the standard library and takes no inputs. Compare its output with [the transcript](expected-output.txt). Each finite comparison uses integers or rational numbers.

## What is tested

| Function | Test | Scope |
| --- | --- | --- |
| `example` | Certify the block endpoints with rational bounds on the exponential. Check the counts, gaps and reciprocal masses. Compare sums over residue classes of prime ranks. | 39,100 members in blocks 3 through 12 and 2,520 prefix tests in §2.1 |
| `example` | Restrict $d$ to the powers of two in $A_0$. Check that $j_0\cdot4096\ne jd$ for every such $d$ and every $1\le j_0<j\le20$. | All 190 pairs of multipliers in §2.2 |
| `records` | For each centre from 2 through 220, identify the divisors lost on lowering the largest prime power by one factor. Test both signs of the marked coefficient. Compare the neighbouring entries for all first lifts. | 219 centres and 531,939 comparisons in §3.2 |
| `lifts` | Average the weighted count of eligible offsets over a full period of the free digits. Use four centres, four window lengths and every small factor from 1 through 150. | 2,400 averages in §4.1 |
| `deletion` | Count survivors modulo 225 or 385, including every subfamily of two lists of exclusions. Delete all tests involving a prime of the trial divisor. Compare the cost with the probability that those primes miss every early position. | 49,152 families, 360,448 additions and 278,528 deletions in §5.1 |
| `transfer` | Compare exact residue histograms against the product law and three finite progressions. Check the individual intersection errors and the total error from truncating inclusion–exclusion. | 741 intersection comparisons and 54 truncations in §6 |
| `dilations` | For every subset of the first six exponents, combine four sums with coefficients in $\{-1,0,1\}$ at powers of each base 2, 3 and 5. Compare with direct regrouping at the common base. | 15,552 identities in §2.2 |

For the powers of two in $A_0$, the largest eligible exponent below 4096 is 128, and $20\cdot128<4096$. The restriction matters. In the full set $A_0$, for example, $3\cdot4096=4\cdot3072$.

In `example`, the prime test uses every nonempty prefix of the primes through 1,000 and every rank modulus from 2 to 16. It checks the interlacing estimate on small lists. The paper uses Mertens' formula to estimate the full intervals.

In `deletion` each bit of an integer represents one residue. The two lists have 14 and 15 tests, so the number of families is $2^{14}+2^{15}$. This checks the cost of an extra condition even when the previous conditions involve many of the same primes.

The finite tests illustrate the component estimates. The uniform bounds and the conclusions about infinite sums are proved in the paper.

Project-owned verification material is available under the [Apache License, Version 2.0](https://www.apache.org/licenses/LICENSE-2.0). The repository and the verification archive each include the full text in the `LICENSE` file at the root.
