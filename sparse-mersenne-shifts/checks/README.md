# Exact checks for sparse changes of denominator in reciprocal Mersenne sums

From the directory containing `checks/`, run both commands. They work in the repository and in a clean extraction of the verification archive.

```sh
python3 -I checks/check_shifts.py
python3 -I checks/check_spacing.py
```

Use Python 3.9 or later with assertions enabled. Both programs use integers and exact fractions from the standard library. They need no data files or network access.

## Shift sizes and forced changes

Compare the output of [check_shifts.py](check_shifts.py) with [its recorded transcript](expected-output.txt).

| Part of the paper | Calculation |
| --- | --- |
| Sections 2–3 | Test the rational decision rule at five initial remainders for each exponent from 4 through 160. The cases include both decision boundaries and the target in Proposition 3. Check the estimates at shifts $11/3$ and $4$ through exponent 256. |
| Section 4 | Check the estimates for shifts 2 and 3 through exponent 256. For each $7\le n\le160$, verify that even the last forced change in the shift-3 block costs more than the available surplus to omit or replace with an ordinary term. |
| Section 4 | For each of six real shifts from $3073/1024$ to $4$, find the first $k$ with $c_k>2/3$. For $32\le n\le96$, bound the shortfall over the whole gap and compare it with the available tail through $2n$. This test uses strict surplus, so at $11/3$ it uses two changes. Lemma 4 shows how one suffices at equality. |
| Section 5 | Test the forcing inequalities for $5\le s\le256$. Starting with $2^{-767}$ and $1/(2^{767}-1)$, construct both endpoints of $J_7$ for $s=6$. Check the length, each forced choice and every decision through exponent 767. At the upper endpoint taking the next ordinary term would end the expansion. |
| Section 12.1 | Check the correction denominators for 1,792 sequences. Start at $3\le s_1\le9$ and take four steps, each with $s_{i+1}-2s_i$ in $\{-2,-1,0,1\}$. Test the recurring common factor twice for every odd $m$ from 3 through 31. |
| Section 12.2 | For 64 examples, use consecutive changes from 3 through an endpoint from 5 to 12. After a jump to $(d+2)S_k$, compare the full tail bound with $q_k^{-d}$ for $2\le d\le9$. The estimate $10\cdot4^{-t}$ for the tail starting at $t$ follows by summing $\delta_j<7\cdot4^{-j}$ for $j\ge t\ge3$. |
| Examples | For $1/15$ verify the change at 5 and the four ordinary terms that follow. For $1/2$ check the positive remainder and the absence of changes through exponent 256. |

## Spacing and the comparison of continuations

Compare the output of [check_spacing.py](check_spacing.py) with [its recorded transcript](expected-spacing.txt).

| Part of the paper | Calculation |
| --- | --- |
| Section 5 | Test both endpoints for $5\le s\le64$, including what happens if the last ordinary term of the block is changed. Follow four nested blocks for each of five starting exponents. |
| Section 6.1 | Check the standard block estimates at every failure index from 4 through 250. |
| Section 6.2 | For every even $N$ from 20 through 120 and for 128, 144, 192 and 256, test every $N<t\le 2N-4$. Check the residue bounds and the decisions after changing at $t$. |
| Section 8 | Check the two prime selection cases on 2,000 intervals of failure ratios, the separation of multiplier intervals and the growth of a carry after a recorded zero. |
| Sections 8–9 | Compare a truncated geometric expansion with the carry recurrence for all pairs of selection words on exponents 13 through 16, through binary position 60. Test all seven-multiplier sign patterns with nonzero second sign. |
| Section 11 | Check the distinct reduced fractions used to exclude competing primes for three sample ratios. |

### How one test covers an interval

In Lemma 7 let $d$ be the distance from a failed trial to the upper endpoint of the gap. The lower bound $R_t\ge 2^{-t}+4^{-t}/3$ gives a rational upper bound for $d$. For each of the 4,070 pairs $(N,t)$, the program exhibits a prefix and propagates an interval containing every possible remainder $\delta_N-\delta_t-d$. It rounds the endpoints outwards in units of $2^{-4t-16}$. At each step a single ordinary decision works throughout that interval.

The proofs for unbounded indices are in the paper. No finite expansion test decides whether an infinite ordinary subseries can have a rational sum.

## License

The project-owned verification material is distributed under the [Apache License, Version 2.0](https://www.apache.org/licenses/LICENSE-2.0). The archive includes its full text in `LICENSE`.
