# Exact checks for the fixed shifts

Use Python 3.9 or later with the standard library. Run this command from the paper directory or from the root of the extracted verification archive.

~~~sh
python3 checks/check.py
~~~

Run with assertions enabled. The program needs no network connection or external input files. Compare its output with [expected-output.txt](expected-output.txt). The file [check.py](check.py) contains the full calculation.

## What the program tests

| Function | Finite test |
| --- | --- |
| `small_slots` | Enclose $\beta$ by summing through 12 and bounding the remaining series. Check all eight choices for the half and two quarters in Lemma 3. For every 12-bit word test the repeated-digit inequality and the power bound for multipliers 2 through 9. |
| `carry` | Compare exact modular residues with geometric binary tails for both denominators at indices 3 through 36. Check the common half and the strict comparison's contribution from the last index. |
| `gaps` | Test 10,922 first failures with prescribed earlier choices and both possible shifts at each index from 3 through $n$, for $3\le n\le9$. Verify the overshoot, the reading modulo one and the strict lower bound at each position from $n$ to $2n-2$. |
| `plant` and `copies` | Form the two lists of Section 7 and compare them with direct divisor enumeration. Then check 2,048 selections shared across all 15 places, using a fixed random seed. |
| `block_crt` | Check 26,384 pairs of simultaneous congruences. For each $3\le d\le99$, $1\le\kappa\le16$, $0\le\kappa'\le16$, enumerate one cycle of the quotient modulo $d-1$. |
| `differences` | For all 104,976 ordered pairs of selections through index 6, check the signed coefficients of twice their difference in Lemma 8, the bound on their weighted absolute sum, and detection of changed terms by parity. |

## Constructing a failure

For $a=2^{-n}$, the test puts the remainder just before step $n$ at $a+5a^2/6$. It lies below $w_n$. Even the largest allowed tail after $n$ is at most

$$
a+\frac{2a^2}{3(1-a)} < a+\frac56 a^2\qquad(n\ge3).
$$

The bound comes from summing the first binary contributions and bounding the other contributions by $2\cdot4^{-d}/(1-a)$ at $d>n$. The test adds every subset of the earlier weights from index 3 through $n-1$. It checks that greedy selection recovers that subset before failing at $n$. The tests omit indices 1 and 2, whose terms exceed these targets.

## Two positions sharing one factor

Take $U=2{,}681{,}078{,}400$, $n=5U/28$, $t\in\{3,4,6,8,12\}$ and $1\le j\le3$. The same product $811\cdot275491$ occurs at $U/4+3$ with multiplier 3 and at $U/6+2$ with multiplier 2. The program enumerates divisors by trial division. It finds 66 changed indices and 50 indices to keep ordinary. Four changed indices are required at more than one place.

An earlier change at 17 contributes a half to every reading whenever it is selected, since $16\mid U/t$ for every $t$. After that subtraction, the program checks equality of the contributing **sets of indices** at each place for $3<d\le n$. This verifies the coefficient identity for every selection in that range. The subsequent 30,720 comparisons also exercise the subtraction on concrete selections.

This small block tests the divisibility argument. It does not implement the large factorial grid, establish the asymptotic sieve estimates or construct the infinite set of changes.

The accompanying Apache License 2.0 covers the project-owned verification files.
