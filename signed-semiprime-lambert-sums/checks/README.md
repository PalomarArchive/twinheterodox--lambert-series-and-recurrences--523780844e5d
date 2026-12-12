# Checking the signed Lambert sums

From this directory run the following commands with Python 3.9 or later. The programs use only the standard library. Keep assertions enabled.

~~~sh
python3 -I check_signed.py
python3 -I check_projections.py
python3 -I check_congruences.py
~~~

Compare the combined output in that order with [expected-output.txt](expected-output.txt).

## What each program checks

- [Signed coefficients](check_signed.py) checks the two classes modulo 20 in Corollary 3 for primes between 7 and 3,000. It tests the two divisions on every basis coefficient for six primes, every choice of distinct divisors and multiplicities zero through three on the other four primes. It also checks the cross-weight identity and the stopping rule of Lemma 4 for two sets of two vertices. Internal and vertex weights range from $-2$ to $2$. All four cross edges have one common nonzero weight in the same range.
- [Projections](check_projections.py) verifies the three-quarters bound on 975 digit images and all 12 projections of a two-place example with 1,681 rows. These tests adapt the projection checks from [the earlier prime-pair paper](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/main/arbitrary-prime-pair-subseries). The final test checks the choice between an early value and its half-integer translate using linear forms modulo 12.
- [Congruences](check_congruences.py) uses the two tails from Section 3.1 with one early depth and three retained depths. Two additional primes supply the two tests in Section 3.2. The program solves the simultaneous congruences for all choices of the two bits, the presence or absence of the common prime 3, and the exponents one or two on each of four marks. It checks all 12 retained positions in each of these 128 configurations.

The small examples check identities and the separation of the chosen positions. The proof of existence of sufficiently long prime progressions and the uniform moment estimate are mathematical inputs. No finite experiment establishes either.

Project-owned verification material is licensed under the Apache License, Version 2.0. The extracted archive includes the full license at its root.
