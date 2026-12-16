# Exact checks for Variation of the coefficients of a rational Lambert sum

From the paper directory or the root of the extracted archive, run

~~~sh
python3 checks/check.py
~~~

Use Python 3.10 or later with assertions enabled. The [checker](check.py) takes no inputs, uses only the standard library and prints a deterministic [transcript](expected-output.txt).

## Scope

| Section | Check | Inputs |
| --- | --- | --- |
| 1 | Count the selected integers and changes after each pair of runs. Bound the discrepancy from density one half at every prefix. | First 12 stages, through 180,228 |
| 1 | Restart the alternating runs at each new stage. Compare every decision with its translates by 1 and by $2j$ that stay within the cutoff. Check the bound on the number of changes and the discrepancy at the endpoints. | First four cutoffs $2^{j!}$, through 16,777,216 |
| 1 | Count disagreements in one complete period of alternating runs of length $j$. | All 2,016 pairs $1\le h<j\le64$ |
| 4 | Compare the actual small-prime gcd with its prescribed linear expression. Check exact valuations through depth 22. | $1\le a\le64$, primes through 43, two units, 200 depths |
| 4 | Verify that the contribution of a prime assigned at depth $l$ divides $(j-l)^2$ elsewhere. | Four primes, exponents 1 to 6, five choices of $l$, 500 depths |
| 5 | Compute all mixed unit differences in disjoint blocks and test divisibility of the integer sum when they vanish. | Two block choices for each of the binary four-dimensional and ternary two-dimensional arrays, 170,438 tests |
| 6 | Recover monomial supports from the parities of faces at zero. Reconstruct the table and test the strongest applicable covering inequality for each nonzero weight. | All 65,812 Boolean functions of one through four variables |
| 6 | Check cancellation of internal edges modulo two by comparing the full rectangle with nine unit rectangles. | All 65,536 tables on a four by four grid |
| 7 | Check the exact loss under reflection at the least admissible power of two and check injectivity at later depths. Compare three-digit concatenation with coordinatewise equality. | $K=1,\ldots,64$ through depth $2K+1$, then 30 rows at 64 depths |
| 8 | Compare two independently enumerated quotient divisor sums with the paired boxes. For each box with nonzero residue, find an internal mixed discrepancy and a step of length two where it changes. Verify both far corners divide the numerator. | Labels 101 and 103, four coefficient functions, five block choices, side lengths 2, 3 and 4, 3,024 boxes |
| 8 | Count entries going up and down separately and test the forced existence of an odd face in one direction. | All 65,536 ordered pairs of Boolean functions of three variables |
| 9 | Enumerate the supports of the doubled linear forms and check that every pair has distinct supports. | Three through seven vertex classes |

The tests concern finite identities and examples. They do not establish the asymptotic estimates, check the proof of the external removal lemma or decide whether an infinite rational selection exists.

The Apache License 2.0 covers the project-owned verification files. The full license is in `LICENSE` at the root of the extracted archive and at the repository root. The archive contains that license and the three files in this directory.
