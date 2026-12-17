# Sources and mathematical dependencies

The references below identify the versions and passages used in the 17 December 2026 draft. The comparison is targeted. It does not establish priority.

## The question and the analytic input

- Erdős and Graham, [*Old and new problems and results in combinatorial number theory*](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=58), printed p. 62, item (iii). The question concerns arbitrary infinite selections at base two. See also [Erdős Problem 257](https://www.erdosproblems.com/257).
- twinheterodox, [*Linear independence of Lambert sums over power classes*](https://hexagonmath.org/2612.03097v1), Theorem 3(i), read with the definition immediately above it. We use $r=2$ and the bound with a polynomial cutoff. We group several sets over one base before applying it. The proof of that estimate is external to this paper.
- The estimate builds on [Erdős's 1948 paper](https://www.renyi.hu/~p_erdos/1948-04.pdf), pp. 63–64, and [Ringer](https://hexagonmath.org/2612.01141v1), Appendix F.11.1. Section 5.1 of the power-classes paper describes how the comparison of divisor sums uses a shift at one prime.
- twinheterodox, [*Variation of the coefficients of a rational Lambert sum*](https://hexagonmath.org/2612.03007v1), Theorem 1(ii). For one nonempty selection, infinitely many primes preserve the indicator at $p^2n$ for all $n$. This already contradicts the variation conclusion for a nonnegative sequence. The signed theorem handles the cancellations in the present paper.

## Representation tests and special cases

- Edwin Jongsma, [December 2026 manuscript](https://github.com/dionyziuz/erdos257-palomar/blob/main/paper/main.pdf), version associated with [Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-16-000035&version=1). Theorem 1.3 and the discussion on p. 4 give the diagonal case and the restriction on the progression of primes. Lemma 3.1 gives multiplication and descent for $x^2+ky^2$. We adapt the sign choice to general forms, coordinate restrictions and primitive solutions. Section 3.1, pp. 8–9, also gives the classical representation of every prime congruent to 1 modulo 3 by $x^2+3y^2$, used in the four-form example. The Palomar entry concerns Jongsma's work.
- Duverney and Tachiya, [*Refinement of the Chowla–Erdős method and linear independence of certain Lambert series*](https://doi.org/10.1515/forum-2018-0299), [authors' version](https://danielduverney.fr/documents/theorie-des-nombres/DuverneyTachiya190522.pdf). Theorems 1.1–1.2 and Example 1.2 distinguish the earlier results for sums of two squares, including powers of the exponents and signed integer bases.
- Luca and Tachiya, [*Irrationality of Lambert series associated with a periodic sequence*](https://doi.org/10.1142/S1793042113501121), Theorem 1.1. We checked the statement in [the authors' later account](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/2014-14.pdf), Theorem A.
- Fouvry and Koymans, [*Binary quadratic forms with the same value set*](https://doi.org/10.1016/j.indag.2025.01.005), Theorem 1.1 and equation (1.2), also [arXiv version](https://arxiv.org/abs/2404.09575v2). We use their statement of the positive definite Delone–Watson classification. The historical attribution follows that source. We did not obtain full texts of the original Delone and Watson papers.

## Prime supply

- Cox, [*Primes of the Form $x^2+ny^2$*](https://www.math.utoronto.ca/~ila/Cox-Primes_of_the_form_x2%2Bny2.pdf#page=192), Wiley, 1989, Lemma 9.3 and Theorem 9.4. Complete splitting gives ordinary representation by a principal norm form even when its parameter has square factors.
- Sutherland, MIT 18.785 (Fall 2019), [Lecture 21](https://math.mit.edu/classes/18.785/2019fa/LectureNotes21.pdf), Definition 21.3, and [Lecture 22](https://math.mit.edu/classes/18.785/2019fa/LectureNotes22.pdf), opening description and §22.5. We use the existence of ray class fields and the kernel of the Artin map, including the signs at the real places.
- [Thorner and Zaman, p. 2](https://arxiv.org/pdf/1604.01750v2#page=2), states Chebotarev in the prime-counting form used here. We use the asymptotic for a fixed field. No effective bound for the least prime is required.
- Voight, [*Quadratic forms that represent almost the same primes*](https://jvoight.github.io/articles/quadforms-mcom-fixed-errata-071918.pdf), author-corrected text, Proposition 2.1(i). This supplies the unramified-prime property for ring class fields in Theorem 8.

## Related comparisons

The literature on simultaneous representation addresses a separate issue from rational relations among indicator sums. Examples consulted for context include [Mortenson](https://arxiv.org/abs/1208.1412v1) on simultaneous prime representations, [Donnay and coauthors](https://arxiv.org/abs/1708.04877v1) on common values of several forms, and [Kim and Oh](https://doi.org/10.4064/aa8443-6-2017) on equality of value sets in progressions. Those results are not premises of the proofs.
