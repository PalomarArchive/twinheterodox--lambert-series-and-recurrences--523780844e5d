# Exact checks for Mersenne subsums

Use Python 3.9 or later with assertions enabled. From the paper directory or the root of the extracted archive run

~~~sh
python3 -I checks/check.py
~~~

The output should match [expected-output.txt](expected-output.txt). The program uses integers and rational fractions. It requires no external packages, data files, randomness or network access.

## What the tests cover

| Calculation | Test |
| --- | --- |
| Opening and Section 2 | Check the starting terms for $1/2$, bound the tail in the arc estimate, and test the three choices for $n=8$, $k=10$ and $r=1027/2^{18}$. |
| Second failure | Choose $12\le N\le76$, each integer $k$ in the trial window and a later failure at $t=2N+1$. Construct the input backwards from a remainder of $w_t$ or $w_t-4^{-t}/3$. Check 1,150 trials, including repeats with $n$ much smaller than $N$. Compare 345 pairs of prescribed words within a row. The inputs to different trials here can differ. |
| One input per row | At $N=30{,}000$, check all 1,201 choices of $k$ in each of the three rows for a single initial remainder per row. The horizon is $t=60{,}001$. Only $k=37{,}200$ hits the gap in each row. |
| Divisor readings | For the 15,625 words of length six with entries from $-2$ through 2, sum the recurring digits at 6, 13 and 24 places. Compare the results including the exact tail with the rational sum of the weights. |
| Carries | Start with a nonzero carry of magnitude one or two, double at a recorded zero, then test every string of eight digits in $\{-1,0,1\}$. |
| Ten primes | Construct one integer by the Chinese remainder theorem. Check the valuations at the ten primes, the quotients in the two gaps, the three rows' contributions and the shortest covering arc. This tests the prescribed factors separately from avoiding other primes. |
| Sieve | For three blocks with hit counts from 0 through 9 and cutoff orders 2, 4 and 6, check the pointwise upper and lower bounds. Verify the rational majorants for the truncation and the weighted tail beyond 256. |
| Fixed shifts | For each shift $\ell=1,\ldots,8$, enumerate the binary words of length $\ell+4$. For the 510 matches among 8,160 words, check both endpoints of the whole interval of continuations against the $1/16$ bound in Section 7. This includes overlapping blocks. |
| Signed target $1$ | Among the 6,561 signed prefixes through index eight, check that only $(1,0,\ldots,0)$ passes the tail bound. The manuscript proves the assertion at all lengths. |
| Common list | Compare 712 lengths obtained by repeated squaring with the closed formula. |
| Signed changes | For $2\le d\le90$ and $d<i\le\lfloor3d/2\rfloor$, check the change in the prefix from the weights, cancelling the common infinite tail in $g_d-g_i$. Compare with the available later one whenever there is room for it. |

The 1,150 prescribed second-failure tests use integer enclosures at resolution $2^{-512}$. Rounding down each weight loses less than one unit. The tail after 512 costs less than two units. The comparison margin of $4\cdot512+4$ units covers two words with entries at most two and rounding of the prescribed offset. At $t$ the endpoint equality is imposed exactly by construction.

The 3,603 trials with fixed inputs reproduce a separate experiment suggested by the independent review. Put $m=(w_t+R_t)/2$ and $k_0=37{,}200$. For addition set $\varepsilon=m-(R_{k_0}-2^{-k_0})$, for subtraction set $\alpha$ to the same value, and for repetition set $\alpha=m+g_{k_0}$. In each row this centers the residual or deficit at $m$ when $k=k_0$. The program works in units of $4^{-t}/6$. The geometric series in Section 2 give

$$
\frac13\,4^{-k}< R_k-2^{-k}<\frac12\,4^{-k},\qquad
\frac23\,4^{-k}<g_k<4^{-k}\qquad(k\ge4).
$$

These bounds put the other 1,200 choices strictly outside the gap at $t$, with 600 on each side. In the addition row the deficit and remainder add to $w_t+R_t$. Interchanging them fixes the midpoint and exchanges the two strict exterior regions. It also exchanges the endpoints of the half-open failure interval $(R_t,w_t]$, neither of which occurs in this experiment. This experiment gives no asymptotic estimate.

The tests illustrate finite identities and inequalities. The asymptotic sieve, uniform existence of successful trials, infinite branches and applications of earlier theorems require the arguments in the manuscript.

The project-owned verification material is licensed under the Apache License, Version 2.0. The full license is in the extracted archive and at the repository root.
