# Mixed independent peripheral-nine and central-strict stocks from actual Pal5 pulse source

Exact safe six-clock finite relay, no recurrence. For independent j,t≥0 define ordinary palindrome
A_(j,t)=(54)^(2j+1) 99 (4499)^t (45)^(2j+1),  N0=10 A_(j,t).
It has actual width l=8j+4t+7. For each j,t, the original literal reverse-add gives:
```
N0=(54)^(2j+1) 99 (4499)^t (45)^(2j+1) 0
N1=60 0^(4j) 493 (9493)^t 9^(4j) 95
N2=11 9^(4j+1) 8^(4t+3) 0^(4j+1) 1
N3=22 0^(4j) 8 7^(4t+3) 9^(4j) 12
N4=44 0^(4j) 6 5^(4t+3) 9^(4j) 34
N5=88 0^(4j) 2 1^(4t+3) 9^(4j) 78
N6=175 9^(4j) 3 2^(4t+2) 4 0^(4j) 66
```
True widths l,l,l+1,l+1,l+1,l+1,l+2, genuine calendar FGFFFG. Exact arithmetic proof via fixed scaled polynomial identities: X=10^(4j),Y=10^(4t), represent 9999 times word value as a polynomial in X,Y. Appending fixed word S of length d changes F to 10^d F +9999 value(S). Appending a four-digit word B repeated j changes F to X F+value(B)(X−1), and repeated t similarly using Y. Decimal reversal simply reverses segment order and each literal or repeated block; original leading zeros in reversed word are allowed and do not change numeric value. The checker verifies all six coefficient identities F(row)+F(reversed row)=F(next row) by exact integer bivariate dictionaries. No interpolation or assumed normalized carry. All listed words literal decimal digits and positive leading digit, so exact actual widths. Nonpal: row0 endpoints5/0; row1 endpoints6/5; row2 endpoints1/1 but second high1 vs low0; row3 second2 vs1; row4 second4 vs3; row5 second8 vs7; row6 endpoints1/6.

After four clocks, define ordinary palindrome
P_(j,t)=(8712)^j 8733 (7733)^t 78 (2178)^j.
It has length8j+4t+6; 100P same actual width l+1 as N4. Their complete raw folds are identically
[8,7] 9^(4j) [11] 10^(4t+2) [11] 9^(4j) [7,8].
This can be read directly from N4's mirrored literal digits and adjacent stride-two sum of P, or by exact scaled f polynomial equality followed by uniqueness of symmetric raw representation at a fixed width (outer coefficient difference divisible10, nonzero±10 dominates all lesser differences≤18; strip recursively). Alias 100P nonpal endpoints8,0. The two independently variable stocks are genuine Opp-nine/strict-ten arising from original carries, not independent selected clocks.

After the next two actual clocks FG, full raw N6 for j≥1 is
[7,13,5] 9^(4j−1) [13,5] 4^(4t+1) [5,13] 9^(4j−1) [5,13,7].
True odd center4 even. For j=0, raw N6 is [7,13,9,5]4^(4t+1)[5,9,13,7], samefold as 10Q with ordinary palindrome Q=763 2^(4t+2) 367. This is direct adjacency sum and includes true center. In particular t=0 gives the previously known peripheral-nine Pal8 (rank2) and a7 endpoint shapes; j=t=0 gives base P873378 and Pal7 76322367. With both variables, this adds an independent strict-ten/four interior stock to the existing nine-body role.

The dependency-free accompanying JS checks exact all-parameter symbolic row and rank2 samefold identities, plus 441 literal j,t0..20 packets: all six original safe clocks, true widths, full rank2 folds at age4 and literal a7 role at age6, plus rank1 Pal7 alias when j=0. These verified equalities can be used as undirected safe component edges; no connection across unbounded widths has yet been established, and no Lychrel conclusion.
