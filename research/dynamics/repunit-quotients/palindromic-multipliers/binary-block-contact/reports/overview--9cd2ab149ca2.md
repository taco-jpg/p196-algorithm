# Binary-block scalar palindrome contact and periodic zero flush

Finite bridges only. No common-future rank cycle is established.

Let \(Q=10^4\), and let \(B=\sum_{i=0}^{d-1}b_iQ^i\) be a palindrome in binary base-\(Q\) blocks, \(b_0=b_{d-1}=1\), \(b_i\in\{0,1\}\). Define \(C=\sum_{i=0}^{d-2}b_ib_{i+1}Q^i\), the palindromic adjacent-pair mask. For \(N_0=1089B\), the actual clocks are
\[
1089B\to10890B\to20691B\to40293B\to79497B\to158994B-108900C
\to658845B-98118900C.
\]
The first four reversals are respectively \(9801B,9801B,19602B,39204B\). Indeed the width-four blocks of \(1089B\) reverse linearly. For the subsequent width-five coefficients the low block is \(890 b_i+b_{i-1}\), \(691 b_i+2b_{i-1}\), or \(293 b_i+4b_{i-1}\), with top digit respectively \(1,2,4\); its width-four reversal is \(980b_i+1000b_{i-1}\), \(1960b_i+2000b_{i-1}\), or \(3920b_i+4000b_{i-1}\). Reflecting the palindromic mask at the true width proves the claims, including the final cancellation from the top digit.

For the scalar palindrome coefficient 79497, the blocks are \(9497b_i+7b_{i-1}\), top digit 7. At the overlapping pair 11, block 9504 reverses to 4059, a deficit 10890 relative to the linear rule \(7949b_i+7000b_{i-1}\). Hence \(\operatorname{rev}(79497B)=79497B-108900C\). This row is safe exactly when \(C\ne0\).

The next row's normalized blocks are \(8994b_i-8900b_ib_{i+1}+15b_{i-1}-10b_{i-1}b_i\), with top 15. Their reversals are \(4998b_i-98b_ib_{i+1}+5100b_{i-1}-100b_{i-1}b_i\). Reflecting at the actual width yields reverse \(499851B-98010000C\), hence the last formula.

## Independent run blocks
If every one-run has length \(\ell\ge2\), each is followed/separated by at least one zero block (by definition of distinct runs). At the final row the run contribution is exactly
\[
K_\ell=658845 R_\ell(Q)-98118900R_{\ell-1}(Q)
=6490331100R_{\ell-1}(Q)+658845
\]
where \(R_s(Q)=1+\cdots+Q^{s-1}\). Since \(6490331100=649098(Q-1)+198\), the literal word is \(\mathtt{649098(0198)^{\ell-2}9945}\), width \(4\ell+2\). The block layout is palindromic and disjoint. This yields a genuine six-clock birth of independently sized period-four runs. For these masks all seven rows are nonpalindromic: first four by unequal scalar reversals, fifth by \(C>0\), sixth by leading 1 and units 4, seventh by leading 6 and units 5.

## Natural single-run width-return event
For \(\ell=j+2,j\ge4\), write a row as \(p\,b^{j+o}s\) with four-digit repeated word \(b\). The following table specifies exact actual rows, from \(K_\ell\) up to the first width exceeding \(K_{\ell+1}\):


0. `649098` | `0198` repeated (j) | `9945`
1. `11990` | `8712` repeated (j) | `880891`
2. `31799` | `6930` repeated (j) | `690802`
3. `52609` | `2970` repeated (j) | `390515`
4. `1041186` | `0495` repeated (j-1) | `049681140`
5. `1453055` | `4554` repeated (j-1) | `456492541`
6. `2906002` | `0000` repeated (j-1) | `001996082`
7. `5712993` | `0000` repeated (j-1) | `004002174`
8. `10424997` | `0000` repeated (j-1) | `007994349`
9. `104774967` | `0000` repeated (j-1) | `087936750`
10. `162414747` | `0000` repeated (j-1) | `857414151`
11. `313829505` | `0000` repeated (j-2) | `0001604828412`
12. `5286579111` | `0000` repeated (j-2) | `002110756725`
13. `10563149223` | `0000` repeated (j-2) | `003230513550`


Proof by exact coefficient comparison: put \(Z=Q^{j-2}\). A word \((p,b,o,s)\) has value
\[
\frac{((Q-1)p+b)Q^{o+2}10^{|s|}Z+(Q-1)s-b10^{|s|}}{Q-1}.
\]
Reverse by taking the reversed strings \((\operatorname{rev}(s),\operatorname{rev}(b),o,\operatorname{rev}(p))\), retaining the original padded widths; any leading zeros of the resulting reversal do not change its integer value. The checker verifies equality of both integer coefficients at every clock and that each row differs from its reversal for every \(Z\ge Q^2\), by coefficient sign/dominance. The displayed prefix and positive repetition counts give the true width for every \(j\ge4\).

At row 6 the entire periodic interior becomes zero. At the width of \(K_{\ell+1}\), rows 9–12 have outer raw sums \(1,2,5,10\), none equal to \(11\) of \(K_{\ell+1}\); no literal or folded equality at that width. The first wider row (13) also cannot have the same actual next value as the narrower \(K_{\ell+1}\): its next leading coefficient is 16094652453 (row 13 high coefficient 10563149223 plus the reversed padded low coefficient contribution 5531503230 at the same power of 10; the remaining lower terms do not reach that power for j≥4), whereas the narrower source's next prefix is 11990. This is a scoped natural +1-run-width return exclusion, not a general contact or component obstruction.
