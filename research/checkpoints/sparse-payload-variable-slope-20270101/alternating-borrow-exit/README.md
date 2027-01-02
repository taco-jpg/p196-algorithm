# Actual rank collapse one clock after the exceptional alternating-borrow exit

Provider: nested overlapping transfer paper commit d069976950c08636a453fc950173239664d9130e, under sparse-payload-variable-slope-20270101. This is a subsequent physical-clock rank fate, not an alias ceiling or a general Lychrel obstruction.

Let e=2r, Q=100^r, R=Q−1, S=R/99, X=Q/100, Y=Q/10000, and j=b−1 in [0,8]. The exceptional source uses A=10S+10j and its actual padded reverse is S+jX. Thus U=A+1−rev_e A=9S+1+10j−jX. The earlier provider proved the actual safe exit

   T=R[(10Q+1)(Q+U)−Q].

## Exact physical next-step blocks, r>=3

Expanding and normalizing gives the literal word

   T=10 | B | C | D

with three e-digit padded blocks
   B=10U−11 =90S−1+100j−10jX,
   C=Q−9U−1=18S−9−90j+9jX,
   D=Q−U=90S−10j+jX.

Indeed the polynomial identity is T=10Q³+B Q²+C Q+D. Each block has the following genuine base-100 digits, with unspecified tiles the indicated constant:

* B: baseline 90, top 90−10j, second-low 90+j, bottom 89.
* C: baseline 18, top 18+9j, second-low 18−j, bottom 9+10j.
* D: baseline 90, top 90+j, bottom 90−10j.

For r>=3 all modified positions in a block are distinct. Their stated digits lie in [0,99] for every j=0..8, so the literal block values and true width3e+2 follow without a numerical carry assumption. Actual padded two-digit reversal identities are
   R2(90−10j)=9−j, R2(90+j)=10j+9,
   R2(18+9j)=81−9j, R2(18−j)=81−10j,
   R2(9+10j)=90+j, R2(89)=98,
   R2(90)=9, R2(18)=81.

Therefore the e-digit padded block reversals are
   B*=9S+89X+10jY−j,
   C*=81S+(9+j)X−10jY−9j,
   D*=9S−jX+10j.
Their sum is exactly 99S+98X=R+98X.

Since the true top block is10 and the low D block ends in a literal0, reversing the entire original number (with leading zeros in the result discarded only numerically) gives
   V=reverse10(T)=100Q²D*+100Q C*+100B*+1.
The two-digit shift is essential. It follows that
   V=99+R[198+100((Q+1)D*+C*)].
In particular V≡99 modR, independently of j and of the congruence selecting the family's b. For the next actual state T1=T+V, because T is already a multiple of R, gcd(T1,R)=gcd(99,R)=99 exactly. Thus the retained even rank e>=6 is lost at this genuine next clock; the divisibility by99 is retained, and this statement does not exclude non-inherited new factors.

For future algebra the same identity expands to
   100 T1=(2000−110j)Q³+(8000+110099j)Q²+(800−98989j)Q−900−11000j.
This is a corollary of the physical block formulas, not an independently assumed candidate.

## Actual width and safety

The source T has endpoints1 and0, so its next step is flat: its raw exterior sum1 plus the possible inward carry is at most2. At true LSD position i=e the low source digit is C units9, and its reflected position 3e+1−e=2e+1 is B tens8 (the low B tile is89). Thus the actual raw pair sum is17. A flat reverse-add producing a palindrome cannot have any addition carry: subtract the symmetric original raw tape and symmetric output tape, so the binary carry correction would have to be symmetric, forcing its consecutive parity chains zero at the outer boundary. The sum17 contradicts absence of carries. Thus T1 is nonpalindromic, and the rank loss occurs on a genuine safe flat step, not via a terminal palindrome.

The r=2 (e=4) case has overlapping top and second-low modified tiles and is intentionally not covered. Its selected actual parameter b=9, j=8 gives the literal exception
   T=10188982899810,
   reverse10(T)=1899828988101,
   T1=12088811887911.
All three integers are multiples of9999; the original two T states are nonpalindromic. No further orbit or rank regeneration follows from the small exception.

## Verification and scope

Independent exact literal controls at r=3,j=7 (selected family) and r=10,j=0 (selected family) give V modR=99, nonpalindromic T1, and the actual displayed widths. The r=2 example gives V modR=0 exactly. The proof is the universal distinct-position base-100 calculation, not extrapolation from these controls.

The accompanying AlternatingBorrowExit.lean proves the local two-digit reversal/range table, symbolic cap relation/normalization and reversal-charge arithmetic, gcd99 from the exact balance, raw17, and the literal small exception. The global digit-word/original reversal adapter is the explicit paper proof here, not an imported original-decimal Lean theorem. Exact corrected draft blob fd4c9f017d67b10edc1b9d23397956b3a3b239e2. Initial strict session compiled the local tile/range/cap/reversal sum/reverse-reduction/gcd/raw/exception arithmetic but failed two polynomial tactics and strict lint; these were corrected in the detached draft before the executor reset. Final strict Lean and official checker replay pending; no accepted theorem receipt for the corrected draft yet.

This does not exclude later rank regain, changed nested factors or new rank mechanisms, and is not a finite Lychrel seed.
