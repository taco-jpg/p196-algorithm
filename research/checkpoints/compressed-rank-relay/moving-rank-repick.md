# Moving outer-gap repicks of the binary/ternary derivative relay

For integers a,b≥8, write X=10^(a−2), R=10^b, H=10^(2a+b−1), Y=X(R−1), and N(A,B,C)=AH+B+CY.

**Physical reversal.** For s=digits(A), c=digits(C−1) (with digit width one at zero), suppose A>0, 0≤B<min(X,10^s), 0<C<R, C−1<10^(a+1), c≤s+3. The full-width decimal blocks of N are A | pad_(a+1)(C−1) | pad_b(R−C) | pad_(a−2)(B). Thus the actual width is 2a+b−1+s and
rev N = R_s(B)H + R_s(A) + 10^(s+3−c)(10^c−R_c(C−1))Y,
where R_j reverses a padded j-digit block. No fixed-width padding is used for the actual outer reversal.

The previously verified BinaryTernaryRelay source and its true successor sequence correspond to the rows
(A,B,C) = (99,0,110), (99,99,10010), (198,198,20009), (1089,1089,219989),
(10890,10890,1320869), (20691,20691,14518559).
The next row is (40293,40293,28937018). Every step is given by adding the reversal formula; all listed rows have unequal actual number and reversal, including the second row whose only inequality is the inner coefficient.

The new aliases are
Q4=N(10800,19890,11320870), Q5=N(20600,39691,24518560).
Their exact reversals have triples (9891,801,3197689) and (19693,602,4418458), respectively. Thus f(Q4)=N5, f(Q5)=N6. Both aliases and both shared successors are nonpalindromic (outer cap mismatch), full width 2a+b+4, three more digits than N0. This is an actual connected finite safe component edge, not a quotient-only width claim.

Pass from a to a+1 while keeping b unchanged: H→100H, X→10X. Consequently Q4=N_new(108,19890,1132087), Q5=N_new(206,39691,2451856). These exact repacks increase the nominal outer gap without depleting the inner b-rank. **The new triples are not asserted to satisfy the separated reversal law**: the new low cap has five digits, while the new top cap has three. There is no iterative return of this role yet.

Lean 4.19 source MovingRankRepick.lean uses BinaryTernaryRelay's exact actual_reverse/full/bounded block providers, checks all actual rows, and proves the two repacks. The standalone BigInt checker confirms the literal decimal formulas, widths, nonpalindromicity and shared next values. Neither is an all-time proof.