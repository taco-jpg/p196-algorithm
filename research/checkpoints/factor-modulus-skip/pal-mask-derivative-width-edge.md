# Palindromic payload derivative: unequal-age source-width edge and cap role

This exact finite safe-component bridge does not establish an unbounded component.

Set x=10. Let S be a padded palindromic binary word of length m-1, with j>=3 zero digits at each end, and all internal 1-runs and 0-gaps of length at least 4. S is nonzero. Thus every 1-run occupies i..i+h-1; the first begins at j, the last ends at m-2-j. Let p=m+1-j, H=x^p U_j where U_j=(x^j-1)/9. Define

~~~~
N1 = 55(x^m-1)+99(x-1)S.
N2 = 99H+1881 S.
N3 = 99H+19701 S-99.
N4 = 22x^(m+1)-121x^p+30393 S-11x^j-88.
~~~~

The literal original reverse-add steps are N1->N2->N3->N4. Widths m+2,m+3,m+3,m+3. For C in {121,132,...,198}, define

~~~~
Q = 10x^(m+1)-100+C(x-1)xS.
~~~~

Then Q has true width m+3, f(Q)=N3=f^2(N1). Thus N1 and Q are actual safe common-future vertices of different widths. For C=308 or319 define

~~~~
T = 20x^(m+1)-90+C(x-1)xS
T' = T-9x^j-2x^(m+2-j).
~~~~

T' has true width m+3 and f(T')=N4=f^2(Q). Both modifications are digitwise valid. All displayed source/target rows are nonpalindromic. Two-role cap progression, not recursive width growth.

## General derivative reversal calculation for these scopes

Let Z be a padded binary word of length M-1 with first and last nonzero positions sufficiently separated from ends, all 1-runs and 0-gaps at least4. Its LSD initial zero count is j_Z. Consider the signed pulse source T=A x^M-B0+C(x-1)Z, with a=digits(A), C units nonzero and c=digits(C)=digits(C-1), C<10^4, B0>0 with B0-1 width b0. All cases below have B0-1<10^j_Z and every run/gap >=c. The source expansion (x-1)Z gives -C x^i at the start of each 1-run i..i+h-1, and +C x^(i+h) at its end.

Physical normalization: low block x^j_Z-B0; first run block x^h-C-1 (the low borrow1 reaches it); each later run block x^h-C; immediately after each run, positive cap C-1 within the 0-gap; top cap A (last positive pulse clears borrow). These blocks are disjoint as declared. True source width M+a (top cap A nonzero).

Write Phi_c(C)=10^c-R_c(C-1). Generic reflected run contribution of its run block and positive cap combines to
(x^a- scaled reverse coefficient) times the reflected U_h, giving exactly 9 x^(a+1-c) Phi_c(C) R_(M-1)(Z) across all runs. Explicitly at run i..k-1 (k=i+h), the two powers yield
~~~~
(x^(M+a-i)-x^(M+a-k))
 -R_c(C-1) x^(M+a-i-c)+R_c(C-1) x^(M+a-k-c)
=Phi_c(C) x^(M+a-k-c)(x^h-1).
~~~~
The first-run exception subtracts [R_c(C)-R_c(C-1)]x^(M+a-j_Z-c), and the low block contributes x^a-scaled Phi(B0) times x^M minus x^(M+a-j_Z). Since C units nonzero, R_c(C)-R_c(C-1)=x^(c-1). Thus for these scopes
~~~~
f(T)=(A+x^(a-b0)Phi_(b0)(B0))x^M+R_a(A)-B0
 -11 x^(M+a-1-j_Z)
 +9[C Z+x^(a+1-c)Phi_c(C) R_(M-1)(Z)].
~~~~
Here R denotes padded reflection explicitly where the block size is declared; full reverse is unpadded because the source top cap is genuine.

For N1, A=B0=55, M=m, Z=S, a=b0=c=2, C99, Phi55=55, Phi99=11. Gives
110x^m-110x^(m-j)+9(99+110)S=99H+1881S=N2.

For Q, M=m+1, A10,B0=100,a=b0=2 (B0-1=99), Z=xS, j_Z=j+1, R_(M-1)(Z)=S. Phi_2(100)=1, R_2(10)=1. Thus f(Q)=11x^(m+1)-11x^p-99+9[10C+Phi_3(C)]S. For C-1=1(b+2)b, b=0..7, reflection gives 10C+Phi_3(C)=2189, so f(Q)=N3.

For T, M=m+1,A20,B0=90,a=b0=2, Z=xS. Phi_2(90)=2, R_2(20)=2. C=308/319 gives 10C+Phi_3(C)=3377 (C-1=307/318). Thus f(T)=22x^(m+1)-11x^p+30393S-88. Compared with N4 the difference is +11(x^j+x^(m+2-j)). At positions j and m+2-j (LSD index, true width m+3), T has digits9 and3: first is the low borrow stock since its first pulse starts j+1, second is the leading3 of C-1 at the final positive pulse. Hence the two decrements 9 and2 are legal, preserve true width, and reduce f(T) by the stated reciprocal pair. f(T')=N4.

## Physical N2/N3 reversals

The pal mask S has actual nonnegative digit blocks 9C U_h=C(x^h-1) for any positive C of width c<=4, disjoint because gaps>=4. For C209, each run reflects in its own width h+3 to Phi209*(x^h-1)=198*(x^h-1). At true enclosing width m+3, the reflected block start is one higher than reflected S run start, so padded reversed inner product is 17820 S (9*198*x). Outer cap 99H=11(x^j-1)x^p has block length j+2; reverse is 99(x^j-1). Inner upper leading digit2 overlaps outer low9 at p: 9+2=11 normalizes at p and carry1 into next digit8, no further carry. The normalization correction is -10x^p+x^(p+1); reflected correction -99x^j. True reverse N2=17820 S-99; hence N3.

N3 inner coefficient 19701=9*2189, each block length h+4, reflected inner term 9 Phi2189 S=10692 S. Its highest two digits are 2,1 (from 2188) at p+1,p; overlap outer cap 11(x^j-1) produces a carry at p and p+1 propagating through the high 9 stock to p+j. Correction -10x^p-9 sum_{i=1}^{j-1}x^(p+i)+x^(p+j); reflected correction -11x^(j+1)+110. Outer reflected base adds99(x^j-1). Low -99 borrows into first inner nonzero digit at j (its units1 becomes0), and fills low block x^j-99. Its reflected correction is R_j(x^j-99)x^(m+3-j)-x^(m+2-j)=11x^(m+1)-11x^(m+2-j). Total reverse N3=11x^(m+1)-110x^p+10692S-11x^j+11. Add N3 gives N4.

For final safety, also literal reverse N4=22x^(m+1)-121x^p+29403S-11x^j-88. To see it, inner 9*3377*S reflects to 9*3267*S=29403S. Remove its highest two digits 33 at p,p+1 (from 3376): reflected subtraction33x^j. High cap replaced by x^p(22x^j-88), reverse22x^j-88. Low cap -11x^j-88 borrows into initial inner digits23 at j,j+1, decreasing to11, and fills x^j-88; reflected correction 22x^(m+1)-121x^p. These are disjoint local modifications (j>=3, runs/gaps>=4). In particular N4-R(N4)=990 S>0. This also computes f(N4) if needed, but no claimed subsequent recurrence.

## Safety and width

N1's top55 gives m+2 digits by disjoint last positive pulse. N2 high outer block 11(x^j-1)x^p plus bounded pulse overlap gives m+3, leading1 and trailing j zeros. N3 keeps width m+3 (leading1, low units1); N4 keeps width m+3 (leading2). Q leading cap10 and T leading20 with last positive pulse both have m+3; modifying T interior pair cannot change it. Q trails two zeros (B0=100); T' trails at least one zero. N1 nonpal because N2-2N1=99S-110 x^(m-j)+110<0, using S< x^(m-j-1)/9. N2/Q/T' nonpal from trailing zero and nonzero head. N3 nonpal since N4-2N3=-99 x^p-9009S-11x^j+110<0. N4 nonpal by reverse calculation above.

This proof uses only actual decimal normalization, exact reversal and complete numeric identities. No asymptotic or infinite claim.