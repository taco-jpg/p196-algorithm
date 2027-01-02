# A14 centered-stock role: exact same-future edge across consecutive natural ranks

Finite arithmetic bridge only; not an unbounded safe component or recurrence.

For m≥3,t≥0 define the folded raw S(m,t,a) as [a], 9^(m−2), [18−a], then centered18 stock of t full digits (floor(t/2) ordinary 18s and a true doubled center18 iff t odd). The actual width is L=2m+t. Set Q=10^(m−1), R=10^(m+t).
The common literal next of every numeral with this raw word is
    f(S)=(R−1)((a+1)Q+10−a).
Indeed the all9 full baseline contributes 10^L−1, center-stock excess contributes 10^m(10^t−1), and exterior deviations contribute (a−9)(1+10^(L−1)−10^(m−1)−10^(m+t)). Summing gives the formula. For a=10 the result is 11Q(R−1), pure sparse rank m+t, and both source and successor are nonpal: the hypothetical pal source would equal f/2=55·10^(m−2)(R−1) with units0, impossible for head raw10; successor leading1, units0. A literal representative of S(m,t,a) is (R−1)(D+1) with true m-digit D, whose signed digit differences versus its reversal are a−9 at head, 9−a at last, zero otherwise. For a=4,9,14 choose D respectively 1·10^(m−1)+6, 1·10^(m−1)+1, 6·10^(m−1)+1. Its decimal form D | comp_(m+t)(D) verifies the original raw/terminal and true width.

## Same-rank bulk roles for t≥1
For the disjoint factor cap C=D+1 with digits(D)<=(m+t), the exact next coefficient is F_c(C)=C+10^w−R_w(C−1), w=digits(C−1). This follows by literal decimal reversal of D | comp_(m+t)(D); no artificial clock.

a4: f(S)=(R−1)(5Q+6), with D=5Q+5 true m digits palindrome. Its raw is S(m,t,9); the first physical clock is F.

a9: since t≥1, f(S)=(R−1)(10Q+1), D=10Q has true m+1 digits, so the next raw is exactly S(m+1,t−1,10), and the actual first clock is G. Its next is 110Q(R−1).

a14: f(S)=(R−1)(15Q−4), D=15Q−5 true m+1 digits. For t≥1 this disjoint cap is valid. Compute R(D) directly from decimal digits 14, then 9^(m−2), then5: width m+1, reversed 5,9^(m−2),4,1, hence R(D)=60Q−59, and Φ(C)=100Q−R(D)=40Q+59. Thus next cap is 55Q+55. Its D'=55Q+54, reversal=45Q+55, and Φ=55Q−55, so next cap 110Q. This matches f²(S(m,t,9)) and f³(S(m,t,4)). The a14 intermediate raw heads are [5,4] and [10,9], with odd ordinary pair witnesses; other intermediates have the explicit S-fold odd9 or final units0. All steps safe.

## Consecutive rank edge at contact
For m≥4, let X=S(m,0,14), Y=S(m−1,2,14), both width2m. These may be chosen literally as
 X=(10^m−1)(6·10^(m−1)+2),
 Y=(10^(m+1)−1)(6·10^(m−2)+2).
Each has its indicated minus rank factor but NOT the other: gcd(10^m−1,10^(m+1)−1)=9, and the complementary factors divided by9 exceed the corresponding positive cap coefficients.

For X, ordinary first G has raw odd [5,4]9^(m−3)[14], doubled center8. (The final strict low4 emits 14 with pending9, center gets high digit4.) The next F has [10,9]9^(m−3)[8], doubled center18: terminal ordinary14 emits low4/high4 since center8+1=9 produces no high carry, and center9 doubles to18. Thus this is precisely S(m,1,10). All rows are nonpal by odd pair sums. Its next is
    f³(X)=11·10^(m−1)(10^(m+1)−1).
For Y, apply the t≥1 a14 bulk formula with m−1,t=2,Q'=10^(m−2),R'=10^(m+1): f³(Y)=110Q'(R'−1)=f³(X). The exact literal width paths both 2m,2m+1,2m+1,2m+2 (G,F,G).

Consequently X and Y have a genuine common safe component across consecutive rank divisibility, with same family parameters (m,0)↔(m−1,2). Neither edge endpoint has increasing width vs the other, so this isolated rank edge does not establish an unbounded safe component. No delayed role return is claimed.
