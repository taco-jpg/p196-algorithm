# Pure plus-factor rank-gain obstruction at first quotient overlap

Let f(n)=n+rev10(n), with actual unpadded decimal reversal. For r>=1 put R=10^r, and let C have true width r with f(C)>=R, so U=f(C)=R+b, 0<=b<R. Consider n=(R+1)U, the actual result after reverse-add of the disjoint duplicated-block source (R+1)C. **For every integer j>=1, f(n) is not divisible by 10^(r+j)+1.** This only excludes same-sign plus-factor rank gain on the first step after first quotient overlap. Later contacts, different factor signs, or nonliteral same-next representatives are not generally excluded.

## Exact incoming constraints

U<2R by true width of C. If b=R-1, U is 1 followed by r nines, which cannot be a true G image: units 9 forces source outer sum 9, and overflow then forces high incoming carry 1, so the next leading digit is 0, not 9. Hence b+1<R.

Write k for the number of trailing nines of b, so 0<=k<r, and P=10^(r-k-1). If k>=1, the first k low digits 9 force all corresponding source pair sums 9 and all low outgoing carries 0. The initial high outgoing carry is 1. Each pair sum 9 then forces high incoming carry 1 and high emitted digit 0. Thus the first k high digits of b are zero, b<10P. This argument uses only actual decimal addition, up to and including the true center if the indicated intervals meet (in that case overlap of forced zeros and nines is impossible).

Let B=rev_r(b), padded to width r before reversal. Adding 1 to b changes its k trailing nines to zeros and increments the next digit, so rev_r(b+1)-B=Delta=11P-R.

## Exact residue equation and finite case split (no parameter search)

The actual numeral n has block expression 1|(b+1)|b, with the latter two blocks padded width r, because b+1<R. Therefore
[
 f(n)=R^2+(b+1)R+b+10RB+10(B+\Delta)+1.
]
Set D=10^j, M=DR+1. Multiplication by D^2 is invertible modulo M. Reducing gives
[
 D^2 f(n)\equiv D(D-1)(b+10B+1)+10D^2\Delta+1\pmod M.
]
If M divides f(n), the right-hand integer equals L M for some integer L. Modulo D, L=DT+1 for an integer T. Divide by D after cancelling 1:
[
 (D-1)(b+10B+1)+10D\Delta=(DT+1)R+T.
]
As 0<=b,B<R and -R<=Delta<=R/10, the left-hand side lies between -10DR and (12D-11)R. Consequently T is in [-10,11]: at T<=-11 the right-hand side is smaller than the lower bound, and at T>=12 it exceeds the upper bound. Modulo 9 we have D,R,P congruent 1, so Delta congruent 1 and T congruent 0, hence T in {-9,0,9}. The exact equation becomes
[
 (D-1)(b+10B+1)=(D(T+10)+1)R+T-110DP.\tag{*}
]

* T=-9: k=0 or 1 gives a negative right-hand side (D>=10). For k>=2, B>=9R/10 because b ends in 9, so the left is at least 9(D-1)R, whereas the right is at most (D+1)R-9. Contradiction.
* T=9: k>=1 gives right at least (17.9D+1)R+9, exceeding the upper bound 11(D-1)R. For k=0, (*) gives b+10B+1=8R+9(R+1)/(D-1). Integrality implies that the final quotient ends in 1 modulo 10, since D-1 is -1 modulo 10. Thus b has units 0, B<R/10, and the left is <2R, impossible.
* T=0, k=0: right is (1-D)R<0. For k>=1, rearrange (*) to
[
 b+10B+1-10R=110P (10^k-D)/(D-1).
]
The genuine high-zero constraint above gives b<10P, while 10B>=10R-100P because b ends in k nines. Therefore the left is strictly below 10P+1 and at least -100P+1.

  - j<k: the right exceeds 990P, impossible.
  - j=k: the equality b+10B=10R-1 means every overlapping digit sum b_i+b_(r-i) for 1<=i<r equals 9 (start at units 9, no carry can arise while the result digit is 9 and local raw sum is at most 18). In particular the genuine forced leading k zeros give b_(r-k)=0, while the exact trailing-nine count gives b_k<=8, contradiction. If the two outer forced blocks overlap, the incoming constraints themselves already contradict.
  - j=k+1: the right reduces to -99R/(D-1). Integrality and gcd(R,D-1)=1 require D-1|99. Since k>=1 and j>=2, the only possibility is D=100, k=1; the value is -100P, violating the lower bound.
  - j>=k+2: D>=100*10^k, so the right is strictly below -108P, again impossible.

This exhausts all possibilities and proves the claimed all-rank obstruction.

The companion checker enumerates only diagnostic small literal inputs (r=1..4; 5450 genuine first-growth quotient events, 32700 factor checks for j=1..6). It also verifies the actual high-zero carry constraint, exact reversal difference and modular reduction. The all-parameter proof is the argument above, not the finite checker.
