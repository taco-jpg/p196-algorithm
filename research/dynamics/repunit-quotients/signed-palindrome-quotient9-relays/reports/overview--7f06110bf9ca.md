# Exact dense signed-pal quotient9 mask: four actual safe clocks

Let L>=6, binary palindromic padded B=sum b_i 10^i, b_i in {0,1}, both outer digits0, every run length>=2, and at least one 1. Set b_i=0 outside 0..L−1; R=(10^L−1)/9; H=10^L; m0=R−2B>0, n0=9m0. Original f(n)=n+reverse(n). All four clocks are actual decimal, with n_t=9m_t:
m0=R−2B,
m1=2R−29B/10,
m2=11R−209B/10,
m3=110R−2189B/10,
m4=209R−14069B/10.
All are integer since outer zero run of B has at least2 digits.

Exact derivation (indices units-first):

1. Signed palindrome A_i=1−2b_i. In normalizing 9A, borrow out of i is b_i; n0 digits D_i=9A_i−b_(i−1)+10b_i. True width L, no top borrow because b last0. Reverse polynomial at10 gives 9m0+99(B/10) (the reflected borrow word has length L−1, not L). Hence m1=2m0+11B/10. Write its raw signed coeff p_i=2−3b_i+b_(i+1); normalize with borrow c_(i+1)=b_i(1−b_(i+1)), c0=cL=0. This gives interior positive runs 1,2...,3 and negative runs 0...,9, with first/last positive runs starting/ending2. Actual m1 width L lead/units2.

2. Actual 9m1 width L+1 (leading1). For any m of width L with 9m width L+1, lag-one subtraction 10m−m gives exactly reversed original product −9rev_L(m)+99W (W the reflected L-digit borrow word); no extra top-bit term. Here δ_i=m1_i−m1_(L−1−i)=(b_(i+1)−b_(i−1))(2−11b_i) by direct borrow substitution and palindrome B. The lag-one borrow out h_j of 9m1 rises when its low-to-high m1 digit rises, falls when it falls, propagates on equality; the just-displayed digit runs give reflected W_i=1−b_(i+1)+b_i(b_(i+1)−b_(i−1)) at all i including endpoints. Then δ_i+11W_i=11−9b_(i+1)−2b_(i−1). Evaluating proves m2=11R−209B/10. These are raw signed coefficients, not ordinary digits individually.

3. For m2 normalize uncarried p_i=11−9b_(i+1)−2b_(i−1), i0..L−1; extra position p_L=0. Since all runs>=2, addition carry out c_(i+1)=C_i=(1−b_(i−1))(1−b_i)(1−b_(i+1)); outer zero bits beyond row, c0=0,cL=1. Thus actual m2 width L+1, leading/units1. Interior positive runs normalize to [9,2] for length2 or [9,1,2...,3] for length>=3, negative runs [2,0...,9]; low outer positive run starts1, high outer positive run ends1/2 then the extra leading1. The value bounds below give true 9m2 width L+2. Lag-one borrow out at j<=L−1 is
h_j=1−b_j b_(j+1)−(1−b_j)(1−b_(j−1)) b_(j−2)
(check from these literal run rises/falls), and h_L=0 (top extra1 falls or ties). Reflect length L+1: W_i=b_i−D_(i−1)+C_i, where D_i=b_(i−1)b_i b_(i+1); use C_L=1,D outside0, and subtract1 at i0 (h_L=0). This simplification uses no isolated1: b_prev(b_i+b_prev2)=b_prev+D_prev. Thus W=B−10D+C+H−1, with C,D ordinary length-L mask integers. Reverse m2 normalization: rev(D_actual)=rev(p_padded)−99 C because reflected addition carry tape is pal C. The padded raw p polynomial has value 11R−9B/10−20B, reverse evaluated over width L+1 is 110R−902B. Hence m3=m2−rev(m2)+11W
=−99R+8811B/10+110C+11B−110D+11(H−1).
Since no isolated bits, C_i−D_i=1−b_(i−1)−b_(i+1) for all i; so C−D=R−10B−B/10. This gives m3=110R−2189B/10 as claimed.

4. m3 trails zero: n3/10=99S for S=R−2B+B/100 (B divisible100); signed digit coeff s_i=1−2b_i+b_(i+2), width L. Normalize (100−1)S. Lag-two raw subtraction at i=2..L−1 is 3b_i−2b_(i−2)−b_(i+2). Its sign at any transition is determined by b_i (preceding two bits opposite); elsewhere it is zero or consistent. At i0,1 it is negative, at i=L,L+1 it is 1. Thus borrow out at i0..L−1 is 1−b_i, then zero; actual 99S width L+2, with highest digit1. Its reflected borrow is W=10(R−B). Reverse over degree L+1 gives R(99S)=−99 rev_signed(S)+99W, where rev_signed(S)=R+98B (reflection of B/100 is100B). Since reverse(10·99S)=reverse(99S), m4=m3+11(W−rev_signed(S))=209R−14069B/10.

Safety and true widths: n0 leading/units9 but any negative run length>=2 gives digits1,0... whose reflected negative run last0 differs, so nonpal. n1 begins1 ends8, true width L+1 by 9m1 bounds (m1 width L, leading2). n2=11(H−1)−1881B/10 lies strictly between10H and12H by B<=R/100, hence width L+2 lead1 units9; nonpal. n3 trails0, nonpal; 99S starts1 as above, so actual width L+3. n4=209(H−1)−126621B/10. If initial zero run r>=3, B<=R/1000 yields leading2, units1. If r=2, B>=10^(L−3), <=R/100, producing first digits19; (B/10)%100=10 since b2=1, so last digits81, also nonpal. All inequalities apply L>=6. Therefore actual n0..n4 are all safe, with arbitrary ordered pal binary mask B under stated run guards.

Limitation: this affine mask is not an all-time recurrence. Even the naive separated padded cap extrapolation A'=A+Φ_d(A), C'=C+100 Φ_d(C) for n=A(H−1)−9C B/10 predicts m5=407R−28028B/10, but B=001100 gives actual m5=42138008 vs predicted42139097. Longer separated masks can retain that phase, whereas short runs exhibit exact local contact correction. No infinite mask regeneration or rank return claimed.