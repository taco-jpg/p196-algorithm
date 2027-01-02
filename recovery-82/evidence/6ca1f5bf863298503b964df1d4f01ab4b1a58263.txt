
# Actual unequal-time alternate GF ancestor of the pal binary outer contact

This is an exact additional coalescence into the arbitrary-payload N6 of pal-binary-payload.md. It adds a source one digit shorter than N6, but does NOT yet connect an unbounded family of different ranks.

Use X=10^k,k≥10,Q=100X,P=1000X,Y=100000X²,R=QY, and any k-digit palindromic binary W with endpoint ones and consecutive ones separated by at least nine positions. Factor form N(a,b,v)=(R−1)(aY−b+vQ) is exact in this geometry. Target

  n6=N(407X−2893,−2882X/10−407,83952W).

## First actual one-clock alternate source, all digit splits

Let d=k+3, X1=407X−2894=406X+(X−2894), X2=7118X/10−407. The exact padded reversal satisfies

  X2−R_d(X1)=110X−11=99 (10^(k+1)−1)/9.

Construct a raw length-d tape q in LSD-first order from digits e_i of X1 and carry word L0=L1=Ld=0, L2=...=L_(d−1)=1, by q_i=e_i−L_i+10 L_(i+1). This gives
  [6,10,10,16]·18^(k−4)·[15,9,3].
All entries are in0..18. Weighted radix-10 forward sum of q is X1; weighted reverse sum is X2, by the same carry telescope (or direct digits).

Choose any digit split q_i=A0_i+B_(d−1−i), with digits in0..9, fixing A0_0=6, A0_(d−1)=1. These endpoints give B leading0, units2. Then for their literal integers A0,b we have

  A0+R_d(b)=X1,   b+R_d(A0)=X2.

Set a=A0+1. For any c in {1058,1158,...,1958}, set v=−cW. The actual original positive source n_pre=N(a,b,v) maps in exactly one F clock to n6, for every such digit split.

Proof:
- True cap d=k+3 because A0 has leading1. Q<a<2Q, and b≤Q−8 since b ends2 and has leading0 in padded width d. Both are positive.
- In normalized 10n_pre, the signed middle coefficient is −bP−10a, so the same P-contact identity applies as in contact.md: internal remainder 2P−10a, high signed coefficient −b−2, with R_d(b+1)−R_d(b)=Q and Phi_d(a−Q)−Phi_d(a)=1. This corrects exactly to the original signed map.
- The actual low coefficient C0=10b+cWP lies in [Y,2Y), giving +1 outer carry. Normalized middle block M=Y−bP−10a has 0<M<M+1<Y, since b≤Q−8,10a<2P, and ends0. R_m(C0−Y)=R_m(C0)−.1 and R_m(M+1)=R_m(M)+Y/10 cancel in reversal just as in pal-binary-payload.md.
- The actual signed update is consequently a'=a+R_d(b)=X1+1=407X−2893, b'=b−Phi_d(a)=X2−10^d=−2882X/10−407. For the isolated palindrome payload R_d(cW)=rev(c)W with no block overlap. If c is the four-digit integer 1b58 then 10 rev(c)−c=83952 independent of b, giving v′=83952W.
- True width of n_pre is 6k+15; leading1, units2 ⇒ nonpalindromic. Target n6 has the same width and is nonpalindromic by its literal endpoint digits4 and3. All claims concern the original decimal operation, not a virtual cap transition.

## Second actual smaller-width ancestor, variable no-borrow splits

Select a particular allowed first source with
  a_t=137X−263, b_t=738X/10−38, v_t=−1458W.
Indeed a_t−1=137X−264 is the digit split of q obtained by taking b_t high-to-low digits padded [0,7,3,7]·9^(k−4)·[9,6,2].

Now d0=k+2, Q=10^d0, alpha=37X−263, hence
  a_t=Q+alpha,
  b_t+1=R_d0(alpha).

Choose ANY pair of d0-digit padded nonnegative integers a0,C obtained digitwise by selecting C's reflected digit in [0,9−alpha_digit] and setting a0_digit=alpha_digit+C_ref_digit. Then a0−R_d0(C)=alpha without borrow, and R_d0(a0)−C=R_d0(alpha). Restrict a0's leading digit to be different from6 (so any of3,4,5,7,8,9 is permitted). Set b0=−(C+1), and choose v0=dcoef·W with dcoef in {602,712,822,932}.

The actual n_pre2=N(a0,b0,v0) maps by one true G clock to n_pre=N(a_t,b_t,v_t), followed by its F clock to n6.

Proof: a0 and C+1 both lie in (0,Q) (the leading digit of alpha is3, so the reflected units of C≤6). Thus 10a0,10|b0|<P; v0<P. The actual scaled low block before normalization is −10(C+1)−v0P in (−Y,0), since v0≤932W≈93.2X<Q. The middle signed block after one borrow is (C+1)P−10a0−1 in (0,Y), so it sends no extra carry; the top normalized coefficient is a0P+v0 of true width r+d0. Hence the standard exact three-sign normalization now genuinely applies, with e0=1,e1=0,d0=k+2. Its formulas give

  a'=a0+Phi_d0(C+1)=a0+Q−R_d0(C)=a_t;
  b'=−(C+1)+R_d0(a0)=b_t;
  v'=v0−10R_d0(v0)=−1458W,

because 10rev(dcoef)−dcoef=1458 (all these are three-digit isolated blocks). Thus original n_pre2→n_pre literally. Its true width is 6k+14, one less than n_pre. If t is a0's leading digit, C's units=t−3, so n_pre2 has leading t and units 12−t. Excluding t=6 guarantees nonpalindromicity without any uniqueness assumption.

This adds a genuine shorter-width, nonuniform, safe unequal-time antecedent to the original six-clock contact component. In particular the original family n0 and n_pre2 have common numerical future n6 after 6 and 2 physical clocks respectively, and all intermediate rows are safe. But the rank R is still the same for both, and the component width remains bounded by these finite transformations at each fixed k. A repeatable bridge linking unbounded values of k or R is still needed.
