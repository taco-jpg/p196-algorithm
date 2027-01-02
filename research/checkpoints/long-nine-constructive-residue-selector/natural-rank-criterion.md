# Natural half-width repunit rank criterion across a long nine separator

Scope: exact necessary and sufficient divisibility condition for original next value, assuming the given long raw9 separator. No assertion about the existence of such a separator in an infinite trajectory, nor any all-time recurrence.

Let the ordinary folded raw sum word have length h and actual decimal width 2h or 2h+1. It is H 9^k S, with head H nonempty of length d, tail S of length e (possibly empty), d+k+e=h. All ordinary q are in [0,18]. For odd width the true doubled center is c in {0,2,...,18}. Put R=10^h. Use u_i=H_i-9 and s_j=S_j-9, both extended by zero outside their displayed ranges.

## Odd width

Put p=max(d-1,e), assume h>=2p+2. Define t_i=u_i+s_(e-i) for 1<=i<=p. Direct evaluation of the original reflected raw sums gives
  f(N) mod(R-1) = c+2u_0 + sum_(i=1)^p t_i(10^i+10^(h-i)).
Indeed the baseline all9 word of width 2h+1 has value 10^(2h+1)-1≡9, its center correction is c-9, and modulo R-1 the high reflected head deviation at outer index i is at 10^(h-i); the terminal deviations have exactly the opposite indexing.

Then R-1 divides the original next integer f(N) IFF
  c+2u_0=0  and  t_i=0 for every i.
This includes p=0: then |c+2u0|<=36<R-1.

Proof for p>=1: denote the displayed explicit signed value by X. Each t_i∈[-18,18], so
  |X| <=36+2(10^(p+1)-10)+2(R-10^(h-p)) < 2(R-1)
by h>=2p+2. If divisible, X=m(R-1) for m∈{-1,0,1}. Move the lower part to one side and factor 10^(h-p) out of the high part:
  [c+2u0+m+sum t_i10^i] + 10^(h-p)[sum t_i10^(p-i)-m10^p]=0.
The absolute value of the bracket on the left is at most 2*10^(p+1)+17<10^(h-p), so both brackets must be zero.

Signed zero-digit normalization of the high bracket is exact: since sum t_i10^(p-i)=m10^p, start k_(p+1)=0 and recursively divide t_i+k_(i+1) by10 from i=p down to1. At each stage the numerator is divisible by10 and lies in [-19,19], so k_i∈{-1,0,1}; t_i=10k_i-k_(i+1) and k1=m. The reversed weighted low sum is
  sum t_i10^i =100m+99 sum_(i=2)^p k_i10^(i-1).
Therefore the zero low bracket implies c+2u0+101m≡0 mod990. This constant is in [-119,137], and m=±1 cannot cancel because c+2u0∈[-18,36]. Hence m=0,c+2u0=0. The remaining signed sum of powers10 with coefficients in {-1,0,1} vanishes only if all coefficients vanish (reduce successively modulo10), giving t_i=0. The converse is immediate.

In particular q0<=9 because c=18-2q0>=0, and the only growth head is the special q0=9,c0.

## Even width

Put p=max(d,e)-1 and assume h>=2p+3. Define t_i=u_i+s_(e-1-i), 0<=i<=p. The all9 baseline is 0 mod R-1 and the exact residue is
  X=sum_(i=0)^p t_i(10^i+10^(h-1-i)).
Then R-1 divides f(N) IFF all t_i=0.

As above |X| <=2(10^(p+1)-1)+2(R-10^(h-1-p))<2(R-1), so X=m(R-1), m∈{-1,0,1}. The low bracket sum t_i10^i+m has magnitude<10^(h-1-p); splitting gives sum t_i10^(p-i)=m10^(p+1). Signed carry normalization t_i=10k_i-k_(i+1), k_(p+1)=0,k0=m, all k_i∈{-1,0,1}, gives low sum 10m+99 sum_(i=1)^p k_i10^(i-1). The zero low bracket forces 11m=0 mod99, hence m=0, then all k_i=0. Conversely all t_i=0 trivially suffices.

These equations involve only the actual raw sums and true center, so they hold for every numerical representative with the specified fold.

## One growth consequence and an obstruction

For an even anti-reflected ordinary word (q_i+q_(h-1-i)=18 for every i) with strict high first pair q0>=10, the actual clock is G and the old rank h is retained into the next odd anti-cap condition. To see the exact raw symmetry, use physical low/high carries l_i,h_i with l0=0,h_h=0 (the last q=18-q0 is strict low, true even center00). At the first strict high/low pair, l1+h_(h-1)=1. Induct through mirrored raw pairs using the identity that for q+q_mirror=18 and complementary incoming bits, the two outgoing comparisons >=10 are complementary. This gives l_(i+1)+h_(h-1-i)=1 and h_i+l_(h-i)=1. Define alpha_i=q_i-10l_(i+1)+h_i and beta_i=q_i-10h_i+l_(i+1). These alpha/beta are auxiliary carry-normalized terms, not individually the literal emitted digits; their sum alpha_i+beta_(i-1) equals the genuine new pair sum because the two intermediate carry terms cancel against the ordinary low and high emission formulas. Then alpha_i+beta_(h-1-i)=9, so ordinary interior G output q'_i=alpha_i+beta_(i-1) satisfies q'_i+q'_(h-i)=18 for 1<=i<h. The new q'_0=q0-9 and doubled center c'=2(18-q0)=18-2q'_0, exactly the odd anti condition (the factor R-1 is retained).

Now start odd anti-cap condition with q0=9,c0 and first inward ordinary q1 strict high, so actual special G. The last ordinary q_(h-1)=18-q1 is strict low. Same complementary carry induction on indices 1..h-1 after the first pair gives alpha_i+beta_(h-i)=9. Thus the G output even ordinary length h+1 satisfies q'_j+q'_(h+1-j)=18 for every 2<=j<=h-1. If the output acquired the NEXT natural rank 10^(h+1)-1 while retaining a sufficiently long contiguous q9 separator and the cap separation bound above, the even criterion would also give q'_j+q'_(h-j)=18. Comparing these equalities forces q'_1,...,q'_(h-1) constant. An interior q9 survives (a sufficiently long old q9 wire has complementary carries, hence its G interior remains9), so that constant is9. But direct head calculation gives q'_1=q1-10<=8: the source q0=9 emits high digit0 into this new pair, and q1 is strict high with incoming low0. Contradiction. This only excludes a ONE-G natural rank upgrade from this special anti-cap source; delayed or nonnatural rank transfer is not ruled out.
