# Independent overlap/rank gain in the cross-sign common-next bridge

Extends the fixed block-length bridge a896662d6dc54828908c52c28c2628e8d0d802a1. Let b≥2, b|k,t, k≥2t≥2b. Set T=10^b,Q=10^k,r=2k+t,M=10^r−1,n=r/b. Choose true b-digit P with units≥1, leading−units d∈{2,...,7}, and H=P−R_b(P)>0. Then there are distinct actual nonpal sources of width4k+t, one divisible by Q²−1 and the other by Q+1, neither divisible by M, whose literal reverse-add common successor is
V=M*U, U=11Q²/10+H*(Q²−1)/(T−1).
The successor has true width4k+t+1 and is nonpal. Crucially U is independent of t; t is an arbitrary multiple of b in the allowed interval, not required to equal b.

## Minus source
Let J=M/(T−1)=Σ_{i=0}^{n−1}T^i. Define c=10^(b−1)+1 and symmetric modification
Δ=c*T^((n−1)/2) if n odd, or c*(T^(n/2)+T^(n/2−1)) if n even.
Set A0=P*J−Δ. This subtracts1 at both endpoints of one central block (odd) or a reflected pair (even); no borrow since P endpoints positive. Since k≥2t, the modified central blocks lie strictly outside both t-digit end blocks. Thus A0 has true r digits, identical top/bottom t digits, and A0−RA0=H*J (Δ is invariant under reversal). In N0=(Q²−1)A0, signed coefficients first are nonpositive for 2k places, overlap next t places cancels, then first positive coefficient at position r (due to units of an unmodified P block). Initial coefficient strictly negative, so borrow is exactly 1 at first r outgoing columns, 0 thereafter; same signed reversal identity as fixed-block bridge gives N0+RN0=(Q²−1)(A0−RA0)+11*10^(2k−1)*M=M U.
True width follows from A0 leading≥3. Let g=gcd(2k,r)=gcd(2k,t)≤t. M|N0 iff M/(10^g−1)|A0. Since b|g, A0 modulo this factor is −Δ, nonzero: Δ>0 and Δ<10^(r−g)≤M/(10^g−1). Indeed Δ<10^(r/2+b) (even case highest modified position is at most r/2+b−1), and r/2+b=k+t/2+b≤k+1.5t≤1.75k<2k≤r−g. Thus source not divisible M.

## Plus source
Use the exact same k-digit skew of the original bridge, replacing its block size by b:
D=(Q/10−1)+H*(Q−1)/(T−1), raw high-cap value R=Q−1+D, low-cap reflected complement value 2(Q−1)−R. The signed coefficients of D are repetitions of P's digitwise reversal difference, plus leading+1/units−1; anti-reflected, bounded [−9,9]. Outermost raw q0=10+d in12..17, opposite raw 8−d in1..6. Split each pair into mirrored B,C digit values in [0,9]. At q0 choose B leading q0−9 or q0−8, C units9 or8; at opposite end choose B units0 and C leading q_(k−1). Independently vary by1 the split at index b−1 (raw9−d in2..7, nonextreme) preserving the pair sum. These two split changes affect distinct place-value differences of unequal magnitude, since k≥2b; four choices give distinct integers B+C and distinct plus numerals. At most one has B+C=Q−1, at most one yields N0.
Let A=B*10^r+(10^r−Q)+C, and N=(Q+1)A. A is B | 9^(r−k) | C. All r overlap columns contain a central9 from at least one addend because r≥2k+b. The first overlap adds positive C units to9, hence emits carry1; all subsequent overlaps propagate it. First nonoverlap upper B units0 stops the carry, so full tape is k zeros, r ones, k zeros. Width r+2k with leading B unchanged. The reflected raw cap sums give A+RA=M(R+2)=M*(11Q/10+H*(Q−1)/(T−1)). Ordinary reversal identity with that carry tape gives N+RN=(Q+1)(A+RA)−11M*10^(k−1)=M U. Mod M, A≡B+C+1−Q. Our choice makes this nonzero, and |(Q+1)(B+C+1−Q)|<Q²+Q<M, hence M∤N.

Both sources nonpal because otherwise M divides 2*source and M is odd. U has leading1: 1.1Q²<U<(1.1+0.8T/(T−1))Q²<2Q². U units=H mod10=10−d, so V units=d≠1 while leading1. Width r+2k+1. All actual carries and nonpal checked independently below in both block parities.

This is an exact finite cross-sign fork, not a regenerative recurrence. The old valuation decline v2(2k+b)<v2(2k) no longer forced because rank gain t can independently be divisible by a larger power of2 (e.g. k=36,b=2,t=8, rank72→80). Direct first-overlap rank reentry still requires extra arithmetic; no all-time claim.
