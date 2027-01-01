# Moving anti-copy seams: exact signed transfer and recurrence constraints

Status: analytic partial result, not decimal Lychrel existence. No transparent-seam, stationary-interior, or fixed-calendar assumption. The intervening and trailing reservoirs can have arbitrary physical contents and varying lengths.

For canonical LSD-first decimal digits of length L, let q_i=d_i+d_(L-1-i) on the ordinary folded positions. With actual addition carry c, put l_i=c_i, h_i=c_(L-i), u_i=q_i+l_i-10*l_(i+1), v_i=q_i+h_(i+1)-10*h_i. Let g=h_0; F has g=0 and p_i=u_i+v_i; G has g=1 and p_0=u_0+1, p_i=u_i+v_(i-1) for i>=1. Actual center and carries are required throughout.

Assume a head block of length r>=1, and B at s>=r with q_(s+j)=18-q_j, all four ordinary carry ports complementary. At the next clock suppose a raw anti-copy of length r'>=1 starts at s'=s+d>=r'. For indefinite renewal, require physical complementary ports at the next clock too. All cells used must be ordinary positions. Source complement gives u_(s+j)=9-u_j, v_(s+j)=9-v_j, hence p_(s+j)=18-p_j (F for all j, G for j>=1). On G the old B head is p_s=18-p_0+E, E=v_(s-1)-8. The actual source cut has l_s=1,h_s=1-g. For G, E=0 iff q_(s-1)=18: v=8, h_s=0 implies q=8 or18, and l_s=1 excludes 8.

## Moving-cut identity

P=sum_{i<s}q_i, C=sum_{i<s}(l_(i+1)+h_i), P'=sum_{i<s'}p_i.

For 0<=d<=r:

    P'=2P-9(C+g)+18d-sum_{j=0}^{d-1}p_j.

For d=-a<0 with a<r' (old B head belongs to the new B):

    P'=2P-9(C+g)-18a+sum_{j=g}^{a+g-1}p_j.

Proof: the telescoped sum of u_i+v_i before s equals 2P-9C+l_0-l_s+h_s-h_0=2P-9C-2g. For F the new prefix at s is 2P-9C; for G it is 2P-9C-1-v_(s-1). If d>0, the added old B cells have sum 18d-sum_{j<d}p_j+gE. This cancels v_(s-1) in G. If d=0 the new complement forces E=0 on G. For d=-a, the removed cells have sum 18a-sum_{j<a}p_j, and p_s=18-p_a forces v_(s-1)=8+p_0-p_a on G. Consequently the head sum shifts one cell. This proves the signed law without prescribing the defect.

Modulo 9 let W=sum_{j<d}p_j for d>=0, W=-sum_{j=g}^{a+g-1}p_j for d=-a. Then P'=2P-W mod9. Any T-clock return with P increment M must satisfy

    M=(2^T-1)P_0-sum_{t=0}^{T-1}2^(T-1-t)W_t (mod9).

If T is divisible by 6 and M by 9, the weighted moving-head charge vanishes mod9. If its sole nonzero displacement is +1, the head at that translation must be divisible by 9. On G, with r>=2, this implies p_0=p_1=9, q_0=18, q_1 in {0,9}: p_0=u_0+1<=10 and positive, then u_0=8 and h_0=1 force q_0=18; p_1=9 forces u_1=1-h_1, with l_1=1, giving q_1=0 when h_1=0 or q_1=9 when h_1=1.

## Overlap rigidity and global necessity

For d>0, comparing the overlapping portions of the old and new B yields p_(j+d)=p_j for 0<=j<min(r',r-d). This includes G since the old index j+d is strictly positive. For d=-a, p_j=p_(j-a) for a+g<=j<min(r',r+a); on G the omitted old B head instead gives E=p_0-p_a.

Let R_s(q) be the number of consecutive 18s immediately before s. On every stationary clock, R_s(q)>=R_s(p)+g. If p has k>0 saturated suffix cells, their low outputs are 9. Starting at l_s=1 and working backward, q_i+l_i=19 forces q_i=18 and l_i=1. On G the first such output cannot be at index 0 (p_0<=10); its predecessor high output is 9, with incoming high carry 1 since q_i=18. Its outgoing low carry is 1, so q=8 is impossible and q=18 is forced. If k=0, stationarity on G forces E=0 and therefore q_(s-1)=18. This proves the inequality and gives at most s growth clocks per stationary interval regardless of the nontransparent reservoir.

An infinite sequence of these physical anti-copies must translate strictly right infinitely often: otherwise s is eventually nonincreasing and hence constant. Every positive literal orbit has infinitely many G clocks since it strictly increases and any bounded width admits finitely many integers. The stationary bound contradicts this. If positive displacements are bounded by D and r,r' tend to infinity, some fixed d in [1,D] occurs at infinitely many positive translations; overlap forces arbitrarily long d-periodic head prefixes. A uniformly nonperiodic growing head with bounded jumps is thus ruled out. This is not an obstruction to all periodic/stuttering heads, overlap-free jumps, separately moving reference blocks or unrelated dynamics.

## Validation and unresolved obligation

A local differential test generated 100,000 canonical decimal inputs with arbitrary finite intervening/trailing reservoirs and true even/odd centers. It retained 24,953 complementary-port sources and checked 18,940 eligible shifted raw anti-copies (14,028 F, 4,912 G), comparing the digit addition independently with literal integer reverse-and-add. All assertions passed. This finite check is not an existence proof. Lean 4.19.0 was unavailable in the local authoring environment, so companion Lean algebra has not been compiled.

Next target: exhibit an overlapping periodic head return with nonzero right translation, correct true-center width growth, nontransparent seam and mod-9 charge balance, then independently prove all-time nonpalindromicity. No such closed renewal was found here.
