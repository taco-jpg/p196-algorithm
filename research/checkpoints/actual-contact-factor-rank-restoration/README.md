# Actual contact restoration and subsequent rank migration
All k>=5, Q=10^k, r=2k+1, M=10Q²−1. Start N0=M U0, U0=Q²+9Q/10+1, the literal output of the earlier arbitrary-plus-to-minus-rank-leap checkpoint. Here R means ordinary decimal reversal, including dropping reversed leading zeros. Actual N_i=RAdd^i(N0).

For A of width w such that (10^r−1)A has width L=r+w, write shifted difference t_i=a_(i−r)−a_i with out-of-range a=0, and borrow b0=bL=0. Digits t_i−b_i+10 b_(i+1), b_(i+1)=1 if t_i−b_i<0. Reversing and summing gives N+R(N)=M(A−R(A))+99 sum_{i=1}^{L−1} b_i 10^(L−1−i). If borrow starts at column s and terminates at column s+r, this is M(A−R(A)+11·10^(w−1−s)). This uses exact physical width, not padded reversal.

Rows N_i=M U_i for 0≤i≤5:
i | U_i | R(U_i)
0 | Q²+0.9Q+1 | Q²+90Q+1
1 | 11Q²−89.1Q | 902Q−99
2 | 11Q²+108.9Q+99 | 99Q²+980.1Q+11
3 | 22Q²−871.2Q+88 | 88Q²+882.2Q−88
4 | 44Q²−1753.4Q+176 | 67.1Q²+664.29Q−66
5 | 86.9Q²−2417.69Q+242 | 24.2Q²+1328.58Q−132
All finite decimals exact. Obtain reversals by writing the coefficient in ordinary base-Q blocks of width k, reversing each block, and reversing order. U0 has w=r, all the others w=r+1. Borrow starts s=0 except U1 s=k−1. For U0/U1 the nonzero coefficient supports are separated by the shift r (for U1 the first lower nonzero is s=k−1, past its single nominal overlap); in U2/U3/U4 units9/8/6 exceed leading1/2/4, so the borrow terminates at s+r. U5 units2<leading8; at next column its tens4>0 terminates it at r+1. No later borrow (shifted part is then nonnegative). Thus applying the formula yields the listed rows and
N6=1727Q^4−37462.7Q³+3666.3Q²+3746.27Q−374.
Widths N0=4k+2,N1..N5=4k+3,N6=4k+4.

For k>=5, N6 starts 172 and ends 626. Change its low digits (units first) by (−3,+7,−1) and corresponding high digits by their negatives. New high prefix403, low suffix593; actual leading nonzero all digits valid. Exact difference 2310Q^4−33, so
A=403.7Q²−3746.27Q+407,
Nalias=N6+2310Q^4−33=M A.
The width is unchanged, true even center, all reflected digit sums unchanged, so Nalias+R(Nalias)=N6+R(N6) as actual integers. Neither is palindromic since first reflected pair sum7 is odd. Width of A is r+2; normalize A=403Q²+(0.7Q−3747)Q+(0.73Q+407), reverse to R(A)=704Q²+37352.7Q−3696. Borrow starts at0, clears at r (units7−second high0), restarts at r+1 (tens0−leading4), clears at r+2. Hence
N7=M(799.7Q²−41098.97Q+4103)+99Q²
=7997Q^4−410989.7Q³+40329.3Q²+41098.97Q−4103.
Width4k+4, nonpal: third pair sum17. N7 has exact literal smaller rank factor
N7=(10Q−1)(799.7Q³−41019Q²−68.97Q+4103).
This is an actual rank restoration at time6 by a same-fold alias, followed by a smaller-rank migration at time7, not renewal. For N0..N5 the unequal reflected digit witnesses (zero-based from the ends) are respectively i=0,0,1,k,1,1. The high/low pairs at these indices are (1,9),(1,0),(1,0),(2,1),(3,2),(6,5), respectively, from the ordinary base-Q normalized products. Thus every actual row is nonpal. The checker verifies all original integer additions, reversals, and witnesses for independent k.

For old rank r at N7, actual residue 99Q²=9·10^(r−1)+9 mod M. Endpoint digit pairs (low, high) at i0,1,2,r−1,r are (7,7),(9,9),(8,9),(9,0),(2,3), by base-Q normalization. Same-width reflected-sum aliases have low digit changes δ_i and opposite high updates; true leading nonzero. Reducing the difference mod M gives coefficients d_j=−d_(1−j mod r); d0=δ0+δr−δ1∈[−4,5], d2=δ2−δ_(r−1)∈[0,10]. All absolute coefficients <=27. If factor restored there are cyclic integer carries c_j with E_j+d_j+c_j=10c_(j+1), E0=E_(r−1)=9, all other E=0, c_r=c0. Indeed choose c0=(sum (E_j+d_j)10^j)/M, then recurse; divisibility ensures integers. Absolute carry <=3 follows from max inequality (|E+d|<=27). At j0, j1, these bounds force c1=1,d0=1,c2=c0=0. At j2 and r−1 they force d2=10,c3=c_(r−1)=1. For j3..r−2 apply anti reflection f(j)=r+1−j: adding two equations gives c_j+c_f=10(c_(j+1)+c_(f+1)). Since abs sum<=6, both vanish. Combining adjacent equations gives period2 c_(j+2)=c_j, with c3=1,c4=−1 (reflection j=3 gives c_f=c_(r−2)=−1 and last-neighbor symmetry gives c4=−1). But fixed center j=k+1 forces c_j=0, contradiction. Thus no same-width same-fold alias at N7 can restore the old rank. Also no rank r+1 factor alias: at width 2(r+1) a disjoint factor with coefficient width r+1 forces q_i+q_ref=18; actual q0+q_last=14+5=19. A longer coefficient can only be 10^(r+1) or 10^(r+1)+1, yielding q0=9 or18, not14. These exclusions are local to N7, and do not rule out later renewal or other ranks.


Independent root literal replay: PASS. Exact reviewed packet `238ebf2332f4543756084f2dd9476f387bac147b`.
