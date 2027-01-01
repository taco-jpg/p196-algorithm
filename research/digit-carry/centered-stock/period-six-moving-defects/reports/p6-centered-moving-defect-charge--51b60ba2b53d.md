# Centered p6 charge obstruction and signed-nine growth collapse

Status: PAPER PROOF, not Lean-verified; decimal existence UNDECIDED. No changes to original definitions in lean/P196/Foundations/LychrelDigitSums.lean. The supplied #966 pin a01d37efb8ce55db89dbfe97a00923a901ad7b3d could not be fetched; this independent argument uses the stated half-turn complement and actual decimal carries. No cap enumeration or finite-orbit evidence is used.

## Physical reference

For length L, q_i=d_i+d_(L-1-i), T(x,b)=floor((x+b)/10), c_0=0, c_(i+1)=T(q_i,c_i), g=c_L. Actual outputs e_i=q_i+c_i-10c_(i+1) for i<L, and e_L=1 only on growth. Write F for g=0 and G for g=1.

Consider an actual orbit sharing at least four central noncentral folded pairs and the true center with a nonconstant bi-infinite reference Q satisfying Q_(i+3)=18-Q_i and Q_(L-1-i)=Q_i. Its unique periodic carry b resets at every non-9 and satisfies b_(i+3)=1-b_i; runs of 9 have length at most two. E_i=Q_i+b_i-10b_(i+1) obeys E_(i+3)=9-E_i. The reference on the actual next clock is Q'_i=E_i+E_(L+g-1-i). Agreement near the center uniquely determines this phase. In particular E_L is virtual, not the physical extra digit 1. All subsequent references are required nonconstant.

## A. Nonstationary charge is necessary

S=sum of actual digits, S*=sum(Q_i,0<=i<L)/2, D=S-S*, C=sum(c_i-b_i,1<=i<L). Direct subtraction of normalized digit sums gives
D'=2D-9C-b_0-10(g-b_L)+g(1-E_L).
Also S'=2S mod 9. D is the sum of folded head discrepancies, independent of choice of a wider head or stock alignment.

Even centered reference is [18-a,9,a,a,9,18-a] around the center, a!=9. With p=1[a>9], the exact F parameter is a'=2a+1-20p; G gives odd (r',s')=(2(a-9p),a+10-20p). This follows from the three center-near digits a+1,a,9 for a<9 or a-10,a-9,0 for a>9.

Odd centered reference has center r even, neighbor s, then 18-s and 18-r. Put p=1[r>9]; v=1[s>9] if s!=9, else v=1-p. Center digit E_m=r+v-10p. For s!=9 the neighbors are s+1-11v and s+p-10v; for s=9 they are 9-9v and 9-9p. Thus odd F gives r'=2(r+v-10p), s'=2s+1+p-21v (s!=9) or 9 (s=9); odd G gives a'=r+s-9(p+v) (s!=9) or r+10-20p (s=9).

For L mod6=0,1,2,3,4,5 the respective S* mod9 are 0,r/2,a,r/2+s,a,r/2, since every full period sums to 54. On G from length 2 mod6, D'=2D-(1-2p) mod9.

Theorem: D mod9 cannot be eventually constant. Suppose it is d. Every sufficiently large length occurs (positive reverse-add strictly increases, width increases by at most one). Growth from length 2 mod6 forces d=1 or -1. At a later length 0 mod6 an F forces d=2d, impossible, so G occurs, with a=d mod9. At length 1 mod6, odd F preserves d only if v-p=d mod9, and odd G with s!=9 only if s=d mod9. For d=1, the possible a=1,10 give (r,s)=(2,11),(2,0). The latter allows neither clock; the former allows only F to (6,2), which allows neither. For d=-1, a=8,17 give (16,18),(16,7), respectively; the former allows neither, the latter only F to (12,16), which allows neither. Contradiction. This covers changing head width, not merely fixed caps.

## B. Exact defect-front renewal

Fold noncentral pairs, m=floor(L/2), delta_i=q_i-Q_i, d=1+max{i:delta_i!=0} or zero if no defects. For d>0 write j=d-1. The stock hypothesis is m-d>=4. Define signed port differences alpha_i=c_i-b_i and beta_i=c_(L-i)-b_(L-i). The actual inward low/high carries satisfy l_(i+1)=T(q_i,l_i), r_i=T(q_i,r_(i+1)), with r_m=l_m for even length or r_m=T(q_m,l_m) for odd length. Hence beta_i=0 for i>=d; alpha resets within three matching columns.

Exact physical differences:
F: delta'_i=2delta_i+alpha_i+beta_(i+1)-10(alpha_(i+1)+beta_i).
G (i>=1): delta'_i=delta_i+delta_(i-1)+alpha_i+beta_i-10(alpha_(i+1)+beta_(i-1)).
On G use actual leading 1 at i=0 separately. If delta_i!=0, both outgoing differences alpha_(i+1), beta_i have its sign or zero; if |delta_i|>=10 both are forced nonzero, since both thresholds are crossed.

Flat retreat d'<d iff alpha_d=alpha_j=0 and delta_j=5 beta_j!=0. Indeed nonzero alpha_d gives nonzero output at d. Otherwise all inward columns match, and delta'_j=2delta_j+alpha_j-10beta_j, so parity forces alpha_j=0 for retreat. Conversely substitution suffices. The two actual-vs-reference incoming bits are then unchanged individually and opposite in the two directions; exactly one threshold crosses. Thus one raw value is 9 and the other 4 or 14. For nonconstant even F, Q_j must be 9, since a=4 or14 would give a'=9.

Growth transparency d'<=d iff Q_d!=9 and delta_j=9s, alpha_d=beta_j=s in {-1,1}. Proof: if alpha_d=0, vanishing delta'_d requires |delta_j|=10, forcing alpha_d!=0. If alpha_d!=0 and Q_d=9, delta'_(d+1) cannot vanish. Otherwise alpha_(d+1)=0, and cancellation at d requires delta_j+alpha_d=10beta_j. Sign consistency forces the asserted signed-nine conditions, and they suffice. At j>=1, delta'_j=delta_(j-1)+alpha_j-10beta_(j-1).

An infinite orbit maintaining stock must have infinitely many flat retreats or transparent growths: otherwise d increases at least once per G and never falls on F, but m gains only one per two G. If d=0 recurs infinitely, positive-to-zero transitions are exceptions unless it is eventually identically zero, excluded by A.

## C. Exact whole-suffix growth collapse

A source gauge column has delta_i=9sigma_i and alpha_(i+1)=beta_i=sigma_i in {-1,0,1}. For G, all target noncentral columns from interior cut k>=1 inward match iff every source column from k-1 inward is a gauge. Proof: start in the reset shared center stock. If column i is gauge and delta'_i=0, substitution gives delta_(i-1)+alpha_i=10beta_(i-1). For zero discrepancy both signed bits vanish. Otherwise the sign restriction forces magnitude 9 and both outgoing defects equal its sign (magnitude 10 would force nonzero alpha). Descend by induction. The reverse direction follows by substitution; the actual true center agrees by the stock assumption.

At any reference 9, its run is bracketed by opposite high/low values, so the two reference incoming bits are opposite. Nonzero gauge lift to 0 or18 cannot change both outgoing bits; zero gauge must transmit zero incoming defects, forcing adjacent gauges zero when included. Even phase has isolated 9s and every non-9 adjacent to one. Thus no G retreat when d>=2: if d'<d, the deepest defect would be a nonzero gauge strictly inside a gauge suffix containing its adjacent 9. For d=1,d'=0, growth transparency requires beta_0=1-b_L=+1, delta_0=9, Q_0<9,Q_1!=9, and alpha_1=1. The even phase forces Q_-1=9,Q_-2>9,b_0=1 and by reflection Q_L=9,E_L=9 since b_L=0. Physical outer discrepancy delta'_0=(1+e_0)-(E_0+E_L)=-b_0-E_L=-10, contradiction. Therefore no even-source G reduces d>0. Odd source with s=9 has isolated non-9 columns between pairs of 9, so every d>0 strictly increases on G. Only odd s!=9 phases admit arbitrarily long gauge-collapse suffixes: where Q avoids 0,9,18, every admissible lift by 0 or +/-9 automatically changes both outgoing carries by the same signed bit, independently of incoming bits.

## Remaining existence obligation

Construct a physically reachable head regenerating long signed-nine gauge suffixes at odd, no-9 growth phases, with the variable residue charge forced by A, enough net stock reserve, and all original-clock palindrome guards. No such regenerative rule or finite seed is supplied. This is a paper obstruction and exact renewal reduction, not a Lean endpoint or proof of existence. No Lean runtime was available, and private Serotine registration returned AGENT_LIMIT.