# Physical radix-polynomial multi-pulse emission

**Analytic partial result, Python checked; no emitter or existence certificate.** Requested packet e8a4ccba6abbfbbaff4ec1bc12273ceaf6760034 inaccessible (422); concrete pulse below is the independently replayed +44-mass pulse in this directory, not the reported -37 pulse, though both are 8 mod9.

## Exact two-ended identity
Let q_i be mirrored sums from actual ends inward, eventual scalar s=6+6k, b=s-9k, k=0,1. Low and high carries satisfy L_0=0,H_0=g,L_(i+1)=floor((q_i+L_i)/10),H_i=floor((q_i+H_(i+1))/10). Low output u_i=q_i+L_i-10L_(i+1); high v_i=q_i+H_(i+1)-10H_i. F: q'_i=u_i+v_i; G: q'_0=u_0+1, q'_i=u_i+v_(i-1) for i>=1. Growth determined by H_0, q_0>0.
Put A=sum(q_i-s)x^i,B=sum(L_(i+1)-k)x^i,C=sum(H_i-k)x^i. Then U=A+(x-10)B-k, V=A+x^(-1)(C-(g-k))-10C. Next scalar 2b; actual leading 1 contributes 1-b on G. Hence
    A'=(1+x^g)A+(x-10)B+x^(g-1)(1-10x)C+D_g
    D_F=k(x^(-1)-1), D_G=-b.
At x=10, B vanishes; at x=1/10, C vanishes. These are exact separate radix carry charges.

Over T clocks M_t=1+x^g_t,W_t=product_(u>t) M_u,M=product M_t,D*=sum W_t D_t,B*=sum W_t B_t,C*=sum W_t x^(g_t-1) C_t. For a cap A_j emitting pulse P at d_j and returning to A_(j+1):
    R=A_(j+1)+x^d_j P-M A_j-D*=(x-10)B*+(1-10x)C*.
So B*(1/10)=-10R(1/10)/99 and C*(10)=-R(10)/99, with the same actual binary carry arrays. For T12 FFFGFFGFFFGG, M=256(1+x)^4, D*=-64x^4-296x^3-485x^2-267x+60+77/x. For r macros use M^r,D*(1+...+M^(r-1)).
In Z[x,x^-1], (x-10,1-10x)=(x-10,99) because 1-10x=-10(x-10)-99. Unrestricted Laurent decomposition iff R(10)=0 mod99; solutions differ by (-(1-10x)K,(x-10)K), by evaluation and cancellation. Thus unrestricted polynomial closure cannot yield actual carries.

## Phase-specific residues
M(10)=55,D*(10)=-3 mod99. After a macro A(10)=8 mod11, and thereafter each macro adds 33 mod99. A homogeneous drift+2 pulse satisfies P(10)=55P(10), so 11|P(10); mass 8 mod9 forces P(10)=44 mod99, unaffected by any translation. One emission in r macros changes cap by 33r-44 mod99. Fixed r visits exactly nine residue phases since gcd(3r-4,9)=1. Three intervals (11,11,12) require +22,+22,+55, returning mod99. Total j emissions require 33r-44j=0 mod99. Per-clock affine pairs (multiplier,constant) mod99:
(2,0),(4,9),(8,18),(88,96),(77,93),(55,96),(11,60),(22,30),(44,60),(88,30),(77,27),(55,96).

## Exact temporal-column inversion
For i>=1 write K_(t,i)=g_t q_(t,i-1)+L_(t,i)-10L_(t,i+1)+(1-g_t)(H_(t,i+1)-10H_(t,i))+g_t(H_(t,i)-10H_(t,i-1)).
Then q_(t+1,i)=(2-g_t)q_(t,i)+K_(t,i). Endpoint difference E_i gives
    (2^(#F)-1)q_(0,i)=E_i-sum_t 2^(#F strictly after t)K_(t,i).
This fixes the starting coefficient after adjacent carry masks and previous column are given, with exact divisibility by 2^(8r)-1. Recover all temporal coefficients, requiring q in [0,18], binary L,H, both output digits in [0,9], actual head gates at i=0 and scalar carry bits k at far cut. This is an exact finite feasibility system with no independent guess of every q, not a solved system.

## Finite certificate implies actual all-time existence
For each cyclic cap A_j, verify literal half-line carry evolution for 12r_j steps, actual H_0 and q_0>0, final cap A_(j+1) plus exactly P centered at d_j. Require scalar separation between the entire head-only evolving support and nearest old pulse throughout, and between returned cap and new pulse. Require d_(j-1)+2r_j-d_j>=22.
For independent P=[10,10,9,8,10,14,6,2,6,8,6,2,6,14,10,8,9,10,10], phase support spans relative to initial center:
(-9,9),(-10,10),(-10,10),(-10,10),(-10,11),(-10,11),(-10,11),(-9,11),(-9,11),(-9,11),(-9,11),(-7,10).
Shift +2 at macro end. When width reaches 22 (phases4,5,6), both boundary coefficients are 8,17,15 respectively, never9. Thus spacing>=22 permits exact arbitrary train gluing: scalar separators reset directional carries; when adjacent, non-nine boundary coefficients also reset outgoing bits independent of incoming bit, and output digit changes by precisely the incoming-bit difference without wrap. Both carry masks and output deviations superpose.
Choose a finite initial head and old pulse with large scalar gap to true center; start even digit length, reflect q and split each q into min(9,q) high and q-min(9,q) low. q_0>0 ensures canonical leading digit. Each G adds one digit and shifts axis 1/2. Each macro grows length by four and shifts both center and all old pulses by two; thus the initial center gap persists, with bounded intermediate variation. The odd-length center is an even scalar coefficient 6 or12. The scalar center resets both carries, matching physical finite digits. Inductively insert a new nearest pulse at each cap transition. The old pulse has at least one odd mirrored sum at every phase (counts 2,14,12,8,16,18,8,12,10,12,10,10), hence no palindrome. No ghost carry. **Missing: an actual finite cap list satisfying these conditions.**

## Independent pivot: exact edge gate
For rightmost non-scalar q_R=q, ell=L_R, lo=floor((q+ell)/10),h=floor((q+k)/10): F advances if lo!=k (new deviation lo-k); otherwise h=k and old deviation 2(q-s)+ell-k!=0. F never retreats. G new deviation at R+1=(lo-k)+(q+k mod10)-b, zero exactly for q=15 at scalar6 or q=3 at scalar12, either ell. Every other G advances. At stall R>=1 old edge cancels iff preceding high digit v_(R-1)=2b-u_R, equivalent to q_(R-1) mod10=6-ell (scalar6) or 3-ell (scalar12). Further retreat requires successive scalar equalities. At R=0 use true leading1. A front avoiding stalls outruns the drift-two pulse (four G advances per macro, no F retreat), so bounded-separation launch must use exact stall/retreat mechanisms.

## Verification
Exact Python checks: 300 literal decimal additions with odd/even centers; polynomial recurrence and both radix evaluations; all twelve pulse phases; mod99 constants; all legal right-edge q/low-port combinations; two-pulse superposition at gaps22,23,24,26. No Lean executable or original checker receipt. Serotine registration blocked by agent limit. No original definitions modified.
