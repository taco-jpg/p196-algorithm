# Delayed rank loss including different-width coalescent aliases

Status: paper argument with exact 15-state signed carry closure, not kernel-verified. This supplements the README's same-width-only delay bound; no all-time recurrence.

Let short source n have L digits, long source v have L+1 digits, and F(n)=F(v), where F is ordinary reverse-add. Only adjacent lengths are possible, by monotonic width and maximum growth one. In the shared output, the shorter input overflows; the longer input does not. The leading output is 1, forcing the longer source's leading digit 1, units digit 0, and top incoming carry 0. Therefore the shared output ends 1, and the short outer digit-pair sum is 11.

Let q_i be the short symmetric raw pair sums (i=0..L-1) and P_i the long sums (i=0..L). Pad q_L=q_{-1}=0 for arithmetic only, not as source digits. The equality of ordinary numerical sums gives unique signed carries c_0=c_{L+1}=0,
    q_i-P_i=10 c_{i+1}-c_i,
with c_i in {-1,0,1}. This follows successively by reduction modulo 10; the numerator lies in [-19,19]. The outer values q_0=11, P_0=P_L=1 give c_1=c_L=1.

Process inward using state (q_{i-1},c_i,c_{L+1-i})=(a,l,h) and new carries (b,d)=(c_{i+1},c_{L-i}). Symmetry gives the exact transition
    P_i=a-10h+d,
    q_i=P_i+10b-l.
Retain only 0<=P_i,q_i<=18. Start state (11,1,1) after the outer pair; true center imposes extra constraints, so dropping them for closure cannot remove a physical transition.

The following 15-state superset is closed under all nine choices (b,d) in {-1,0,1}^2 and the displayed range tests:
    (0,-1,1) (0,0,0) (1,0,1)
    (7,-1,-1) (8,-1,0) (8,0,-1)
    (9,-1,1) (9,0,0) (9,1,-1)
    (10,0,1) (10,1,0) (11,1,1)
    (17,0,-1) (18,0,0) (18,1,-1)

Direct substitution shows (0,-1,1) has no outgoing transition. The only transition with old and new q both zero is (0,0,0)->(0,0,0), P_i=0. Hence P_i=0 whenever q_{i-1}=q_i=0 on the lower half. Symmetry extends to the upper half because q_{L-i}=q_{i-1}; the outer boundary already has q_0=11. If L is even, the remaining long center has P_{L/2}=a-10h+l; for a=0 the two states give 0 or -11, and only 0 is admissible. If L is odd, the final transition is subject to true center equality of the two new carries and even q; the transition implication is still valid. Thus
    supp(P) subset supp(q) union (supp(q)+1).

Conversely, all zero-labeled (P_i=0) edges in this closed state set are:
    (0,0,0)->(0,0,0),(10,1,0)
    (9,-1,1)->(1,0,1),(11,1,1)
    (10,0,1)->(0,0,0),(10,1,0)
    (11,1,1)->(9,1,-1).
Inspection shows that any three consecutive zero-labeled transitions have q_i=0 at their first transition. Therefore, on the short lower half away from its final two positions, q_i!=0 implies a nonzero P in [i,i+2]. Reflecting covers the upper half, with at most four excluded near-center positions. In particular supp(q) subset (supp(P)+[-2,1]) union a set of at most four center positions. This remains valid for small lengths by taking the center exceptions.

## Apply to the W light cone

Use the README's W, a=up, J_t true top exponent, P=[0,p] union [a,a+p]. The actual raw symmetric profile after t clocks is supported on the symmetric union A_t=P+[-t,t] union (J_t-P)+[-t,t] of four intervals each of length p+2t+1. Equal-width aliases have the same profile. For longer aliases, the support bound above extends each interval by at most one. For shorter aliases, it extends each interval by at most three and adds at most four center positions. Thus every same-next alias V, of any true width, has
    digitSum(V) <= 9*4*(p+2t+5) = 36(p+2t+5).
(The raw mass is twice the digit sum; every raw sum <=18.) Consequently, if 10^r-1 divides V for any r>=up, then
    8t >= (u-4)p-20.
This removes the different-width escape from the uniform bounded-delay obstruction. It does not exclude arbitrary variable delay, and it does not establish any infinite safe orbit. No need to enumerate large seeds or cap grids.
