# Coupled Opp9 transport, collision, and true-width stock obstruction

2027-01-01, independent #962 interior-interface lane. Paper proof and executable local arithmetic/regression only; Lean 4.19 executable unavailable, no kernel acceptance, no existence theorem. The #962 issue fetch returned 404; starting point is the supplied handoff and main's original Lychrel196.step definitions.

Let q_i=d_i+d_(L-1-i) for the actual width L, c_0=0, c_(i+1)=floor((q_i+c_i)/10). Put a_i=c_i,b_i=c_(L-i). On genuine internal output pairs, F (no growth) and G (growth) respectively give
F: Q_i=2q_i+a_i+b_(i+1)-10(a_(i+1)+b_i).
G: Q_i=q_i+q_(i-1)+a_i+b_i-10(a_(i+1)+b_(i-1)).
The outside G pair is 1+q_0-10a_1. Use the true center: the physical pair count increases by epsilon=floor((L+1)/2)-floor(L/2), alternating 0/1 per G.

An active maximal internal 9 run [l,r] has a=s,b=1-s throughout. Its left and right non9 neighbors have signs s and 1-s (sign(p)=1[p>=10]). G retains precisely [l+1,r] from that run, and adjacent new edge pairs are p_left+10-20s and p_right+10-20(1-s), both non9 of reversed sign. The inherited run is active with opposite orientation. Any genuine q=9 pair guarantees nonpalindromicity.

## Double absorption forces a bridge

A non9 F pair becomes 9 only when p=4+10t and its two incoming carries sum to one, by 2p+a+b-20t=9. To absorb two successive non9 cells at an active reservoir edge, the first two must both be 4 or both 14: the inner incoming carry of the first is 1-t, hence the outer incoming carry is t, the sign of the second.

Suppose F following G absorbs two non9 cells on the left of the inherited run. The original G neighbor p=q_(l-1) has sign s. Its new edge p+10-20s must be 4+10(1-s), so p=4+10s. The next outward G pair is 4+a+e, where q=q_(l-2), a=a_(l-1), b=b_(l-2), e=q+s-10b, all carries bits and e a digit. Double absorption forces 4+a+e=14-10s. For s=0 it forces a=1,e=9,q=9,b=0; for s=1 it forces a=0,e=0,q=9,b=1. Thus q=9 and a=1-s,b=s: another active reservoir separated by precisely a single 4/14 bridge. The right edge follows by interchanging the two carry directions. If the other run has length >=2, it survives G and the F connection merges the two intervals (or their union is inactive). An already-9 second outside cell is also a connection to an existing interval, not free independent extension. Length-one reservoir disappearance/regeneration is not excluded.

## Global ledger

For fixed k internal active reservoirs surviving each true GF, length >=2 before each G, with no merging/disappearance/rebirth, post-G F extensions u_j,v_j are bits. Exact genuine coordinates satisfy
l'_j=l_j+1-u_j, r'_j=r_j+v_j, R'_j=R_j+u_j+v_j-1.
With exterior w_0=l_1, intermediate w_j=l_(j+1)-r_j-1 and center w_k=floor(L/2)-1-r_k:
w'_0=w_0+1-u_1; w'_j=w_j+1-u_(j+1)-v_j; w'_k=w_k+epsilon-v_k.
Both boundaries are nondecreasing. Bounded exterior implies u_1=1 eventually always. Bounded defect wall widths imply equal mean drift of their two flanks; admissible mean drifts are ordered between 0 and 1/2 because the actual center moves at mean 1/2 pair per G. No persistent speed-1 wall can be embedded in any finite true-width orbit.

Across an active reservoir, a wall's incoming carries are forced by its own first and last non9 signs. Its update is independent of adjacent reservoir lengths or split digits until collision/loss of activity. Merely moving cuts does not create arithmetic coupling. A long run switching inactive produces a q=0 or q=18 homogeneous band; these interiors are absorbing and cannot be reactivated in bounded clocks uniformly in their length.

## Exact transport and a compatible mixed wall pair

W=(0,16,5,8,3,11,14), H=(10,7,12,13,11,5,7,4).
With active 9 reservoirs of orientation (1,0), exact local G gives W->H; local F with orientation (0,1) gives H->W+[9]. This is stationary, replenishing the right-hand reservoir's left edge.
Reflection gives reverse(W)->reverse(H)->[9]+reverse(W), speed 1. Complement q->18-q, c->1-c complements output as 18-Q. Hence V=(4,7,15,10,13,2,18)=complement(reverse(W)), J=(14,11,13,7,5,6,11,8), also orientation (1,0), satisfies V->J->[9]+V. W followed by V has three compatible active reservoirs and the middle grows by one per GF. This is genuine local stock transfer, not cut aliasing, but V's speed 1 violates the all-time true-center budget above. The stationary wall cannot repair exterior/center closure.

Charge: let S=sum(q_i-9) over an internal wall, D=(a_left-b_left)-(a_right-b_right). Mod 9 the carry terms telescope, giving S_F=2S+D and S_G=2S+D. G flips orientations, so S_GF=4S+D. A one-macro shape return (translation/reflection included) needs D=0 mod 3. Thus walls with equal endpoint signs (D=+-2) cannot return after one GF.

Exact local arithmetic verified by Python: 6 explicit identities; 2 bridge premises, 4 F-absorption premises; 2,000 literal reverse-add formula cases and 2,048 literal mixed W/V GF cases with independent nonuniform reservoir lengths 2..9, arbitrary legal random digit splits, even/odd true center. All source and intermediate numbers in the mixed-wall checks nonpalindromic. These checks are regression only, not finite-horizon evidence of existence. No compatible exterior/true-center closure, no interacting collision-regeneration all-time seed. Do not register this as a checked Lean theorem.