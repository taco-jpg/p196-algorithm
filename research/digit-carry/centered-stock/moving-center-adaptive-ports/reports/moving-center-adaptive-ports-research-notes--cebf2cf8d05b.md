# Adaptive true-center opposite-port renewal and quiescent-cone bound
2027-01-01 / Serotine researcher 1120. Analytic draft, exact integer regression checks; NOT an autonomous physical renewal or a Lean-checked Lychrel existence result.

## 1. Exact recenterable inner block
Let the true decimal width be L, remove a outer reflected digit pairs, and set k=L-2a>=1, Q=10^k, C=Q-1. Let x in [0,Q) be the padded central block, R_k its padded reversal, S=x+R_k(x). Let A be the carry into its low side and B the carry out of its high side. An adjacent outer raw reflected pair is 9. Opposite ports A+B=1 exist uniquely iff S != C:
* S<C: A=1, B=0.
* S>C: A=0, B=1.
This follows from B=floor((S+A)/Q). S=C iff every inner raw reflected sum is 9: the all-nine output forces raw least significant sum 9 and zero carry, inductively. Odd k is therefore automatically admissible.

For F (nongrowth), the actual central block becomes y=S+A-BQ at width k. For G (growth), the true new center, with the SAME number a of removed pairs, is y+(9-9B)Q at width k+1. The extra high digit is the normalized digit of the adjacent outer raw 9. These are literal positional identities for the ordinary decimal sum, not an artificial reflection.

Complement equivariance: x -> C-x swaps A,B and complements the resulting padded block, under either clock. Variable recentering: padding by ANY reflected complementary digit pair u,9-u gives X=u*10^(k+1)+10*x+9-u and S_X-(10^(k+2)-1)=10*(S-C), preserving the requested port. If one more outer raw 9 exists, F/G commute exactly with this padding up to the normalized complementary pair (high 9-9B, low 9-9A). Thus one may strip or add genuine adjacent 9 pairs between steps, without changing the inner port request; the parity and innermost digits are unchanged except when an odd all-9-pair block is reduced to its single center digit.

G preserves admissibility of every admissible central block: if there is a first inner non-9 raw pair z, all outer pairs through the seam are 9 and its high carry is B=[z>=10], low input A=1-B. The new pair at that exact index is z+10-20B, still non-9. If there is no such pair the width is odd and the center digit c emits a new pair 2c-10 (c>=5) or 10+2c (c<=4), neither equal to 9. This includes k=1. F at odd width preserves admissibility automatically. F at even width preserves admissibility whenever the innermost pair z is not 4 or 14: if low input is a and b=floor((z+a)/10), the new innermost pair is (z+a)%10+(z+b)%10; equality to 9 requires z=4 or14, with opposing relevant inputs. For z=9 the output is 0 or18.

## 2. Adaptive all-width controlled renewal
At odd k>=3 let z be the innermost raw reflected sum, c the actual center digit, a its low inlet, b=(z+a)/10 (integer division), h=(2c+b)/10, l=(z+a)%10, r=(z+h)%10, d=(2c+b)%10. F produces new innermost pair z'=l+r and center c'=d. G instead produces new innermost pair Y=d+r at even width. A bad G has Y in {4,14}.

Exact local arithmetic certificate: for every z=0..18, c=0..9, a=0..1, if Y in {4,14}, after F neither choice of next low inlet a' can make the subsequent G innermost pair 4 or14. There are 38 bad port triples out of 380. The possible bad (z,c) pairs, listed by z, are (0,2),(1,6),(2,1),(3,5),(4,0),(5,9),(6,4),(7,8),(8,3),(9,2),(9,7),(10,6),(11,1),(12,5),(13,0),(14,9),(15,4),(16,8),(17,3),(18,7). Both a's are bad except (9,2) only a=1 and (9,7) only a=0. Substitution proves the finite implication; executable certificate below. For k=1 bad c=2 or7; one F sends these to 5 or4 respectively.

Controlled protocol from ANY odd admissible padded inner x: take one F; if the next G would create innermost 4/14, take one extra F; then G,F,G. The odd F(s) preserve the port request's existence, the first G preserves it, the intervening even F preserves it by the terminal test, and the final G preserves it and restores odd width. Repeat inductively. Each cycle has 2 G and 2 or3 F, exactly +2 inner width before optional removal of complementary 9 pairs. Neither a fixed period nor bounded terminal cap is required. This is a genuine all-time controlled subsystem, not a finite cap scan. It does NOT establish that a physical head can supply the requested F/G and A at every step. Every individual choice can be physically embedded for ONE step: outer folded q=[1 or18 according to F/G, 18 if A=1 else0, 9] followed by the inner block. These distinct embeddings are not claimed to coalesce or renew.

## 3. Physical obstruction and head budget
A real opposite-port 9 corridor makes unequal normalized reflected digits, so it can protect a step with enough untouched cells. But its outer front erodes at every G when preceded by non-9 z: the first 9 becomes z+10 (z<9) or z-10 (z>9), because the actual incoming low port is [z>=10] and high port is opposite. F can retreat that outer front only at z=4 or14 with the other inlet matching the outgoing low carry. Recentring through genuine 9 pairs preserves the inner request but cannot fabricate stock or stop an actual front. A complete proof needs a physical head/stock invariant supplying the adaptive clock AND complement port without exhausting the 9 corridor.

Exact head potential for all L>=2: q0=head+tail, h=inner high carry. F if q0+h<10 gives q0'=2q0+h; G otherwise gives q0'=1+q0%10. Potential p(1..18)=(3,2,2,1,1,1,1,1,1,2,0,0,0,0,0,0,0,0). Every edge has p(q0')-p(q0)>=+1 for G and >=-1 for F. Thus G-F<=3 for every finite segment and cyclic G density <=1/2. The controlled protocol respects this density count but does not itself match the exact head edges.

## 4. Global quiescent-cone bound (not a fixed-clock scan)
Use outer-to-inner folded q, m=floor(L/2). Let phase b=0 or18, fixed sentinel index a-1 with q[a-1]=b at each source row up to time t, anchor M=m(0), and initially q[a:M] all b. Let j be first non-b index >=a (or no defect), d=abs(q[j]-b), lambda(d)=min(4,bitLength(d)), and Phi=max(4,4*(M-j)+lambda(d)) (Phi=4 if no defect). Then Phi after G <= Phi before G; after F <= Phi before F+1. In particular a center-side defect penetrating to j=M-r requires F>=4r-3, with arbitrary clock, retreat, and true center motion.

Proof for b=0. A zero raw pair resets both carry directions to zero. For G every target non-head pair at index i combines low digit at i with high digit at i-1; thus a defect cannot move outward through two zero source pairs, and if first defect d<=8 it remains d at that index. A retreat lowers the uncapped potential by at least 1. At F an outward expansion can move only one pair; its new value is 1 and requires previous first defect >=9 (lambda=4), so uncapped Phi increases at most 1. With no expansion, low inlet into the first defect is 0, and for d<=8 its value is at most 2d+1, so lambda increases at most 1; for larger d lambda already 4. A retreat again lowers the potential. If the suffix is all zero, a true center F can emit only 1 at current m-1, giving Phi<=5; a G can only create a new terminal pair at i>=M, giving Phi<=4. Complement q->18-q, c->1-c in the interior interchanges both phases and proves the b=18 version, without complementing the physical leading digit. This theorem is conditional on the sentinel remaining in its phase (before head interference). It rules out bounded-time reactivation of arbitrarily long zero/18 stock by a center emitter alone; it does not rule out long width-dependent renewals, mixed phases, or collision.

## 5. Reproduction / verification scope
Python exact integer regression: 75,438 canonical folded rows (all q0=1..18, remaining q=0..18, m=1..3, even and all actual center digits), 892 seeded long trajectories, 40,488 cone inequalities; 380 local port triples, 38 bad, zero repair violations; 22,000 actual decimal one-step embeddings over padded inner widths 1..4; 100 controlled adaptive cycles for each one-digit center (1,000 total). These counts do not establish an autonomous orbit.
Local certificate:
```python
from itertools import product
def tr(z,c,a):
    b=(z+a)//10; h=(2*c+b)//10
    l=(z+a)%10; r=(z+h)%10; d=(2*c+b)%10
    return l+r,d,d+r
bad=0
for z,c,a in product(range(19),range(10),range(2)):
    zz,cc,Y=tr(z,c,a)
    if Y in (4,14):
        bad+=1
        assert all(tr(zz,cc,aa)[2] not in (4,14) for aa in (0,1))
assert bad==38
```
Lean 4.19 compiler unavailable in this environment. No accepted Lean result or existence certificate asserted. Next obligation is actual autonomous head/center handshake with regenerative stock (including variable recentering), not more finite terminal cap scans.
