# Variable-clock inverse lane: bounded odd-boundary rank

2027-01-01. Original decimal reverse-and-add only. Exact paper proof and independently executed Python arithmetic checker; Lean source is a draft, not kernel-verified. No finite Lychrel seed or all-time existence theorem is claimed.

## Intake and scope

Current README reports existence unresolved. Reviewed chronological-rank-inverse-ports.md (exact inverse F/G), strict-gf-ternary-tape/bounded-root-pumping.md, center-out-affine-stock-rigidity-20261231.md, and reports/obstructions/odd-tail-gf-rigidity-and-head-obstruction.md. This result concerns arbitrary variable F^r G clocks between successive genuine growth boundaries, not strict GF, not AA/B, and not a cap-grid widening. No automaton determinization. It rules out a proposed parity-protected nonregular backward selector, not arbitrary variable calendars.

## New theorem: ten consecutive odd-boundary growth intervals are impossible

Take a positive actual decimal orbit of width >=10. At each boundary let q_i be the sum of the two genuine mirrored digits in ordinary pair i, indexed outside to inside. Suppose eleven successive growth-boundary states all have q_0,...,q_4 odd (in 1,3,...,17). This is impossible. The same is therefore true if all ordinary coefficients are required odd at every growth boundary. The result does not assume safety, so imposing actual nonpalindromicity at every intermediate clock cannot evade it.

Let F preserve true width, G increase it by one. No run of F exceeds four: with head x>0, a flat clock sends x to 2x+b, b in {0,1}, and requires x+b<=9. Thus each interval is F^r G with 0<=r<=4.

For an arbitrary ordinary cut i of a real row, use a_i=c_i, b_i=c_(L-i) (low carry entering, high carry exiting), and let e=b_(i+1). The low digit is d=(q_i+a_i) mod 10, next low carry u=floor((q_i+a_i)/10), and high digit z=q_i+e-10*b_i. Require 0<=z<=9. F outputs d+z; G outputs d+p with pending high digit p (initial p=1), then p becomes z. These are exact ordinary digit equations and include the real extra leading digit on G. Width>=10 guarantees five ordinary pairs throughout, irrespective of actual center parity. Allowing both inward bits enlarges the relation; no terminal is asserted reachable merely from the enlarged relation.

### Two-pair variable-calendar rank

For head (x,y) and inward bit e, put l=x//10, h=(y+e)//10, g=(x+h)//10, d=x%10, f=(y+l)%10, z=(x+h)%10, w=(y+e)%10. A real successor prefix is (d+z,f+w) when g=0, or (d+1,f+z) when g=1. This gives all necessary two-pair F^r G edges with odd endpoints by 0..4 flat steps followed by one growth; arbitrary intermediate coefficients are permitted. On the 81 odd input pairs there are 41 distinct (target, clock count) edges. Explicit rank R2 is:

        y= 1 3 5 7 9 11 13 15 17
    x=1    1 1 4 1 0  2  0  3  1
    x=3    1 1 0 0 0  1  1  0  0
    x=5    2 2 2 2 0  0  0  0  0
    x=7    3 1 3 1 0  0  0  0  0
    x=9    1 1 1 1 0  0  0  0  0
    x>=11  0 0 0 0 0  0  0  0  0

Every macro edge strictly decreases R2 except the loop (1,5)->(1,5), which is necessarily FFFG. In particular an indefinite variable-calendar selector in this parity class would eventually be critical FFFG. The checker tests the table directly; this is a fixed two-pair rank, not a cap-grid scan.

### Eliminate the surviving branch by scalar physical-cut equations

Use a cut state S=((a_t,b_t) for t=0..3,p), for the three flats and the growth. Initialize ((0,0),(0,0),(0,0),(0,1),1). Given one source ordinary coefficient q (odd), compute the four successive column inputs q_t: choose the four next inward bits e_t, enforce the digit bounds above, advance q_(t+1)=d_t+z_t at flats and output y=d_3+p at growth. Advance cut to ((u_t,e_t) for t=0..3,z_3). Retain y odd. This processes one physical scalar column at a time, with exact carries and growth alignment; no 3/4/5-column prefix grid is searched.

For fixed input/output (1,5), precisely these two cut states remain:
    ((0,1),(1,0),(0,0),(0,0),4)
    ((0,1),(1,0),(0,0),(0,1),5)
The complete third-coefficient scalar relation has only:
    9 -> 13
    11 -> 5,7,9,11
Thus R3=2 at 11, 1 at 9, 0 otherwise, with only 11->11 nondecreasing. On that loop the cut states become:
    ((1,1),(0,1),(0,0),(1,0),6)
    ((1,1),(0,1),(0,0),(1,1),7)
The complete fourth relation is:
    15 -> 7,9,11,13,15
Thus R4=1 at 15, 0 otherwise, with only 15->15 nondecreasing. On that loop the cut states become:
    ((1,1),(1,0),(0,0),(0,0),8)
    ((1,1),(1,0),(0,0),(0,1),9)
The fifth relation is:
    9 -> 11,13
    11 -> 13,15,17
Set R5=2 at 9, 1 at 11, 0 otherwise. Every fifth edge strictly decreases.

### Global explicit potential

At a qualifying growth boundary define:
    R = R2                         if (q0,q1)!=(1,5)
        4+R3                       if (q0,q1)=(1,5), q2!=11
        6                          if (q0,q1,q2)=(1,5,11), q3!=15
        7+R5                       otherwise.

R is an integer between 0 and 9. For every actual F^r G macro between qualifying boundaries, R decreases strictly. If the two-pair loop is left, the rank falls into 0..3; if that loop persists, the macro is FFFG and the scalar third table applies. If the third loop is left, the rank falls into 4..5; if it persists, the scalar fourth table applies. If the fourth loop is left, rank falls to 6; if it persists, the fifth table decreases R5 strictly. Consequently there cannot be ten successive qualifying growth intervals. This proves the theorem for actual positive integers, since every actual pair of width>=10 obeys the displayed arithmetic regardless of the real inward bits and real center. No claim that an arbitrary admitted prefix is itself realizable is needed.

## Consequence for bounded-root inverse construction

Any arbitrarily deep real growth-boundary selector with bounded finite roots must allow a boundary among every eleven consecutive boundaries at which at least one of the first five pair sums is even, after width reaches ten. The odd-guard approach fails even if all bodies are nonregular and variable-clock choices are unrestricted. This is an obstruction to the attempted construction, not a proof of nonexistence. The next construction must allow these even boundary gates while protecting the actual intermediate integers by a different witness. A proof of bounded-root coverage is still missing.

Reproduce with verify.py. Lean draft formalizes finite local arithmetic certificates; no executable Lean 4.19 was available here, so no strict compilation, official checker, or axiom audit is claimed.
