# True-center travelling carry tiles and strict-GF prefix funnel
2027-01-01 local. Continuation of rank_neutral_loops.md. Paper-level exact projection and executed finite certificates, not Lean-checked. No decimal Lychrel existence claim.

## 1. Universal strict-GF prefix funnel

Let q be the symmetric folded raw digit-pair row of an actual canonical numeral, indexed from its left edge. For the first three columns (width at least six), allow arbitrary inner incoming high carry b in {0,1}. Compute low carries u from the actual outer terminal zero and high carries v backwards from b. On G require v[0]=1; on F require v[0]=0. The exact G head is 1+q[0] mod 10; the other G and F equations are those in temporal_cap_certificate.md. This is an over-approximation of every actual prefix transition, with no assumption about the true suffix. Compose one G and one F, independently allowing both possible inner input bits on each clock.

The finite relation on the 18*19^2=6498 positive-head triples has exact repeated sink-deletion counts
6498,2926,1444,722,361,292,221,138,99,83,71,63,61.
The surviving graph has 61 vertices and 81 edges. Its unique cyclic component is the forced directed cycle
(17,5,0) -> (17,6,11) -> (17,8,17) -> (17,13,14) -> (17,5,0).
Each cycle vertex has exactly its displayed successor within the live set. After deleting these four vertices, sink deletion of the remaining induced graph gives
57,47,37,27,20,11,7,2,0.
Thus every infinite actual GF path enters the forced cycle within at most eight GF macros of reaching width six. The deduction is a finite graph invariant for infinite paths, not extrapolation from a finite decimal horizon. The prefix automaton allows even impossible inner inputs, so its exclusion transfers to actual paths. In particular ANY temporally returning fixed-coordinate exterior with at least three columns and this calendar has temporal period a multiple of eight clocks. This rules out a 20-clock fixed-coordinate cap, even if its width or center geometry is unrestricted. Strict GF safety is automatic after reaching the live domain: G from head 17 produces outer digits 1 and 7; F from head 8 must produce head 17 at the next macro, so its outer digits are 9 and 8. No palindrome at those clocks. A genuinely infinite strict GF trajectory would therefore suffice for existence.

## 2. Reverse direction: true-center rather than fixed-coordinate temporal closure

For initial even width 2H, track distance j>=1 from the center in the left half, at physical index h_t-j, where h_t=H+floor((t+1)/4) and the calendar is GFGF repeated. True widths at t=0,1,2,3,4 are 2H,2H+1,2H+1,2H+2,2H+2. At phases 1 and 2 there is a real central coefficient, even and equal to twice its actual digit.

A profile at a column contains (q,a,b,u,v) at each of four temporal phases. Here a is the outer low input, b the inner high input, u=[q+a>=10], v=[q+b>=10]. Define f(Z)=2q+a+b-10(u+v), and g(I,O)=q_I-10u_I+v_I+q_O-10v_O+u_O. The low and high shared port conditions between adjacent inner I and outer O are u_O=a_I and b_O=v_I. G at t=0 (even to odd) is I1.q=g(I0,O0); G at t=2 (odd to even) is O3.q=g(I2,O2), because the half width genuinely grows by one. F at phases 1 and 3 is f within each column, returning phase 3 to phase 0.

At the innermost paired column, at even phases b=u, by exact reflection. At phase 0 its true new center is c1=2(q0+u0-10v0). At phase 1 the center inputs both equal the innermost low output u1; c2=f(center1). At phase 2 the central inputs both equal u2, and the new innermost even pair is g(center2,I2). Thus there is no fictitious center or arbitrary central high carry. Enumerate q0,q1 in 0..18 and the four outer inputs independently; these equations determine all remaining coefficients and center ports. There are 308 distinct valid innermost profiles. Exhaustively expand toward the exterior using the shared ports, both G equations and both F equations. Exact reachable graph: 1954 vertices, 2470 edges. All possible returning four-clock moving-center neighborhoods are included, at any finite radius. Conversely every finite path enforces all center and internal local carry/step equations, with the specified open outer port.

One literal center root (ID 95) is
((5,1,0,0,0),(14,0,1,1,1),(9,1,0,1,0),(12,0,1,1,1)).
Its true central coefficients at phases 1,2 are 10,2. It has an edge to a length-10 closed walk
380,624,897,1279,990,471,687,986,1346,893,380.
The four coefficient rows, in center-outward orientation, are
0: 18,9,2,9,18,0,9,16,9,0
1: 8,12,12,8,9,10,6,6,10,9
2: 18,5,5,18,9,0,13,13,0,9
3: 8,14,10,14,8,10,4,8,4,10.
The whole profile, not merely coefficient row, repeats after four clocks in the moving coordinates. Arbitrarily many tile copies at the outside of the central root satisfy every exact internal equation. In fixed coordinates this tile has temporal period 40, compatible with the necessary eight-clock exterior period; the center gains ten paired columns in 40 real clocks. Unlike the prior stationary tile, this one closes the true central interface exactly. The fixed exterior is NOT yet matched.

## 3. Conditional all-time consumer, with genuine physical replenishment

A complete exterior certificate now consists of a finite fixed-coordinate cap with temporal period 40 under (GF)^20, actual outer terminal zeros, actual head updates, and a matching edge to the traveling tile at all 40 phases. At a fixed left coordinate the center distance increases by floor((t+1)/4), so the temporal row of the tile at that coordinate is P_cycle[(j0+floor((t+1)/4)) mod 10][t mod 4], with the appropriate initial cyclic offset. This includes the shift at phase 3, not at phase 4.

If such a cap is found, choose initial half width sufficient for the cap and at least two whole tile copies and the one-column center root, with the required cyclic offset. At every physical time use the same cap, the center root at distance 1, and the tiled center-outward profile truncated at the actual cap interface. Reflect the left half, with the computed central coefficient when odd. Every proposed low/high carry is the unique carry from the true outer terminal zero (by symmetry for the other direction), because all shared ports including the cap/tile edge and the center equations are enforced. The exact F/G equations give the next symmetric folded row including the genuine width change. A canonical source digit splitting exists because every folded coefficient is in 0..18, the head is positive, and any center is even. After 40 clocks the cap and center return, and exactly ten additional tile columns have been physically generated on each side; the next matching interface has the same cyclic phase. The real step sequence therefore inducts for every number of macros and all intermediate clocks. The prefix funnel gives safety (or directly require head 17/8). This would prove actual decimal existence. It is a new explicit sufficient condition with a completed central end, but not a complete certificate: no matching 40-phase exterior cap has been established. The earlier fixed-eight-clock cap cannot simply be reused for this moving tile. A period20 moving tile candidate is excluded by section 1.

## 4. Exact modular charge and same-next split freedom of the traveling stock

Every one of the four tile rows has opposite entries summing to 18 at displacement five, total coefficient sum 90, and alternating charge 22,0,0,-22 respectively. Hence its evaluation in either orientation is divisible by both 99 and 99999, thus D=lcm(99,99999)=1099989. Two different valid phase-zero digit splits on the first side are
x=(9,4,0,4,9,0,5,9,5,0), x'=(9,3,0,5,9,0,6,9,4,0);
the opposite digits are q-x and q-x'. All four digit blocks in either orientation are divisible by D, verified by exact evaluation. Equal folded coefficients give identical original next numeral, not just congruent next values.

For arbitrary r>=1 put g=gcd(r,10), m=r/g and M=10^r-1. Repeating any such block m times gives its evaluation multiplied modulo M by (10^r-1)/(10^g-1), since the exponents 10j permute the multiples of g mod r. For g=1,2,5 the required divisor 10^g-1 divides D. For g=10 multiply the repetition count by 9091, since 9091 D=10^10-1. Thus repeated stock of length a multiple of r gives exactly zero contribution modulo M for all four coefficient phases and either of the two distinct digit placements. In a guarded physical embedding the folded evaluation is rank-neutral at each phase; the actual next numeral is its folded evaluation, and the initial digit splits themselves preserve residue. This is arbitrary-rank-neutral stock, NOT an unbounded rank-gain or closure proof.

## 5. Exact replay and limitations

moving_center.py records the two independent graph certificates and the concrete moving-center tile. Three literal original-decimal runs using 10,15,20 tile copies, guarded by an independently verified stationary exterior prefix, each check 41 center columns and all 41 phases (0..40), including exact reflected carry tuples, central coefficients, canonical widths, terminal zeros, and nonpalindromicity. Final widths 618,718,818; 123 actual states. These are diagnostic finite runs confirming the local projection, not an all-time embedding of the unmatched exterior/center seam.

The prefix elimination, center enumeration, modular identities, and literal replays were executed locally. Lean 4.19 is unavailable in this container; no kernel check or standard-axiom audit is claimed. Serotine join returned AGENT_LIMIT. The current root README and docs/CURRENT_STATE.md explicitly report no accepted decimal all-time certificate; public references likewise treat existence as open.

Next: solve the exact 40-phase matching exterior for the supplied center-generated length-10 tile or another even-length center-reachable cycle, allowing full temporal profiles (not fixed-eight-clock caps). The unique GF prefix cycle gives a mandatory first-three-column constraint. The actual finite seed and all-time result remain conditional on that missing edge chain.
