# Nonnegative pulse quotient: carry-occupancy bound and minimum supercycle

Status: ANALYTIC PARTIAL, exact integer pulse replay and finite SMT experiments; no Lychrel existence certificate, no Lean kernel receipt. This concerns the independently recovered +44 pulse from commit 8544369158400cac6de4ce8dbdfd1971c788e1c7, not the unavailable -37 packet e8a4ccba6abbfbbaff4ec1bc12273ceaf6760034. The latter commit returned 422 and issue 966 comments returned 404. Serotine join returned AGENT_LIMIT. No original definitions modified.

## Signed polynomial quotient with physical occupancy

At phase t let s=6+6k, k=t mod 2, b=s-9k, g in {0,1} the physical high-end growth carry. Let q_i be the sum of the mirrored original decimal digits, L_i the inward low carry, H_i the outward high carry, indexed from the true head. L_0=0, H_0=g, u_i=q_i+L_i-10L_(i+1), v_i=q_i+H_(i+1)-10H_i. F gives q'_i=u_i+v_i; G gives q'_0=u_0+1 and q'_i=u_i+v_(i-1) for i>0.

For a finite-support quotient define Q=sum(q_i-s)z^i, B=sum(L_(i+1)-k)z^i, C=sum(H_i-k)z^i. For a nonnegative emitted packet polynomial E_(t+1), the exact return condition is

    Q_(t+1)=(1+z^g)Q_t+(z-10)B_t+z^(g-1)(1-10z)C_t+D_g-E_(t+1),
    D_0=k(z^(-1)-1), D_1=-b.

The two radix evaluations at z=10 and z=1/10 eliminate B and C respectively, exactly (not only modulo 99). Over a closed period, multiply the equation at t by the product of (1+z^g) at later times and sum; the resulting identity is a necessary polynomial divisibility condition. See radix_polynomial_emission.md for the independent derivation and radix ledger.

**Additional exact constraints:** at every coordinate the reconstructed raw sums and both output digit fields must be in 0..18 and 0..9 respectively. Both reconstructed carry fields must be in {0,1}, the true boundary values must hold, and every odd center must be even as a raw sum. These conditions plus the linear digit equations are sufficient for genuine carries: the equation and remainder range uniquely give the floor carry. No arbitrary choice of signed carry-polynomial decomposition is valid.

Let P_t and its four finite support carry/output deviations be the known packet relative to the scalar line. Let A_t be the nonnegative integer measure of emitted pulse positions, shifted by the drift. The total field is the quotient field plus the convolution with A_t. For either carry, every deviation from k has one sign: >=0 if k=0, <=0 if k=1. Consequently, if two positive packet copies have nonzero carry deviation at the same coordinate, even a physical quotient cannot cancel them. More strongly, for ANY bounded-support signed quotient the collision is impossible once both pulses have drifted beyond its support. In a repeating emitter this gives an absolute spacing constraint on the far train, regardless of near-head cancellations.

## Exact recovered +44 species

P at phase zero = [10,10,9,8,10,14,6,2,6,8,6,2,6,14,10,8,9,10,10]. Scalar 6, calendar FFFGFFGFFFGG. After 12 steps P is translated +2. Raw mass deviation 44. Exact padded replay gives low/high carry-support cardinalities by phase:
9,10,6,8,11,18,18,5,8,6,5,8 (each side).
Raw, low carry, high carry, low output digit, high output digit maximal support spans are 22,22,22,23,23. Odd raw coefficients per phase: 2,14,12,8,16,18,8,12,10,12,10,10.

For d=1..21 the following (phase, low-carry coordinate relative to phase-zero start) witness shows two nonzero low-carry deviations at i and i-d:

    [(0,2),(0,3),(0,5),(0,5),(0,6),(1,8),(1,8),
     (0,14),(0,14),(0,15),(0,14),(0,14),(0,14),(0,15),
     (0,18),(0,18),(0,18),(0,19),(4,20),(10,21),(6,21)]

Each would make the total carry 2 or -1. Thus no positive same-phase copies at gaps 1..21 can coexist in a scalar far field. At d=22,23,24,25,26 all reconstructed raw, carry and output digit ranges were checked in all 12 phases. For greater distances supports are disjoint. Three copies cannot share a coordinate because each support spans at most 23 and permitted successive gaps are at least 22; at most two copies meet at a coordinate. Thus the pair test proves arbitrary positive trains at spacing >=22 exactly, not just one pair. The odd raw marker in an isolated packet survives in such a train, since raw supports do not overlap.

## Supercycle lower bound (arbitrary emission anchors)

Suppose a bounded quotient repeats after r T12 macros, adding J positive copies of this species at arbitrary finite anchors. Each period shifts all older copies by D=2r. In the eventual far train, all J helical positions modulo D must be distinct and each consecutive circular gap >=22: if not, two copies eventually collide outside the bounded quotient. Therefore 2r>=22J. The whole-digit mass ledger over one cycle is 12r+44J=0 mod9 (scalar6 at phase zero, true length growth 4r, same quotient and scalar center, older pulses unchanged). It implies J=0 mod3 and r=J/3 mod3 for J=3, or equivalently 3r-J=0 mod9. In particular J=3 requires r=1 mod3. The smallest possible positive emission closure has J=3, r=34, T=408, D=68. Up to circular order the only minimum gap multisets are (22,22,24) and (22,23,23). The second requires phase-specific anchors if emission times are all macro boundaries. This bound is for this species, and is not a claim about the unavailable -37 species or mixed species/clocks.

## Exact synthesis and center lift

The accompanying source uses a 408-clock cycle, emissions at t=0,132,264 modulo 408, with fixed head trace (1,2,5,11,2,5,10,1,2,4,9,10) from the earlier T12 work. It assumes the quotient is physical on each phase, scalar outside W paired sites, and allows old packet overlaps with that quotient. At the three emission steps it subtracts the exact raw P, not merely its mass. Carries and digit fields for the old packet superposition are constrained. Even spacing uses anchors e=W-18; odd spacing shifts the t=264 anchor to e-1. The far carry is anchored by actual scalar6/12 cells. q_0>0, L_0=0 and H_0=g are forced. The formula at i=W ensures no ghost boundary leakage. The BV5 encoding is exact on the used ranges: individual q+carry<=19, raw superposition in [-12,30] (one packet's raw support per coordinate), and digit deviations of at most two packets with total values in [-12,21]; wrapped negatives cannot satisfy the corresponding 0..18/0..9 range. Carry collision is expressed as a Boolean equality to the scalar bit. Far from the quotient, the independently checked train carries apply.

If a full-cycle model is found, extract Q0 and independently replay all 408 exact quotient transitions, validate the complete pulse/carry overlap at every phase, and verify the endpoint Q0. Choose an initial physical half-word consisting of Q0 plus the newly emitted pulse at its anchor and a marker at the immediately preceding helical position. The latter's raw support is disjoint, and lies beyond the head quotient. Extend a sufficiently long scalar gap to the actual center, choose even initial length, realize each q as high digit min(9,q) and low q-min(9,q). This is canonical positive since q_0>0. All older pulses translate 2 per macro and the true center translates 2 per macro; the marker's scalar gap persists, allowing bounded phase variation. At an odd-length center, q=s is even, so actual center digit s/2 and both incoming/outgoing scalar carries k give center output b. F preserves parity and G flips it; new center or last pair consists of b or b+b as appropriate. Thus the scalar center is genuine at all clocks. All-time nonpalindrome follows from an odd raw coefficient of the isolated marker in every phase. This is a conditional construction, NOT a certificate until a SAT model is extracted/replayed and the original Lean definitions are proved.

## Local experiments (untrusted solver results)

- Full 408-clock even-gap quotient W=22/e=4, 10 s timeout: UNKNOWN (initial BV7 encoding).
- Even gap, 24-clock window [120,144), W=20/e=2: UNSAT; W=22/e=4, W=26/e=8: UNKNOWN (BV5, 5 s each).
- Odd gap, window [252,276), W=21/e=3 and W=22/e=4: UNSAT (BV5, 8 s each).
- These are scoped to the fixed trace, anchors, physical quotient width and indicated windows; no global exclusion and no proof receipt. No Lean executable present in the runtime. No actual emitter or seed obtained.

The new mathematical result is the nonnegative carry-occupancy bound, which applies even to signed bounded quotients once emitted copies escape their support; no increasing graph cap is used in deriving it.
