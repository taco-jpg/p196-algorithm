# P53 Opp9 → period-three body: all-time moving-wall speed obstruction

2026-12-31. Scope: original decimal reverse-and-add; constructive existence lane. This is a negative result for the proposed P53 architecture, NOT a proof of Lychrel existence, literal 196, or an exclusion of other exteriors. No original definitions changed.

## Exact source and key reuse

* [FoldedCarryTransducer/Definitions.lean](../../../lean/P196/FoldedCarryTransducer/Definitions.lean): ordinary column with left bits (l,h), right bits (u,v), q in 0..18, A=q+l-10u, B=q+v-10h. F emits A+B; G emits A+B_prev.
* [Prior P53/T8 closure](../p53-t8-direct-closure/p53_t8_direct_closure.py): P53 phase-0 GFFF clock and low stream E=100101011010 repeated, high stream 1-E.
* [P12WireNoGo](../../../lean/P196/MovingWall/P12WireNoGo.lean): wireG=(1000)^3, wireE=100101011010; K=6, M=193, num=13, den=96; cert_ok; no_sustained_wire.
* [NineWireCore](../../../lean/P196/MovingWall/NineWireCore.lean): WireWalk, wireStepCore, WireWalk.lower_bound, SustainsNineWire.toWireWalk, no_sustained_wire_of_strict.

The exact streams match, not just their average overflow count.

## Main deduction: an exact helical interface would produce a forbidden WireWalk

Consider an exact two-sided ordinary-column history at every integer time t>=0, with a left P53 Opp9 homogeneous q=9 tail, a finite collar at each time, and a nonconstant right body tail. Let x(t) be its first off-9 column, measured in fixed (not moving-frame) coordinates. This exists if the right tail is nonconstant at every phase. The left tail carries (E(t),1-E(t)).

For q=9 the exact carry equations give u=l and v=h, so the two carries propagate unchanged to the cut at x(t). On every column j<x(t), A=9(1-E(t)), B=9E(t). Both F and G therefore produce q'=9 on every such j (G reads B at j-1). In particular x(t+1)>=x(t). This argument handles a nominal collar that retreats temporarily: its *first off-9 front* cannot retreat. It is not necessary to impose monotonic motion of an arbitrarily chosen collar coordinate.

Take w(t) to be the six actual q values starting at x(t); let dx(t)=x(t+1)-x(t). For any prefix of w(t), its high inlet is the actual bit at its inner cut. The low inlet E, high outlet 1-E, and for G the previous digit 9E, agree exactly with wireStepCore. The first non9 q is >=10 if E=0 and <=8 if E=1, by the high carry equation. The next row's leading-nine strip has length min(prefix length,dx); its surviving suffix is a prefix of w(t+1). If the surviving suffix is nonempty, its first q obeys the same validW0 condition with the next phase. Thus all the WireWalk.step_prefix requirements, including the empty prefix, follow. The right infinite tail makes the six-cell window legitimate; no synthetic terminal condition is used to prove existence of a finite word.

Apply the existing certified inequality:

    13*T <= 96*sumDx dx T + 193
         = 96*(x(T)-x(0)) + 193.

A period-24 helix with net displacement 3 has x(24k)=x(0)+3k. Hence 24k<=193, false for k=9. The same argument excludes any temporal multiple of 24 with proportional net displacement, and any nonperiodic front with limsup (x(T)-x(0))/T <= 1/8. More generally a time-periodic exact WireWalk with period P and displacement d necessarily has 96d>=13P. This is incompatible with GFFF folded growth 1/8.

Physical finite-seed version: if a positive decimal orbit has the P53 clock and carries, an eventually sustained non9 front preceded by a 9 with the six ordinary pairs available at every subsequent phase, the same monotonicity and prefix argument instantiate SustainsNineWire (restart at that positive age, with rotated phase). The exact half-width upper bound then contradicts no_sustained_wire. In particular a repeatable periodic-body interface as proposed would have an abstract two-sided extension and is already ruled out, regardless of the chosen body length or center cap. An unrelated very short terminal-only construction lacking a repeatable body and six-cell window is not excluded by this argument.

## Reproducible independent period-24 endpoint check

The existing p53_t8_direct_closure.py uses moving-frame increments s[t]=1 at t=0,4,8, zero elsewhere. Its d=3 closure has layer sizes 735,2764,13120,8482,5196, then empty; total 30298 including the root. I independently reproduced these counts in C++ using the same exact transfer relation, then checked the FOUR newly supplied body profiles, not the old T8 endpoint.

For each q0 in ((15,15,0),(3,18,3),(10,13,7),(8,11,5)), evolve the periodic length-three row by the original carry equations. Each phase has unique cyclic low and high bits; enumerate them or solve the carries around the 3-cycle. Compute A,B. In the moving frame the next q[i] is A[i]+B[i] on F, A[i]+B[i-1] on G with s=0, and B[i]+A[i+1] on G with s=1. The cut tuple at each time is (l[i],h[i],z[i]), where z=-1 on F, z=B[i-1] on G with s=0, and z=A[i] on G with s=1. All four q0 return at t=24 in this gauge. Generate all three spatial offsets and all compatible four-step temporal offsets of each body (take the unshifted row or equivalently the moving-frame row and allow all spatial rotations). Distinct target cuts: 3,3,6,6 respectively. Intersection with the complete d=3 closure: 0,0,0,0. There is no collar of ANY width at that period. This graph result is secondary to the all-time speed argument and is computed, not a fresh Lean kernel replay.

## Minimal Lean consequence for an already constructed WireWalk

The following is a proposed small adapter, not locally compiled (Lean/lake not present in this session):

    import P196.MovingWall.P12WireNoGo
    open MovingWall.NineWire MovingWall.P12WireNoGo
    theorem p53_no_24_helical_walk (wk : WireWalk wireG wireE 6)
        (h : sumDx wk.stepDx 216 <= 27) : False := by
      have hb : 13 * 216 <= 96 * sumDx wk.stepDx 216 + 193 :=
        wk.lower_bound cert_ok 216
      omega

The source certificate already uses by decide +kernel for its phase checks. This checkpoint adds a mathematical instantiation argument, not a claim of a newly compiled adapter or an actual seed.

## Decision

Stop widening the P53→p3 seam search, including period multiples at matching drift, unless an essential hypothesis is explicitly changed. The useful next exterior must avoid this fixed P53 Opp9 wire, or have a certified lower-bound speed at most 1/8; passing such a test alone is not sufficient for existence. An exterior with changing carry stream/clock, or a non-Opp9 background, needs a separate genuine construction. Preserve the four center caps for potentially compatible alternative exteriors.
