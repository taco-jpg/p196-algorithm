# Original B2 shared sixth history

Status: SOURCE ONLY; canonical compilation, official replay and axiom audit remain required.

The candidate source is [Terminal43B2Sixth.lean.txt](Terminal43B2Sixth.lean.txt). [REGISTRY.preview.json](REGISTRY.preview.json) lists one module and two endpoints. This package is separate from frozen23, later31 and checkpoint22.

## Statement

Write Qj for the actual row at original time b+j, where b is independently 0, 80 or 160. Write Hj(k) for the actual high suffix carry of that same Qj at depth k.

Assume original capsB, width at least6, Q43.take5=[11,12,14,10,11], H43(5)=1, Q46[3] in {4,13}, and Q46[4] in {2,11}. The primary endpoint proves all of the following together:

- Q43[5]=13 and H43(6)=0.
- Q44.take6=[3,6,10,2,4,7] and H44(5)=0.
- Q45.take5=[9,7,3,6,11] and H45(5)=0.
- Q46.take5=[9,15,6,13,2].

The second endpoint derives width>=6 and the two row46 restrictions from the existing actual B14 history theorem under Q48.take5=[7,12,5,1,14]. It retains the stated actual Q43 prefix and H43(5)=1. No new terminal or forward lower-bound assumption occurs.

## Symbolic argument

The original42 stationary edge has source head4. Its actual five-prefix is [4,a,z,d,e], with the actual depth5 suffix carry. The target [11,12,14,10,11] successively gives a in {8,17}, z in {6,15}, d in {4,13}, and e in {7,16}. All coefficient and binary-carry bounds come from the same partial-edge guard.

Now use the actual six-prefix of that same source42. Its target sixth coordinate is a decimal low digit plus the high digit of e, which is at most8. Thus s=Q43[5] is at most17. Set q=H43(6), u=Q44[5], d'=H44(6), k=H44(5), v=Q45[4], and r=H45(5). The same-word carry recurrence and original43/44/45 physical edges give

    (s+q)/10=1
    u=(s+1)%10+(s+q)%10
    k=(u+d')/10
    v=u%10+(4+k)%10
    (v+r)/10=1
    v%10+(v+r)%10 in {2,11}.

The actual row46 fourth restriction supplies the fifth equation. Symbolic quotient/remainder reasoning leaves precisely

    (s,q,u,k,v,r)=(13,0,7,0,11,0)
    or
    (s,q,u,k,v,r)=(17,1,16,1,11,0).

The second alternative is impossible on the shared original42 predecessor. Target sixth17 forces e=7, the actual source42 sixth coefficient9, and H42(6)=1. Actual left normalization gives L42(6)=0. The target is the same actual Q43 with H43(6)=1, so the existing stationary dual nine-tail theorem at depth6 gives a contradiction. This uses the common source endpoint carry, without assuming a particular scalar carry for all three offsets.

The surviving alternative fixes the displayed row43/44/45 data. Applying the original45 five-prefix edge with its actual inlet0 yields the exact row46 prefix.

## Physical and dependency discipline

The proofs use caps_window_partial_edge on original times42,43,44,45. Original44 consumes one coefficient: source take6 becomes target take5. The depth5 and depth6 carries are linked by high_carry_step on the same actual word; they are never independent selected bits. The three offsets are handled separately for original port constants, without identifying their rows or suffixes.

StationaryNineTail is a source-reviewed dependency whose official replay remains pending. B14 history is also a separate pending candidate. Existing accepted PrefixWindowCaps and JointPhysical provide the physical projection and actual carry definitions. Exact dependency pins are in MANIFEST.json.

The source uses credited private coordinate/list/carry helpers from Terminal43SixCut and Terminal43B1Sixth. It adds symbolic arithmetic and a thin actual-row composition, with no new prefix enumeration, solver run, constructor mutation or duplicate generic induction.

## Limit

This is a necessary correlation for B2. It does not assert that B2 is realized, exclude every B14 cap, or decide P196.
