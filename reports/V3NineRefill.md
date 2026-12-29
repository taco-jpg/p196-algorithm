# V3NineRefill: actual entry gates and a complete refund target

**LEAN-VERIFIED.** The surviving coefficient9 branch has an explicit entry family, actual-carry compatibility restrictions, and a complete original splice that refunds an inner tile relative to a unit cut. The refund theorem includes ordinary decimal reverse-and-add semantics. Its source has not been shown to reappear along a returning orbit. No closed invariant, decimal Lychrel witness, or decision about196 is supplied.

## Entry family

Use the published W20/V3 backgrounds and write `word(A,q,R)=A++9^q++R`. For d≤7, define

\[
E(d)=[d,1,8,3,1,4],\qquad F(d)=[d+10,d+1,9,11,4,5].
\]

At every t divisible by6, `Entry` proves the opposed-inlet cap transforms

\[
E(d)\longmapsto F(d)\longmapsto[2d,2d+4,9,2,9,10].
\]

The actual high exits are0 then1, and both right ports match V. For any bounded earlier prefix D, the actual normalization of `D++[d+10,d+1]` has exit0, supplying the inlet before9 in F(d).

`nine_entry_complete_splice` supplies the **complete original** first junction splice for arbitrary q, source boundedness, and the explicit actual condition `lowCarry t A=1`:

\[
\operatorname{mwNextJ}_t(\operatorname{word}(A,q+1,E(d)))
=U_{t+1}\mathbin{++}\operatorname{word}(\operatorname{leftEven}(t,A,1,0),q,F(d))
\mathbin{++}V_{t+1}.
\]

Future left ports and a return remain unproved. The already published `V3BackwardCompatibility.NineBirth` theorem is not duplicated.

## Original-splice and matched-carry gates

For a bounded sequence beginning at `D++F(d)` in phase1 modulo6, ten complete original fixed-inner-cut splices force d≥4. The prefix D is arbitrary. `nine_entry_ten_splices_lower_bound` imports the existing actual-carry ten-splice theorem; it does not assume that the intervening channel remains all9.

The actual phase2 high exit of `[2d,2d+4,9,2,9,10]` is0 exactly when d≤4. Thus the ten-splice hypotheses plus actual phase2 high0 force d=4. Its next caps are

\[
[8,12,9,2,9,10]\longmapsto[18,11,2,12,12,0]
\longmapsto[17,3,6,5,5,1],
\]

with actual phase4 high1.

`NormalLeft` proves that the normal recharge's normalized returned left cap has low1, and its next even/odd pair with actual right inputs0 then1 has left low exits1→0→1. Remaining prefix carries stay explicit.

`normal_entry_incompatible` keeps these precise premises: bounded P, w∈{3,12}, y∈{2,11}; the phase1 source `word(leftEven t (P++[w,y,14]) 1 0,q,F(d))`; ten bounded original fixed-cut splices; and **two additional actual opposition conditions** on the computed phase2 and phase4 cap pairs. Phase2 selects d=4. Phase4 then has actual left1 and right1, contradicting its opposition condition. `normalFourth` uses the actual computed right carries.

This excludes that preserved neutral-channel pairing. The two opposition conditions are not consequences of ten arbitrary raw splices. Coefficient-changing channels, other caps, and other cuts remain open.

Actual right high1 at both phases2 and 4 selects d=7 in the mirror case. `MirrorTail` follows only that selected right cap. It has eleven valid right ports, then phase11 cap `[1,3,7,11,14,10]`. The odd-port constraint excludes a fixed-unit-inner-cut splice from this cap after any bounded earlier prefix. Eleven right ports are not eleven complete coupled transitions; a moving-cut repair is not excluded.

## Complete refund source and existing terminal gauge

Define

\[
E^+(d)=E(d)\mathbin{++}[10,10,13].
\]

For t divisible by6 and d≤7, `nine_refill_cap` proves actual high0/inlet1 and

\[
\operatorname{capNext}_t(E^+(d))=F(d)\mathbin{++}V_{t+1},\qquad
\operatorname{capPort}_t(E^+(d))=V_{t+1}.
\]

Under source boundedness and actual `lowCarry t A=1`, the complete output therefore supplies **two** V tiles:

\[
\operatorname{mwNextJ}_t(\operatorname{word}(A,q+1,E^+(d)))
=U_{t+1}\mathbin{++}\operatorname{word}(\operatorname{leftEven}(t,A,1,0),q,F(d))
\mathbin{++}V_{t+1}^{2}.
\]

The known terminal13/4 healing is directly imported from `V3JunctionTail.phase0_terminal_gauge`. `nine_refill_existing_gauge` shows that the full successor agrees with the source carrying one ordinary V0 tile after E(d). The gauge is prior work. The source E+(d) is three coefficients longer than F(d); this refund uses an explicit source block.

## Ordinary decimal semantics

`Ordinary.ordinary_refill_step` uses the published complete variable-cut checker and `MovingWall.mwedge_step`. For a,k≥2, bounded A with actual low1, t divisible by6, d≤7, and q≥0, it proves source nonpalindromicity and

\[
\operatorname{step}_{10}\bigl(\operatorname{val}_{10}
(\operatorname{mwtm}(B_t,U_t,\operatorname{word}(A,q+1,E^+(d)),V_t,C_t,a,k))\bigr)
=\operatorname{val}_{10}
(\operatorname{mwtm}(B_{t+1},U_{t+1},J',V_{t+1},C_{t+1},a,k+p_C(t))),
\]

where `J'=word(leftEven t A 1 0,q,F(d))`. Here `step 10` is ordinary decimal reverse-and-add. The original inner-counter equation is `k+pJR+pC−2`; pJR=2 gives exactly k+pC(t), one more than a unit cut with the same centre trim. The outer count stays a. Parameters d,q and counters a,k are distinct.

An independent semantic review checked the literal complete splice, actual inlet, original edge guards, canonical-digit semantics, and counter change. No reached refill source, repeated supply, or cycle follows from this single step.

## Remaining obligation and verification

A construction must recreate E+(d) from the actual later caps, with a compatible left interface and sustainable counters over the return. This package supplies an exact target and rejects specific simpler pairings; it does not complete that recurrence.

Seven Lean4.19 modules expose25 endpoints. Root inspected contributed sources; the matched-normal theorem and root's ordinary bridge received separate independent semantic reviews. Public namespace adaptations were compiled and independently replayed with the official version-matched checker, on one CPU with an8GiB limit. Existing suffix, transport, gauge, variable-cut, and ordinary soundness theorems are imported.

The unmodified repository gate `python3 tools/verify.py --changed fb2d3258ed54c829f86ab0b2a8b8193f148c1837` completed **ALL CHECKS PASSED**: seven builds, seven fresh official independent kernel replays, and 25 permitted-axiom endpoint audits. It used one CPU, an8GiB limit,83.719 seconds, and 922536KiB peak child RSS.
