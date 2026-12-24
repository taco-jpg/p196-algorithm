# Symbolic B zero-gap inverse: exact prefix contract

**Status:** Lean source drafts, pending the parent-owned canonical gate. No local build or new fixed-width inverse search was run.

Let B(m,b)=[11,11] ++ 0^m ++ [11,b], where m is arbitrary 和 b is 0 or11.

## First inverse 和 actual image binding

ZeroGapB.lean proves the exact FastPred lists:

- pred2(B(m,0))=[].
- pred2(B(m,11))=[[5,15] ++ 9^m ++ [15,5]].

Its compatible endpoint proves the corresponding original LongCompatible exclusion 和 iff. The singleton existence direction constructs NoOverflow equations, so it does not assume soundness from the enumerator's completeness theorem.

ZeroGapBActual.lean retains an actual admissible q,L. If the actual next prefix fits in nextWidth(q,L) 和 equals B(m,b), its head11 forces actual final carry0. Indeed an overflowing next head is (q(0) mod10)+1≤10. The previous width therefore equals the next width before the accepted actual_longCompatible theorem is used. The result forces b=11 和 exactly the previous prefix [5,15] ++ 9^m ++ [15,5]. It has no assumed previous-width bound or freely chosen inlet.

## Complete second inverse

ZeroGapBSecond.lean classifies every predecessor of [5,15] ++ 9^m ++ [15,5] without enumerating individual gap lengths. The first two source coefficients are [2,17]. The carry pair at the beginning of the nine run is(1,1).

Each row below gives the emitted source coefficient 和 next carry state for one target9:

| Current(low,high) | Emitted coefficient | Next(low,high) |
|---|---:|---|
|00|4|01|
|01|9|01|
|01|14|11|
|11|14|10|
|10|4|00|
|10|9|10|

After exactly m transitions, the target suffix[15,5] forces these source suffixes:

| State after run | Source suffix |
|---|---|
|00|[7,12]|
|01|[17,12]|
|11|[17,2]|
|10|[7,2]|

The public language(m,s) definition traverses exactly m edges from s 和 then appends its suffix. The complete FastPred list is:

pred2([5,15] ++ 9^m ++ [15,5])
= map (w ↦ [2,17] ++ w) (language(m,11)).

The shifted-overflow inverse branch is impossible already at target prefix[5,15]. The former source head would be14, so its delayed high digit is at most5; the next target sum is therefore at most14, contradicting15.

The proof of predecessors is induction on m over the unchanged noPred2 equations. language_sound constructs the NoOverflow equations for every accepted run. compatible gives an iff with the original LongCompatible relation, using the accepted completeness direction 和 the explicit constructed soundness direction.

## Verification boundaries

This language is an exact finite-prefix inverse. It retains carry consistency along each run. It does not assert a full admissible mirrored word, an exact centre condition, a coherent sequence of ordinary predecessors, or a uniform ancestry bound. Those further obligations are unchanged.

The existing fixed-width evidence already prevents inferring a universal rank7 from the shorter cases. The width5 prefix [11,11,0,0,11] has a saved abstract cycle. The two claimed width7 probes remain UNKNOWN after20,000 rows each; their exact resumable cursors are checkpointed separately.

## Source files 和 endpoints

- ZeroGapB.lean: blob8e281f8fdf028a4ae0c2423c86ecb825fe5547be; endpoints predecessors, compatible.
- ZeroGapBActual.lean: blob a7c8d8e6d3e1d7e53f594e863488e070820c9af6; endpoints head_eleven_no_overflow, actual_pair_image.
- ZeroGapBSecond.lean: blob 946da8b6fc85b5d4f7ff995dd30065a8332e2892; endpoints predecessors, language_sound, compatible.

Canonical paths are under lean/P196/Direct196Overflow/. Local drafts are under research/direct196_overflow_e764/.

Exact reused FastPred source:33e346f1b60ada17e1a47e9aa2138b3cdbdcb1b8. Exact reused ActualPrefix source:bcdcd5c2d41de5dc14e9edb7ae10ab5f63494647.

## Related prior work

[PRO-R12-c-b164](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-6570870454) records a paper-level four-state/six-edge physical middle graph 和 computed deeper inverse languages for a residual55 numeric family. That work has a different full-word terminal contract. The present contribution is the stated arbitrary-gap B-prefix Lean contract 和 actual one-step source binding; it does not claim the existence of four-state nine-run graphs is new.

Runtime owns the bounded third-and-later symbolic inverse prototype beginning from this second language. No individual-gap expansion or larger fixed-width closure is part of this handoff.

## Whole-word restriction with the actual preceding source

ZeroGapBWhole.lean (blob752f597613c9f6bc22f1f1ebecfde85d33945f38) adds:

- width_dichotomy: a fitting B(m,11) prefix in an admissible current word of widthL implies L=m+4 or L≥2m+6. Reflecting the returned11 at j=m+2 into a putative intermediate width either hits the known zero gap or makes that11 the forbidden odd centre.
- full_image_even: when the current B prefix is the entire ACTUAL next word, m is even. The proof first forces the preceding admissible word to S(m); an odd m would make its centre9.
- actual_image_dichotomy: combines the width alternatives with even m only in the complete actual-image branch.

The extra image hypothesis is essential for the parity conclusion. The current full word [11,11,0,11,11] is itself admissible with centre0; it has no actual preceding admissible word of the forced S form.

## Direct actual196 consumer

ZeroGap196.lean (blob89866537b0db3b8c15d5ab146d0df2ae22e67098) adds:

- previous_B_prefix: at a positive actual196 time t, a fitting B(m,b) prefix with binary b forces b=11. It obtains an actual canonical word at time t−1, proves its width equals the current widthL, retains actual final carry0, 和 gives the exact preceding S(m) prefix. The whole-word dichotomy is included.
- actual_overflow_gap_coverage: consumes the existing first-gap coverage for a hypothetical overflowing palindrome at time t+1. It leaves the A branch unchanged 和 strengthens the B branch with the actual canonical predecessor just described.

The transport uses numeric196_width_bounds at t−1, representation_next, canonical uniqueness, 和 projectK_congr. Existence of a predecessor for an arbitrary admissible current word is never assumed. The accepted finite100 exclusion gives t>0 when this is consumed from a hypothetical actual196 palindrome.

## Current compilation checkpoint

Gate6 exposed only numeric Boolean simplification failures in the first B helpers before downstream B modules could be accepted. The replacement first 和 second modules explicitly unfold Nat.blt, Nat.ble, 和 Nat.beq at those constant guard sites; theorem statements are unchanged. Hosted canonical compilation is pending.

A local core-only check produced no output 和 was interrupted with exit130. It is not a successful verification result; no Foundation rebuild or independent gate was run. The source-semantic reviews of B, BActual, BSecond, BWhole, 和 the first-gap coverage are separate from the pending compiler/replay obligation.
