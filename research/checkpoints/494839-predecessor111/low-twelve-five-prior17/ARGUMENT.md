# Original LOW/N12 V5 prior17 profiles

Status: Qualified local Lean PASS; independent source review pending; official acceptance pending.

This module extends the exact phase18–20 packet, manifest `0961c436a2c34f7af0275ac461238554276e4109`, to the SAME actual17 edge. The original endpoint keeps capsB, b = 0/80/160, width at least 11, the original LOW source20 assumptions, Q20[8] = 15, Q21[8] = 12, 和 Q21[9] = 5. It adds no later guard or carry premise.

Write Q_s for the original row, H_s for its high carry, 和 use zero-based coefficient indices. The existing LOW/N12 eleventh theorem, restricted by the already-derived Q18[9] = 9, supplies H17(10) = 0 和 the correlated (Z,R) pairs (9,14), (14,4), (14,9), where Q17.take10 = [10,7,6,4,6,6,8,Z,13,R]. The new phase18–20 result supplies Q18.take11 = [1,15,12,8,12,12,17,9,7,9,Y], with Y14 or Y9.

On actual17, clock0/nonmoving, let X = Q17[10] 和 H = H17(11). The exact coefficient equation is

    (X+(R+1)/10)%10 + (X+H)%10 = Y,
    (X+H)/10 = H17(10) = 0.

Two independent 38-case finite kernel implications distinguish R4 (low carry0) from R9/R14 (low carry1). They give exactly these eight correlated profiles:

| Z | R | Y = Q18[10] | X = Q17[10] | H17(11) |
|---|---|---|---|---|
| 9 | 14 | 14 | 6 | 1 |
| 9 | 14 | 9 | 4 | 0 |
| 9 | 14 | 9 | 9 | 0 |
| 14 | 4 | 14 | 7 | 0 |
| 14 | 4 | 9 | 4 | 1 |
| 14 | 9 | 14 | 6 | 1 |
| 14 | 9 | 9 | 4 | 0 |
| 14 | 9 | 9 | 9 | 0 |

For Y14 the imported result pairs Q19[10] = 4; for Y9 it pairs Q19[10] = 9 和 H18(11) = 1. The genuine X9 branch is retained. No actual16 depth12 filter is applied by this module, 和 no whole V5 contradiction is claimed.

Attempt01 retained a full 67.25462482900184-second failure with two wrapper transport errors: the retained take/getD lemma requires 11 ≤ row.length rather than the index9 bound, 和 an existing let-bound coefficient equality needed an explicit local type before rewriting. Exactly those two proof regions changed; all four theorem types 和 the other three complete bodies are exact. Error-generated sorryAx in that failed log is not acceptance.

Attempt02 passed in 6.638421288997051 seconds with the same source throughout. Both finite lemmas are axiom-free; both actual endpoints use only propext, Classical.choice, 和 Quot.sound. The recovered reported Lean4.19 distribution remains unauthenticated. No passed proof or dependency was recompiled, 和 no state census was rerun.

Exact files: [source](Terminal17TwelveFiveBackward.lean.txt), [identities](HELPER_IDENTITY.json), [repair](SOURCE_REPAIR.json), [original successful log](attempt02.log), [failed original log](history/attempt01.log).
