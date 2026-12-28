# TenThirteenTwelveEighteenReturnFrontier

Status: SOURCE_ONLY_UNCOMPILED. This packet supplies necessary incoming history; it does not prove that any row occurs or exclude the whole leading prefix.

## Complete same-history chain

| Row | Canonical clock | Width | First four column sums | Low carries 0..4 | Reflected carries 0..4 |
|---|---|---|---|---|---|
| Original D | k | W | [10,13,12,18] | not newly fixed | not newly fixed |
| P | k-1 | W | [5,6,16,8] | [0,0,0,1,0] | [0,0,1,0,1] |
| Q | k-2 | W | [2,13,7,14] | [0,0,1,0,1] | [0,1,0,1,0] |
| R | k-3 | W | [1,6,13,16] | [0,0,0,1,1] | [0,0,1,1,1] |
| S | k-4 | L=W-1 | [10,5+9a,8+9b,8+9c] | [0,1,a,b,c] | [1,a,b,c,t] |

Each low/high vector refers to its own row and its own width. All a,b,c,t are binary. The public full frontier retains four canonical witnesses, all four admissibility proofs, exact natural-clock equations and inequalities, all four nextWidth equations, and every join for all indices below W. No witness is replaced by an unrelated existential.

## New proof obligations

The original leading pair [10,13] excludes growth by the existing exact private lemma. For [5,6,16], a hypothetical growing predecessor has head14 and second1+9a; the second delayed residue at the third output is at most2, so that output is at most11. This excludes16 without needing a fourth assumption. The leading pair [2,13] excludes growth by the existing exact private lemma. Each remaining nongrowing cell is then solved in the same row, retaining the full low and reflected carry transitions.

The terminal incoming [1,6,13,16] must grow because admissible nongrowing output has first column at least2. Its second source column is5+9a. The third equation13 fixes8+9b, and the fourth equation16 fixes8+9c. Both quotient relations are retained, so low carry3=b and low carry4=c.

Reflection excludes physical source lengths4 and5. Length6 is retained with b=c and t=a. At length7, the central source column is even, hence c=0, and carry overlap gives t=b. At length8, carry overlap gives t=c. These are necessary conditional relations; no terminal bit is deleted beyond its proved guard.

## Width and clock consequences

The physical source length L is at least6. Thus the standalone actual [1,6,13,16] has W>=7 and k>=6. The full original four-step chain has W>=7 and k>=9. If W>=10 then L>=9, and the canonical width-clock inequality gives k>=15.

The SAME P has low carry4=0 and reflected carry(W-4)=1. Therefore W=8 is impossible. The original fifth column is at most17 from the same P cell with low0/high1, reusing Root's already written exact emission bound.

There is an additional full-history exclusion W!=9. If W=9 then L=8. Source reflection gives S4=S3=8+9c, while its low carry4=c. The fourth-index growing emission is therefore16 for either bit c. The full S-to-R join fixes R4=16. Q's reflected carry4 is0, forcing Q4<=9. But the SAME R nongrowing cell at index4 has low1/high1 and R4=16, forcing Q4>=13. This is a contradiction on the same witnesses. Every index4 application uses the explicit initial W>=5.

Width7 remains in the full theorem; physical L6 is not excluded. The packet does not claim that width7 is an actual occurrence. Physical L7 and L8 guards remain useful in the standalone incoming theorem even though those lengths are ruled out in the full three-NG context.

## Custody and attribution

Twenty private declarations are literal from R134 source321326, whose whole genuine is a0c7291d/finalec382. Three private declarations are literal from Root's fixed ecc517 FifthBound module; that separate module's independent review is owned by Native117. The source imports only Foundation and PrefixObstruction.

Root proposed the three-NG route and terminal family and supplied the saved95cc diagnostic JSON. R134 authored the complete new source and API, including the boundary proofs and W9 contradiction. Root's combined c1-width consumer is separate. No saved enumeration, prior proof suite, native program, actual or synthetic parser, original log, archive, or opaque object was executed or acquired.

The public audit repeats all three complete types and explicit callers, with compile-stage axiom-print commands in both source and audit. Structural author checks cannot substitute for Lean elaboration, kernel checking, standard-axiom validation, or independent source review.
