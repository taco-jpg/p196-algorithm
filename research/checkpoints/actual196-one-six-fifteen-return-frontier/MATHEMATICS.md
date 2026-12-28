# Complete corrected one-six-fifteen actual history

Status: SOURCE_ONLY_UNCOMPILED. One complete9657-byte raw endpoint type 和 eleven imported callers. The source replaces the failed universal-cut claim with explicit actual-history alternatives; it does not prove an exclusion.

## Retained actual rows

The input is the supplied Canonical actual row[1,6,15,6+j]@k,W>=5,j<=1. The existing width boundary excludes W5 by odd central parity 和 W6 by reflection, giving W>=7. This ensures W-2>=5 when the later actual supplier is invoked.

| Row | Clock | Width | Exterior | Low carries | Reflected carries |
|---|---|---|---|---|---|
| p1 | k-1 | W-1 | [10,5,9,16+j] | [0,1,0,0,1] | [1,0,1,1,t1] |
| p2 wrapped | k-2 | W-1 | [5,2,9,18] | [0,0,0,0,1] | [0,0,1,1,j] |
| p2 regular | k-2 | W-1 | [5,2,14,17+j] | [0,0,0,1,1] | [0,0,1,1,1-j] |
| p3 regular | k-3 | W-1 | [2,11,6,18] | [0,0,1,0,1] | [0,1,0,1,1] |
| p4 regular | k-4 | W-1 | [1,5,13,8] | [0,0,0,1,0] | [0,0,1,0,1] |
| p5 regular | k-5 | W-2 | [10,4+9aF,18,9] | [0,1,aF,1,1] | [1,aF,1,0,0] |
| p6 regular | k-6 | W-2 | [5,2,9,4] | [0,0,0,0,0] | [0,0,0,0,1] |
| p7 regular | k-7 | W-2 | [2,11,9,1] | [0,0,1,1,0] | [0,1,0,0,1] |

Every row in the formal statement has its Canonical representation, Admissible array, exact nextWidth, whole pointwise join 和 five carries on each side. The first edge grows. In the regular branch only the p5 edge grows again; the other displayed edges are nongrowing.

## Corrected split

The old draft incorrectly forced the incoming third column of[10,5,9,16+j] to14. The exact paired cell also permits9. The corrected source retains both rows, distinguished by low third carry0/1. Their fourth reflected carries remain correlated with the SAME j: j in the wrapped row, 1-j in the regular row.

The growing exclusion 和 first two nongrowing cells of that proof are reused literally. Three new bounded scalar proofs encode the third split 和 the two adjacent fourth cells. There is no relaxed graph expansion.

## Wrapped actual branch

The SAME p2=[5,2,9,18] is the v1 input of Task26. Its complete1906-byte payload is retained by a capture-free specialization of row, clock, width 和 bit. It yields the SAME nongrowing p3W at ((k-2)-1),widthW-1.

Either p3W=[2,11,9,8], or p3W=[2,11,4,9] 和 the SAME further nongrowing p4W at (((k-2)-1)-1),widthW-1 is[1,5,12,9]. The nested strict clocks, full maps 和 all carry vectors are retained literally. The clocks equal k-3 和 k-4 respectively.

## Regular actual branch

The next step from p2=[5,2,14,17+j] forces j0. The source then retains every regular row in the table, including the aF bit on p5. The p6 incoming proof forces aF0 和 preserves that guard.

Task26 applies to the SAME p6 with v0. Its s0 alternative requires0=1. The proof therefore derives s7=1 和 retains the complete p7 row, actual clock, width, join 和 carries. No feasible alternative is discarded. The regular terminal is[2,11,9,1].

## Provenance 和 limits

Thirty declarations are literal reuse: twelve utilities 和 eighteen inspected local proofs. The old width-seven helper has only the exact Std-only tactic repair: norm_num is replaced by omega after rewriting the closed odd-center contradiction. The complete failed draft is documentary provenance; its false unique-third 和 global-impossibility declarations are not imported.

Author80/0 remains separate from genuine review 和 Lean compilation. The first author diagnostic79/1 included the following public doc comment in a private-declaration comparison; the exact checker-only boundary correction is retained, with source/audit/API unchanged. Task26 author54/0 remains native-pending. The complete new Task24 genuine123/0 is retained separately for the utility donor, without upgrading this module.

The three surviving ports are[2,11,9,1],[2,11,9,8], 和[1,5,12,9]. They occur only conditionally on the supplied actual Canonical input. The remaining immediate task is to attach this ENTIRE history inside the existing full NG-F parent at its SAME zH witness, checking that witness's width boundary. This packet does not yet assert the original B-to-return attachment. P196 remains undecided.
