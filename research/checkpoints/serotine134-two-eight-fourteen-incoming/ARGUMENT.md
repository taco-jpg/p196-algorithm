# TwoEightFourteen incoming profile

## Result and scope

The single public endpoint takes exactly nine explicit arguments: `k, W, d, hk, hcanon, hW, h0, h1, h2`. It assumes positive time, the supplied canonical actual row at time k, W at least four, and the first three column sums 2, 8, 14. It derives W at least six and retains the SAME actual predecessor at k-1, its canonicality and admissibility, its width L, the next-width equality, and the complete all-column join to the supplied row.

The predecessor is either nongrowing with L=W and prefix [1,4,7], or growing with L+1=W and prefix [11,6+9*b,8+9*c]. Both full four-entry low and reflected carry arrays remain in the public conclusion. In the growing branch all three bits b,c,h are retained. At L=5 the conclusion records c=0 and h=b; at L=6 it records h=c. No current fourth-column premise or extra actual-history hypothesis is added. This is a necessary incoming cover, not an occurrence claim or a global obstruction.

## Actual row and nongrowing branch

For W=4 the second and third supplied columns are reflected partners. Their values 8 and 14 contradict columnSum_symmetric, yielding W≥5 before the single canonical predecessor construction. The exact accepted actual_predecessor helper then produces one row r at time k-1, with width L≥4, admissibility, next width W, and every emitted column joined to the current supplied canonical row.

If the final carry is zero, the next-width equation gives L=W. The literal accepted generic ng_zero_zero theorem is applied directly three times, with output values 2, 8 and 14. These applications give source columns 1, 4, 7 and all low/reflected cuts zero. No specialized nongrowing scalar theorem is recreated and no old scalar diagnostic is rerun. At L=5 the third source column is the odd center, so it would be r2+r2=7. That contradiction supplies L≥6 and hence W≥6.

## Growing branch and the only new cell

If the final carry is one, accepted growing_head_small at output2 gives source column0=11 and low1=1. The variables b,c,h are definitions of the actual reflected carries at L-1,L-2,L-3, with bounds obtained from the same admissible source. The accepted high_transition helper preserves b=(p1+c)/10 and c=(p2+h)/10.

The actual second emission is (p1+1)%10+(11+b)%10=8. Splitting b into its two bounded values converts this equation to (p1+1)%10+(10+b)%10=7. The proof then applies the literal accepted one_seven_second_scalar directly, giving p1=6+9*b. The literal accepted affine_low_carry at r=6 gives low2=b. This conversion adds no independent scalar census or duplicate proof of the accepted theorem.

The third emitted equation is (p2+b)%10+(6+9*b+c)%10=14, together with c=(p2+h)/10 and the actual bounds. The sole new private theorem growing_two_eight_fourteen_third proves p2=8+9*c by explicit bit cases and omega. Its one new diagnostic was executed once: 152 bounded assignments, eight antecedents, zero failures. That diagnostic is recorded separately and is not a Lean kernel or native acceptance result. The static reproducer never invokes it. Accepted affine_low_carry at r=8 then gives low3=c.

## Width overlap and retained cuts

At L=4 source symmetry would equate 6+9*b and 8+9*c, which is impossible for the retained bits. Thus L≥5, and L+1=W yields W≥6. At L=5 the central source column is even, so p2=8+9*c forces c=0. The SAME reflected index L-3 then equals low index2, giving h=b by typed carry equality. At L=6 that reflected index equals low index3, giving h=c. The source never substitutes a different predecessor, drops a growing arm, or replaces these overlap relations with an arbitrary larger width assumption.

## Reuse, authority and status

Ten complete private declarations are copied literally from the accepted SixteenNineNineFivePredecessorProfile source at 86d5a95bac1b5ca1f0f87df55ad2e5c14c12b885; two are copied literally from the accepted OneSevenSixCarryPortIncomingProfile source at 1b5edc0520ff46bbb78056f43a3601fc9b119048. The actual saved result at e1e3077818765642cfe56595e5450296efcdcf20 / run-52008764955-1/ORIGINAL_RESULT.json binds each complete source digest and all three accepted compile/replay/audit receipts. Only saved UTF-8 evidence was read. The earlier wrong-basename404 is preserved as a locator correction, not an original-endpoint retry.

The complete donor public APIs were inspected. Their current-prefix and history requirements do not supply the present [2,8,14] endpoint. No publicly exported provider theorem is privately copied or silently weakened. The new module imports Foundation only; the two accepted donor sources are source reuse, not newly imported object dependencies.

Root supplied the symbolic derivation, donor plan and completed bounded ownership check after R126 handed over the reservation without a Lean source or census. R134 authenticated those inputs and authored this Lean source and literal audit. This packet contains author static checks, not an independent approval. Source parsing, native compilation, imported audit and native acceptance remain pending. Current native cohorts and all Root-owned original, binary, intake and ref operations are unchanged.
