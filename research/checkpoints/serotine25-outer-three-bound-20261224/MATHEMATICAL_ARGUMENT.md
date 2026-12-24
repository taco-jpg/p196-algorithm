# Outer3 after two genuine predecessors

Status: COMPLETE_SOURCE_ATTEMPT_UNCOMPILED. Native compile/replay/type audit all pending. No graph search, orbit experiment, or new native job was run.

Let q be a symmetric admissible paired-coefficient row, let L be its actual width, and suppose its actual next row has width at least3 and outer coefficient3. The original terminal carry is0 or1; every inner carry is bounded by1.

## Nongrowth final step

The original outer emission and terminal carry recurrence force q0=1, low carry at1=0, opposite carry at L-1=1. The target width is exactly L, hence L>=3. At the next original column, write a=q1 and c=carry(q,L-2). The opposite transition gives1=(a+c)/10; the target second coefficient is a%10+(a+c)%10. If a<=10, then a is9 or10 (with c in0,1); the target coefficient is respectively9,0,or1. The source uses only the corresponding22-case ordinary kernel-decision certificate on Fin11 and Fin2 and records the weaker bound<=9.

## Growth final step

The original outer emission is q0%10+1=3, and the terminal carry is1. With q0<=18 and original top recurrence, q0=12. Its low carry at1 is1. The target width is L+1, so L>=2; no unjustified L>=3 condition is imposed. The original delayed digit at this boundary is (12+b)%10 for b=carry(q,L-1)<=1. Thus the next second coefficient is (q1+1)%10+(12+b)%10<=9+3=12. This bound retains the actual delayed emission and does not replace b with an independent port.

## Why the extra ancestor matters

Take canonical rows for n, step(n), step^2(n), of independent widths K,L,W. The middle row q is columnSum(e,L). Existing representation_next and canonical_columns_agree identify its actual output with the SAME final canonical row. In the nongrowth branch, its width L>=3 and outer coefficient1 allow the already accepted canonical_output_support theorem to be applied to the earlier SAME transition n -> step(n). That theorem gives q1=0 or q1<=10. Hence the conditional raw bound applies. In the growth branch no new ancestry assumption is needed. Consequently the final second coefficient is always<=12. The actual196 wrapper keeps literal times t,t+1,t+2 with all supplied canonical representations.

The immediate exact exclusion of final head3,13 is directly relevant to the frozen SevenHead inverse classification: its target7,6 admits a nongrowth source3,13 or a growth source16,9. Once the3,13 source has two genuine predecessors, that nongrowth branch is impossible. This packet does not silently assume those two extra predecessors, and does not yet add a SevenHead consumer or alter that frozen source.

## Scope and dependencies

The four public types are outer_three_predecessor, canonical_outer_three_second_le_twelve, actual196_outer_three_second_le_twelve, canonical_three_thirteen_excluded. Imported audit statements reproduce all original binders and apply them by name. The only imports are the already accepted OuterOneSupport and RunAncestry; their exact six-module dependency/source receipt intake is reused from the complete ThreeTen packet at6d0c6ee3/b90d57ca. No accepted theorem is reproved. The local outer-carry analysis overlaps elementary formulas in the currently UNCOMPILED ThreeTen attempt, whose frozen source is left unchanged.

A narrow local and current-main GitHub search for outer_three, three_thirteen, and outer3 second found no matching lemma. Serotine3612 asks existing owners to identify any unpublished counterpart; the precise implementation claim is p196-generic-outer-three-second-bound-two-ancestors-r25. This search is not an exhaustive novelty certificate. The specialized10176 third-coefficient ancestry belongs outside this packet.

P196 remains unresolved. This is a necessary head restriction under explicitly supplied real predecessor rows, with no arbitrary inverse realization, first-hit claim, or hidden clock hypothesis.
