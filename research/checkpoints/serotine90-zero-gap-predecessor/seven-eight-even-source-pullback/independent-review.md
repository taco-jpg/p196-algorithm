# Independent source/API review — original-source centre pullback V2

## Verdict and exact reviewed source

SOURCE-ONLY PASS for corrected source 6b0dd5991e890947ad9fa19cb0c1b86af07b55d3, 16214 UTF-8 bytes.

Module: P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback.
Sole import: P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre.
Ordered audits:
1. physical_even_source_centre_pair
2. physical_four_marker_seven_eight_original_source_centre

This review inspected the entire corrected source and exact public dependency interfaces. It did not invoke Lean, Lake, Python, a workflow, an artifact payload download, or a ref mutation. The imported 43b source and this new source still require their own actual canonical acceptance; source review is not a substitute for it.

## Source identities and protected interface

V1 is preserved at152a32d9fd3eeee8cb6d7eb82580ac7b1bf5b1a6 (11115 bytes). Initial V2 e7688f8869b48ffee1c89304eb63170c3636f50f was reviewed in full and contained one concrete projection error, corrected below. The author’s reversible V1/V2 delta18afe050d20d3be432c80ea70d520b8440048887 was mechanically checked in both directions.

The corrected source differs from e768 at exactly one scoped destructuring pattern. Both public theorem headers are byte-identical toV1. The entire first central-pair theorem, including its proof, is byte-identical toV1. Imports, options and the two audit commands are unchanged.

The second public header is also mechanically equal to the parent43b wrapper header after renaming and appending only its final conditional OriginalSourceCentreData field. It preserves all prior actual rows, hypotheses, growth facts, first-exit witness and parent conclusions. The new witness has20 fields including v; no second existential witness is selected.

OriginalSourceCentreData retains its four earlier conjuncts and appends j+5<=v. Its older nondivisibility conditional is now projection .2.2.2.1; the new spacing is .2.2.2.2. The wider source theorem names remain unchanged while the uncompiled predicate is strengthened explicitly.

## Concrete defect found and repaired

In private second_boundary_scalar, the F8 SourceEntranceSupport branch originally used:

obtain ⟨hF, _, _, _, _, hB, _, _⟩ := height

That selects its sixth field, D=1. The required B=7+9*t formula is the seventh field. The corrected pattern is:

obtain ⟨hF, _, _, _, _, _, hB, _⟩ := height

The F7 branch correctly keeps its sixth-field B=9*(D+t) projection. The corrected source readback was compared against this exact one-pattern replacement; reversing it recovers e768 byte-for-byte. The author also corrected the corresponding notes from “sixth in both branches” to F7 sixth/F8 seventh. No mathematical statement or other proof line changed in this repair.

## Exact dependency/API inspection

The review used:
- Foundation source8a865176625283648a8a20dd2411ed77670eb0a2, including Admissible, folded_carry_transition, carry_bounded, column_equation, even_center_overflow and next_column_overflow_interior.
- Accepted repaired EntranceLift5e275844ffce91c2c351afef626d49c78da8f501, especially the exact10-parameter SourceEntranceSupport predicate.
- GrowthNineStrip5ab04561709f040773e628adc1b136dac55ef259, freshly read for its public source strip and closed carry-cut signatures.
- Parent EvenSourceCentre43b9979be30e87c7f36784327d982ad8711d1b3d, including EvenSourceCentreLift, EvenSourceCentreData and the exact parent wrapper.

No hidden private helper is imported or presumed public. All referenced declarations are available transitively through the sole parent import. DecimalDigits.output is explicitly qualified, avoiding the earlier unrelated name-resolution failure.

## Central-pair theorem

For L=2*v and v>0, Admissible symmetry gives q(v)=q(v-1) at two valid indices. The incoming actual carry at v-1 is bounded by1 and q(v)<=18.

The narrow binary_centre_carry_stable proof establishes
(B+(B+a)/10)/10=(B+a)/10
for B<=18 and a<=1. The B=9 case is included: both possible incoming bits remain valid and stable. This yields the literal actual equality carry q(v+1)=carry q v, with no guessed inward port.

The accepted even_center_overflow API at width2*v gives
g(v)=2*DecimalDigits.output q v.
The actual column equation, after the stable carry substitution, gives
output q v+10*carry q v=q(v)+carry q v.
The resulting q(v)=g(v)/2+9*carry q v is exact over Nat. The proof retains the same original q and terminal growth carry; no numerical realization or alternate history is introduced.

## First shortest-boundary exclusion

The parent witness gives j+2<v. Under the temporary v=j+3 equality, source symmetry identifies q(j+2)=q(v), and carry q(j+3)=carry q(v).

F7 Entrance support gives q(j+2) in{0,9,18}; the parent correlated centre lift restricts g(v) to{8,12,14,16}. Substitution into the exact central-pair equation contradicts either actual carry bit.

F8 Entrance support gives q(j+2)=7+9*carry q(v); the parent lift gives g(v) in{4,6,16,18}, also incompatible with the same central-pair equation.

This proves j+4<=v without a divisibility premise.

## Added v=j+4 exclusion

The new proof keeps the same parent witness and assumes v=j+4 only inside its contradiction.

At i=v-1, the actual Foundation overflow equation is
g(v-1)+10*(carry q v+carry q(v+2))
 =q(v-1)+q(v-2)+carry q(v-1)+carry q(v+1).

All index equalities are supplied by the narrow second_source_indices helper:
L-(v-1)=v+1;
L-(v-1)+1=v+2;
v-2=j+2;
v-1=j+3;
L-(j+2)=v+2.

The larger houterIndex rewrite precedes hback, so rewriting L-(v-1) does not destroy the required L-(v-1)+1 match. Actual source symmetry, the central carry equality, and the existing Entrance t=r identity then produce
g(v-1)+9*T=g(v)/2+q(j+2),
where T=carry q(v-1)=carry q(j+3). No independent carry is substituted.

The same actual g has W=2*v+1 and remains Admissible by normalization. Entrance supplies the public GrowthNineStrip seed g(j+1)=11 or12, corresponding to r=F-5 in{2,3}. The retained e-nine strip is exactly its emitted nextColumns g W interval. At v=j+4 the last source phase has offset2, so the public theorem gives
g(v-1)=(F-5)+9*carry g v.

In F7, this phase restricts the parent lift to g(v)=8. Correctly projected Entrance support gives q(j+2)=9*(D+T). The actual source equation requires g(v-1)=4+9*D, while the strip requires2+9*carry g v. Their residues disagree.

In F8, this phase restricts g(v) to16 or18. Correctly projected support gives q(j+2)=7+9*T. The source equation requires g(v-1)=15 or16, while the strip requires3+9*carry g v. Their residues also disagree.

The contradiction helpers use small linear Nat contexts, not a new transition table or full physical-context enumeration. Combining the retained j+4<=v with v!=j+4 gives j+5<=v. The extra spacing remains conditional on the original-source geometry L=2*v.

## Conditional coefficient conclusion

The parent EvenSourceCentreData nondivisibility conditional is used exactly as given. Under explicit not(3 divides value q L), its allowed branch pairs reduce g(v) to{4,8,14,16}. The actual central-pair equation and actual carry bit give
q(v) in{2,4,7,8,11,13,16,17}.
This is a necessary restriction, not a sufficiency or occurrence claim. The proof does not silently impose the nondivisibility premise on the two spacing exclusions.

## Final scope assessment

No actionable source/API issue remains after the single F8 field repair. The proof preserves actual source/target widths, the original first-exit witness, all earlier correlated ports, and the exact forward rows. It introduces neither a new original196 wrapper nor an orbit invariant, graph census, generic converse, or global centre exclusion.

Native executions:0.
Artifact payload acquisitions:0.
Ref/source mutations by this reviewer:0.
Independent review status:PASS, canonical Lean acceptance still pending.
