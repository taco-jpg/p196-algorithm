# Original source centre pullback V2: two shortest boundaries

Source-only complete Lean draft: 6b0dd5991e890947ad9fa19cb0c1b86af07b55d3.
V1 remains preserved at152a32d9fd3eeee8cb6d7eb82580ac7b1bf5b1a6.
Authoring direction6763 continues the parent-owned6751/6701 lane.
The source has not been compiled in this task. Native acceptance is pending.

## Exact scope

Module:
P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourcePullback

Sole import:
P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenSourceCentre

Ordered audits remain:
1. physical_even_source_centre_pair
2. physical_four_marker_seven_eight_original_source_centre

The imported43b9979be30e87c7f36784327d982ad8711d1b3d source and its separate frozen gate are unchanged. This source introduces no new import, graph table, word search, global invariant, or actual196 membership assertion.

## Preserved statements

The entire first central-pair theorem, including its proof, is byte-identical toV1. Both audited theorem headers are byte-identical toV1. All20 fields of the same-v wrapper are retained.

OriginalSourceCentreData preserves:
1. carry q(v+1)=carry q v;
2. q v = nextColumns q L v /2 +9*carry q v;
3. j+4<=v;
4. the conditional complete-value nondivisibility centre coefficient set.

It appends a fifth conjunct j+5<=v. The older fourth conditional is now projected by .2.2.2.1, and the new spacing by .2.2.2.2. No previously accepted consumer of this uncompiled predicate is modified.

The original conditional coefficient set stays:
qv in{2,4,7,8,11,13,16,17} under not(3 divides value q L).

## New actual-row argument

The previous proof already excludes v=j+3. To strengthen its j+4<=v result, assume v=j+4 temporarily, retaining the exact same q,g,e,j,v, actual growth clocks and nine strip.

Let B=q(j+2), C=qv, T=carry q(v-1), c=carry qv, D=carry g(j+3), G=gv.

At i=v-1, with L=2v, the original physical overflow equation is:

g(v-1)+10*(carry qv+carry q(v+2))
 =q(v-1)+q(v-2)+carry q(v-1)+carry q(v+1).

The new source does not replace these by independent bits. It uses:
- source symmetry q(v-1)=qv;
- the unchanged central-pair result carry q(v+1)=carry qv;
- actual SourceEntranceSupport.t=r, where j+3=v-1 and L-(j+2)=v+2;
- the unchanged central relation C=G/2+9c.

After exact literal-index normalization and cancellation:
g(v-1)+9T=G/2+B.

The accepted public GrowthNineStrip theorem is applied to the same actual g and emitted e strip. Its seed comes directly from the existing SourceEntranceSupport: g(j+1)=11 whenF7 and12 whenF8. At v=j+4, the final open-strip phase is even, so:
g(v-1)=(F-5)+9*carry g v.

F7:
The existing centre-fibre predicate at phase2 givesG8.
SourceEntranceSupport givesB=9(D+T).
The actual source equation forcesg(v-1)=4+9D, whereas the strip forces2+9*carry g v.
These are incompatible modulo9, expressed by a small linear Nat omega proof.

F8:
The existing centre-fibre predicate at phase3 givesG16or18.
SourceEntranceSupport givesB=7+9T.
The actual source equation forcesg(v-1)=15or16, whereas the strip forces3+9*carry g v.
Again the residue contradiction is immediate.

Thereforev cannot equalj+4. With the retained j+4<=v, the new conclusion is j+5<=v, without any divisibility assumption.

## Source details and protection checks

The houterIndex rewrite L-(v-1)+1=v+2 precedes hback L-(v-1)=v+1, preventing the smaller rewrite from destroying the larger matching expression. All local g/e aliases remain the original rows.

The new hsource B-form projection is the sixth component in the F7 branch and the seventh component in the F8 branch. The F8 sixth component is D=1. The original shortest-boundary proof continues to use its original B-set/B-form projections.

Only private narrow arithmetic/index helpers and one proof block were added. The complete exact replacement delta reconstructsV2 fromV1; reversing it recoversV1 byte-for-byte. Imports, options, public audit names and the complete central-pair proof are protected.

Meaningful partial helper checkpoint:
5d5a150ed3540e59eeb07eb5fb1441370e531542.

Bounded prior algebra review:
196c9868c42c878ceb90522353fd7b16470a9620.

No native execution, artifact payload download, ref mutation or public coordination post was performed by this child.

## Bounded peer correction

The initial e768 draft selected the F8 sixth component instead of the seventh. Peer review identified this exact typing defect before native execution. The corrected source changes only that extraction line; a scoped inverse reconstructs e768 byte-for-byte. The earlier 18afe delta still records V1 to the initial V2, and the separate correction record supplies this single final change.
