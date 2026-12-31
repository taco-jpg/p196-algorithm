# Whole actual [12,7,4,13] exclusion candidate

Status: SOURCE_ONLY_UNCOMPILED. No Lean invocation, elaboration, kernel replay or axiom audit has run. P196 remains open. These are proof sources and retained computational evidence, not established Lean theorems.

## Exact new claim

For an actual canonical orbit196 row of width at least4, column-sum prefix [12,7,4,13] is impossible. The three public statements are in API.json and each has six ordered explicit callers. A direct wrapper eliminates z=0,r=1,a=0,b=0,c=1 of the original PZeroActualSource.

The proof reuses accepted CP152 ancestry, preserving the same maps. Starting from A=[12,7,4,13], the three accepted nongrowing predecessors are E=[6,3,12,6], F=[3,1,16,w], D=[1,10,17,v], all with the same width. Their original five-column forward maps force v=10 and the fifth coefficient of D to be14,15 or16. The accepted growing predecessor of this SAME D has G=[10,18,8+9u,x], u<2, width one smaller. Its accepted nongrowing predecessor has H=[5,9,4+4u,W]. The original H->G->D five-column maps force the fifth coefficient of D to be at most12. These two requirements contradict each other.

A width4 A is excluded by first/fourth reflection. A width5 D is excluded because its central column-sum17 must be twice a decimal digit. Thus G and H have width at least5; no missing fifth coordinate is treated as a genuine column. All cuts are the actual DecimalDigits.carry(q,width-5), on the exact maps supplied by the accepted predecessor theorems. No terminal11/14 guard or pending fourth-classifier import is used.

## Prior-art reuse and evidence

The accepted e45cc558 / 2be9d824 / e3a72067 predecessor sources and original PASS receipts are recovered at5800ed8ea69fba53171fb47ddf35dda9f9c5f4f1, research/checkpoints/actual196-pzero-azero-old-companion-reuse/recovery. FinalF image_five and Agent104 ActualPrefix are accepted imports. The superseded d956 ancestry draft is not imported.

SELECTED_EVIDENCE.json contains the20 retained outgoing matches and152 complete incoming matches, without recomputation of the original forward tables. INCOMING_FIVE_DATA.json preserves the2814 previously computed distinct original forward evaluations and their exploratory joins. The older outgoing table remains at3e2757b42ac734ef9bb80483b9f25be7009a711b/research/checkpoints/actual196-pzero-azero-ancestry/source-only/THREE_NG_FORWARD_DATA.json.

Correction: the earlier suggested incoming fifth range9..11 was an intersection with outgoing histories. The unconditional incoming matches give1..12. Only the valid unconditional upper<=12 appears in the new source. IncomingFivePreparation.lean is an unrun Lean version of the original-forward data preparation.

The two finite proof obligations each range over2888 assignments and use original forwardPrefix with decide, not native_decide. The source has no sorry, admit or new axiom. Existing accepted proofs/objects were not recompiled or replayed. Live refs and the verified main build are unchanged.
