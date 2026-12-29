# Complete forward coefficient families through original phase17

**LEAN-VERIFIED:** 13 new modules /37 audited endpoints. Compilation, official kernel replay, independent semantic review, and the unchanged repository gate passed.

## Three certified families

This result publishes the shared Lean dependency closure for three forward constructions in the original N76 fixture. Each statement concerns full coefficient words, with every coefficient in the free list bounded by18. These coefficients need not be single decimal digits. All acceptance conclusions use the unchanged `mwedgeOK 10 (localEdge ...)` checker.

The initial word is `incomingTail 16 5 K`, namely `[8,16]++K++[5]`.

| Family | Exact inner word `K` | Original accepted phases | Width18 specialization | Number of complete width18 words |
|---|---|---|---|---:|
|Earlier leading11 extension|`[11,10,12,10]++B++[3,9,10,4]`|7–16|`B.length=7`|11|
|Changed compatible11 prefix|`[11,11,17]++B++[3,9,10,4]`|7–16|`B.length=8`|11|
|Refined compatible11 suffix|`[11,11,17]++C++[1,2,3,9,10,4]`|7–17|`C.length=6`|12|

The shared words are the complete outputs of the established `tailOut`, `tailTenOut`, `oddNineOut`, `oddThirteenOut`, and actual `nextSeam` definitions. Every junction is an equality of the entire word. No independently chosen carry bits, separately compatible ports, or freely supplied later words appear in the final theorems. The length conditions are used only for the width18 corollaries, not for acceptance itself.

## Shared phase16 continuation

`PhaseSixteenFromTwelve` proves original phase16 acceptance for every bounded word ending10. The complete phase16 window equals the phase12 window with its first coefficient incremented: the actual inlets remain0 and1, while the high-left coefficient changes from `2+e` to `3+e`. The source is nonempty, so the increment concerns the retained part, with discarded right coefficient2 still explicit.

`TailFifteenSuffix` proves that the earlier leading11 family reaches such a bounded phase16 source. Its actual phase14 suffix `[w,10]`, with `12≤w≤15`, gives a phase15 terminal coefficient `w-8` between4 and7. That coefficient clears the actual low carry. The full phase16 output input therefore ends10. `LeadingElevenSixteen` connects this to the previously published original7–15 construction on the same words.

## Changed left prefix

The second family changes the inner prefix to `[11,11,17]`. Its actual left propagation is

```text
Q10: [5,17,17,n], n≤3
Q11: [11,13,16]
Q12: [4,8,x], 13≤x≤14
Q13: [6,12,y], 12≤y≤13
Q14: [13,5,z], 5≤z≤8
Q15: [11,9,q], 10≤q≤13
```

Every displayed prefix belongs to a complete word with a retained remainder. Bounds on intermediate remainders are taken from the independently established original checks10–14 before the phase15 argument is applied.

`PhaseFifteenInward` uses the actual reverse normalization exit of the source remainder. The third coefficient `q≥10` forces that inward exit1. The complete phase15 window is `3 :: fifteenInwardOut (...)`; the discarded left3 is retained in the proof. The unchanged right-suffix calculation forces the actual low exit0, so the output is a bounded word beginning0 and ending10. This supplies original16 via the shared terminal10 theorem. The label compatible11 does not assert an earlier predecessor.

## The extra phase17 edge

The third family refines the free part to `B=C++[1,2]`. Its new right arithmetic preserves the dependence between coefficients produced by the same normalization carry. The exact suffix progression is:

| Source phase | Complete retained right suffix |
|---|---|
|10|`[3,14,0,1,1,4]`|
|11|`[8,5,1,2,5]`|
|12|`[z,10,2,4,10]`, `16≤z≤17`|
|13|`[s,3,6,5]`, `8≤s≤9`|
|14|`[w,v,12,10]`, with either `16≤w≤18, v=6` or `w=9, v=7`|
|15|`[p,r,4]`, `13≤p≤17`, `9≤r≤10`|
|16|`[q,9,10]`, `q=1` or `q=9`|
|17|The actual final normalization carry, hence0 or1.|

The original phase15 left crop is applied only after the full window is known. Its preceding prefix has length at least1, so the stated suffix survives even at the shortest free-prefix length. At phase16, the complete window is `E++[c,2]`: the actual carry `c` remains in the output, while2 is the discarded border.

The same complete phase16 source begins0, so its actual successor begins3. The left and right equalities therefore give the actual phase17 source `3 :: (R++[z])`, with bounded `R` and `z≤1`. These boundary coefficients force both genuine phase17 normalization exits0: the final small coefficient clears the low inlet1 normalization, and the final literal3 clears the reversed high inlet0 normalization. The complete window is `oddNineOut Q17 ++ [4]`. The actual discarded right4, prefix guard, and suffix guard are checked before acceptance is concluded.

`compatible11_eleven_original_edges` appends that original17 edge to the existing ten checks7–16. `compatible11_eleven_width18` derives the twelfth width from the accepted original17 edge.

## Reuse, registration, and limits

The package contains13 new modules and37 endpoints, with two registry roots: `LeadingElevenSixteen` and `CompatibleElevenSeventeen`. Their exact recursive closure contains each shared helper once. It imports the already published `N76Leading11Chain.LeadingElevenAssembly`, `N76Leading11Chain.PhaseFifteenReset`, and `N76TenEdgeChain.TailFivePhaseFourteen` externally.

The phase16 group contributes3 modules/8 endpoints; the changed-prefix group contributes4/13; the phase17 refinement contributes6/16. Existing original7–15 arithmetic, terminal39104 right propagation, actual frames, normalization interfaces, original checker equivalence, and width transport are credited reuse. New claims are the indicated phase16 extension, changed-prefix propagation with an actual phase15 inward reset, and coupled suffix refinement supplying phase17.

These are forward finite-path constructions. They assert no predecessor before7, no phase18 acceptance, no closed76/228 seam, and no ordinary196 membership, exclusion, or P196 decision.

## Retained verification

All13 final source modules have a successful source-matched Lean build and official kernel replay:26 successful checks. Five failed preliminary builds are retained separately: one phase16 append-cancellation elaboration, two changed-prefix arithmetic elaborations, and two phase17 normalization/window elaborations. No failed source is counted as successful evidence.

Six endpoints use standard `Classical.choice` in addition to `propext` and `Quot.sound`; the other31 use only the latter two. The three independent reviews are SHA256 `1dbce696902577e7a224e81ff189a4eb75c21bd52cfb8d3a09af4074937d0109`, `8eb25d9830f6dcb52b5f4d2d2b1541a9773a5e8c012045d72f4589650c3dc8e7`, and `69698544b14f1a31505fe60e2f44213e2b2f224e9b824eabf1f58d823897c3cf`. Their enumerated pin coverage is retained without replacing it by larger historical counts.

The candidate relocates imports only. Proof bodies, theorem names, namespaces, source snapshots, receipts, and failed attempts remain unchanged. Its registry, source hash manifest, and verification bundle record the exact closure and axiom lists. Independent candidate review and the unchanged public gate have now passed; their exact receipt is recorded below. No new proof build, replay, solver invocation, or public repository edit was made during packaging.

## Original repository gate

`python3 tools/verify.py --changed f7b797903ad537df67e2853a3f2a79e3e93c6eb3` passed: 13 builds/13 fresh official kernel replays/37 audits;77.515936seconds wall,76.375327seconds CPU,508752KiB peak RSS,one CPU/8GiB. Source and registry bytes match the frozen reviewed candidate.
