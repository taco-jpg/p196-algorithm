# General phase10 head6 obstruction

**LEAN-VERIFIED:** 1 new modules /1 audited endpoints. Compilation, official kernel replay, independent semantic review, and the unchanged repository gate passed.

## Result

`N76FlexibleCaps.head6_no_six_original_edges` excludes the conjunction of six original `mwedgeOK 10 (localEdge ...)` checks at phases10–15 for every complete phase10 word `6 :: A`, with arbitrary remainder `A` and arbitrary final target `Y`.

The shared words in the theorem are exactly

```lean
Q10 := 6 :: A
Q11 := nextSeam 10 Q10
Q12 := oddNineOut Q11
Q13 := nextSeam 12 Q12
Q14 := oddThirteenOut Q13
Q15 := nextSeam 14 Q14
```

The excluded conjunction contains the original edges `Q10→Q11→Q12→Q13→Q14→Q15→Y`. The theorem has no separate coefficient bound, width, second-coefficient, right-tail, or carry premise. In its contradiction proof, the first five original acceptance statements supply the necessary coefficient bounds for the successive complete words.

## Actual prefix propagation

Under those first five checks, the source heads satisfy the following necessary ranges. Each transition uses the actual normalization of the complete remaining word.

| Source phase | Retained source head | Reason for the next head |
|---|---:|---|
|10|6|Actual reverse inlet1 exits0 after the head6; the original high-left port is6.|
|11|12|The next retained head is `5+e`, with `e` the actual bounded reverse exit.|
|12|5–6|The previously proved `phase12_small_prefix` gives head `h+2`.|
|13|7–8|The zero-inlet odd calculation gives `2*h+e`, where the actual exit `e≤1`.|
|14|14–17|Actual reverse inlet0 exits1 after the head; the original high-left port is8.|
|15|12–15|The head is `a%10+8`; the published original phase15 left-cut restriction requires11.|

The last two requirements are incompatible. Even-step prefix extraction first retains the complete physical middle window, then applies the original `nextSeam` take/drop. The proof does not substitute a free port or assume that a cropped word is accepted.

## Scope and reuse

The new statement covers every phase10 remainder after the literal head6. It reuses `phase12_small_prefix` from `P196.Boundaries.Seam76.TenEdgeLimit.LeadingTenTransport`, the original frame table, normalization digit/carry bounds, accepted-source bounds, and the phase15 head11 restriction from `P196.Boundaries.Seam76.MovingCutPorts.PhysicalLeft`. The short list/window extraction helpers follow the existing transport method; they are not a new encoding or solver algorithm.

This is a conjunction obstruction. It does not assert that one selected earlier edge always fails, nor that phase15 fails without the preceding original checks. There is no head13 specialization, accepted-cycle exclusion, ordinary196 conclusion, or decision of P196.

## Lean evidence and publication status

The one new module is [HeadSixBarrier.lean](../../../lean/P196/GeneralHeadSixBarrier/HeadSixBarrier.lean). Its sole registered endpoint is `N76FlexibleCaps.head6_no_six_original_edges` in the unchanged `N76FlexibleCaps` namespace.

The final source has one successful Lean build and one successful official kernel replay. Their source snapshots are byte-identical to the frozen source. Both succeeded on the first attempt, with no failed attempt for this module. The endpoint depends only on `propext` and `Quot.sound`. Existing checks used one CPU, an8GiB address-space limit, and1200s CPU/wall limits; their combined wall time was3.328526392s, combined CPU time3.289037s, and maximum peak RSS464664KiB.

The independent semantic review is `head6_barrier_semantic_review.json`, SHA256 `1ce0028603cdf40dda519e441ba621e4ad03a8e25067e38d04d18914408d77d9`. It checks294 enumerated pins and distinguishes that coverage from the author's unenumerated historical673 count. The new bundle retains the review, exact source, successful receipts/logs/snapshots, and the already retained parent evidence.

The publication candidate changes only the private `LeadingTenTransport` import to its existing canonical public module. Proof bodies and namespaces remain byte-identical. The registry contains one module and one endpoint; previously published dependencies are imported externally. Independent candidate review and the unchanged public gate have now passed; the exact gate receipt is recorded below. No proof build, kernel replay, solver invocation, or public repository mutation was performed during packaging.

## Original repository gate

`python3 tools/verify.py --changed 5bdc98627ad2b073165ffe9d3736b9ac7bb223f0` passed: 1 builds/1 fresh official kernel replays/1 audits;42.801674seconds wall,42.383954seconds CPU,479868KiB peak RSS,one CPU/8GiB. Source and registry bytes match the frozen reviewed candidate.
