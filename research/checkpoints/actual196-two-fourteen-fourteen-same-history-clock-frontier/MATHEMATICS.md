# Actual-clock frontier checkpoint

Status: SOURCE_ONLY_UNCOMPILED_PARTIAL. No compiler was run. These proof terms are proposed Lean results, not accepted theorems.

## Completed actual work

The first full endpoint takes an actual canonical row at clock k, width W>=5, with folded prefix [9,16,3,15]. It constructs the same actual predecessors at clocks k-1, k-2, k-3 and k-4. The first three widths remain W and their prefixes are [4,18,1,7], [2,9,0,13] and [1,4,10,6]. The last width is W-1, its growth carry is one and its prefix is [10,3+9*u,16,9] for u<=1. Every canonical statement, admissibility condition, nextWidth identity, all-column nextColumns map, and low/high carry array is in the explicit endpoint type. The last clock is strictly smaller than k.

The second full endpoint takes an actual canonical [4,18,5,13+4*h] row with h<=1 and W>=5. Its same-width nongrowing predecessors at k-1 and k-2 have prefixes [2,9,2,16+2*h] and [1,4,11,7+h]. Again all full maps and four-cut carry histories are retained. This is a uniform-width actual-history reduction, not a finite-width bound.

## Relation to retained B history

The source-reviewed full B=[2,14,14,c<=1] parent has r@(k-3)=[9,16,3+9*v,6+9*h]. When v=0 the retained selection gives h=1, so the first endpoint applies to this SAME r. When v=1, the full parent already provides a@(k-4). If a is nongrowing, its prefix is [4,18,5,13+4*h], so the second endpoint applies to this SAME a. The growing a arm remains [18,7+9*b,5+9*b,1+9*z-h] with all prior constraints.

The complete expanded parent extension is the active unfinished step, not silently omitted as a completed deliverable. The current checkpoint preserves the actual two generic Lean proof terms and their full imported examples.

## Exact open return

The retained 3/10/14 continuation, refined by the source-reviewed repaired SmallFourthIncoming module, yields an earlier B row in its u=0/e=1/a7=1 arm. The fourth-small refinement remains native pending; accepted NongrowingSelection alone does not supply it. This supplies only one direction. A uniform actual-clock induction still needs a full-history return or exclusion for:
1. the actual growing [10,3+9*u,16,9] frontier at B clock k-7 and width W-3;
2. the actual nongrowing [1,4,11,7+h] frontier at B clock k-6 and width W-2;
3. the retained actual growing [18,7+9*b,5+9*b,1+9*z-h] frontier at B clock k-4 and width W-3.

No such return has been proved. The other accepted 3/10/14 branches must also remain in any proposed closed family. Local or projected incoming rows do not establish actual196 occurrences. No unbounded projected-graph search was undertaken.

## Provenance and recovery

Utilities and the first three v0 inverse calculations reuse the pinned ZeroBranchWidth source. Their private visibility requires local literal reuse; this work claims the new complete arbitrary-width actual-history endpoints and the v1 nongrowing continuation, not the reused elementary calculations as new mathematics.

One tool runtime replacement cleared volatile assembly state. Published reviews remained intact. The pinned suppliers were recovered from ordinary immutable GitHub text, and this source checkpoint was created before resuming the full-parent assembly. No original evidence, native process, ref mutation or workflow action occurred. Fixed7 is unchanged.
