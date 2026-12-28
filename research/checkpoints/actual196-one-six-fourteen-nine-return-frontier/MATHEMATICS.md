# Task40 — exact actual return from [1,6,14,9]

**Status:** complete proposed Lean source, SOURCE_ONLY_UNCOMPILED. Returned author checks pass **200/0**. This packet has no independent source/API approval 和 no native acceptance. It does not resolve P196.

## Result carried by the source

From a Canonical row of orbit196 with exterior [1,6,14,9] at(k,W), W>=5, the proposed proof first derives W>=8. It then selects the SAME growing predecessor [10,5,9,0] at(k-1,W-1), with low carries [0,1,0,0,0] 和 reflected carries [1,0,0,0,t], t<=1. The terminal t is retained; overlapping carry indices at small widths remain identical indices of the same array.

Both subsequent histories are present in the full endpoint:

| Arm | Row | Literal actual clock | Width | Low carries | Reflected carries |
|---|---|---|---|---|---|
| Common G | [10,5,9,0] | k-1 | W-1 | [0,1,0,0,0] | [1,0,0,0,t] |
| First wrap | [5,2,9,10] | (k-1)-1 | W-1 | [0,0,0,0,1] | [0,0,1,1,0] |
| First wrap return | [2,11,9,4] | ((k-1)-1)-1 | W-1 | [0,0,1,1,0] | [0,1,0,0,1] |
| Other arm | [5,2,14,9] | (k-1)-1 | W-1 | [0,0,0,1,1] | [0,0,1,1,1] |
| Second wrap retained | [2,11,6,9] | ((k-1)-1)-1 | W-1 | [0,0,1,0,0] | [0,1,0,1,1] |
| Other return | [1,5,13,9] | (((k-1)-1)-1)-1 | W-1 | [0,0,0,1,1] | [0,0,1,0,0] |

Each actual row retains its complete Canonical 和 Admissible witnesses, overflow, nextWidth, all-index nextColumns join, 和 strict earlier clock. These are conditional necessary histories, not assertions that any listed row occurs.

## Why the growing predecessor is selected

Canonical reflection excludes width5 because the second 和 fourth columns would coincide, excludes width6 because the third 和 fourth would coincide, 和 excludes width7 because its central fourth column9 must be even. Outer1 then forces a growing predecessor.

The literal Task32 third-column lemma preserves both possibilities: source third9 with a=b=c=0, or source third18 with b=1. In the regular third18 case, the fourth cell forces source fourth9*c. The exact Task33 actual [10,5,18] 和 [10,14,18,9] cuts eliminate two arms. The new actual [10,14,18,0] cut eliminates the remaining arm by retaining its SAME NG [5,7,9,0] predecessor.

The physical [5,7,9,0] obstruction checks both incoming widths. Its growing arm has a reflected fourth contribution at least6. Its nongrowing arm reaches low carry1/high carry0 before fourth output0, which is inconsistent with the paired-cell equations. No projected row is treated as actual.

## Both wraps are necessary

For NgCell x 0 1 9 a b, the exact rows include x9/a0/b1 和 x14/a1/b1. This split occurs first at the incoming [10,5,9,0] third cell 和 again at the incoming [5,2,14,9] fourth cell. A preliminary unique-x14 assumption was rejected before the return source was written.

The first branch passes through [5,2,9,10]. Its next third cell has x4/x9 alternatives. The x4 arm reaches the SAME actual [1,5,12,2], contradicting the existing Task19 fourth>=7 theorem. The other arm has fourth4: NgCell x 1 0 10 uniquely forces x4/a0/b1. An x9 candidate satisfies the low carry 和 emission but fails the high quotient, so fourth9 is not retained there.

In the second branch, [5,2,14,9] gives [2,11,6,9+5*v]. Its next actual row starts [1,5,13]. The new incoming lower bound proves fourth>=8. The regular v1 case would give fourth6; v0 retains fourth4/9, of which only9 meets the bound. Thus the second wrap survives as [1,5,13,9]; it is not deleted.

## Exact interfaces 和 composition

Seven full source/imported types have raw byte lengths197,211,207,224,1139,3894,5455, with caller counts7,8,8,9,9,9,9. API_BINDINGS.json contains all four complete full/raw maps.

The final endpoint retains the complete1139-byte growing incoming type 和 appends the complete standalone [10,5,9,0] return conclusion. TYPE_EXTENSION.json preserves the full4316-byte extension, its inverse, 和 the simultaneous capture-avoiding substitution of actual clocks, width 和 bound row names. No parent field or return witness is dropped.

The direct imported interfaces are the Task19 actual [1,5,12] lower bound 和 the two Task33 actual cuts. Their whole source/audit types 和 caller order are retained in DIRECT_TYPE_BINDINGS.json. Twenty-eight private donor declarations are literal. One private unused a-bound name is changed to _ha, preserving its proof body, consistently with the measured Task16 unused-variable repair.

## Execution boundary

The minimal unaccepted Lean closure is five modules/nineteen full endpoints: current repaired Task16, Task32, Task33, Task19, 和 this Task40 module. Task26, Task27 和 Task37 provide copied private declarations, not additional Lean imports. The current Task16 genuine is the corrected standard-status report2c3e9b52/finald8d2c180, not the superseded generic-PASS report.

If the separate Task16/32/33 gate succeeds, the residual closure would be Task19 plus Task40, two modules/twelve endpoints. That is conditional planning, not present acceptance. No accepted proof was replayed 和 no object, original log, workflow or ref was acquired or changed.

## Remaining mathematical ports

The source leaves the exact actual [2,11,9,4] 和 [1,5,13,9] returns unresolved. They have different preceding clocks. A uniform induction requires further actual-history transitions or exclusions for those ports. No terminal impossibility, finite-family closure, orbit entry or global conjecture claim is made.

The partial five-endpoint checkpoint2f61a614 survived a runtime reset; the current complete source is c98210b57c7b59cdc626d7214853231d6beef793. All first five public proof bodies are unchanged. AUTHOR_INPUTS.json preserves the full source, audit, complete ordinary supplier/donor records, exact types, corrections 和 reproducible checker input.
