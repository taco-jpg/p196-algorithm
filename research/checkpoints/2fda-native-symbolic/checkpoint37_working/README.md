# P196 — checkpoint37

P196 remains unresolved. The accepted registry is unchanged: **316 exact source/object pairs**, **152 post-v13 modules**, 和 **381 audited endpoint symbols**. This increment preserves five new independently reviewed Lean sources, two reviewed source repairs, the actual original05 failures, 和 the sole original06 activation.

The source catalog contains **58 pending modules / 142 printed endpoint symbols**. Two modules have complete original compile/replay/imported-audit records; their original artifact admission is still pending. Source review alone does not upgrade a theorem.

## Mathematical source additions

| Module | Restriction on the same original positive304*k returned family | State |
|---|---|---|
| [EightBulkTwoOneEighteenExclusion.lean](sources/P196/NeutralNineCap/EightBulkTwoOneEighteenExclusion.lean) | Excludes full/cap suffix `[2,1,18,12,1,4]`. Closing bounds the preceding coefficient by6; the same actual opening prefixes require incompatible carries. | Independent source/API review passed; strict pending. |
| [EightBulkZeroOneEighteenExclusion.lean](sources/P196/NeutralNineCap/EightBulkZeroOneEighteenExclusion.lean) | Excludes full/cap suffix `[0,1,18,12,1,4]`. Closing bounds the preceding coefficient by4; the same actual opening-prefix carry is forced to both0 和1. | Independent source/API review passed; strict pending. |
| [EightBulkOneEighteenNinePredecessors.lean](sources/P196/NeutralNineCap/EightBulkOneEighteenNinePredecessors.lean) | In `[u,v,1,18,12,1,4]`, v8 or17 forces u1 or10. Two actual zero-carry prefix identities force an intermediate coefficient to9. | Independent source/API review passed; strict pending. |
| [EightBulkFourteenOneSixth.lean](sources/P196/NeutralNineCap/EightBulkFourteenOneSixth.lean) | In `[u,v,15,14,1,4]`, the options are v3/u9; v5/u4,5,9; v12/u15…18; or v14/u13…18. Both final closing extensions 和 the first opening window identify the same actual prefixes. | Independent source/API/math review passed; strict pending. |
| [EightBulkSeventeenTwelveFourteenPrefix.lean](sources/P196/NeutralNineCap/EightBulkSeventeenTwelveFourteenPrefix.lean) | The actual phase5 prefix in the H14 branch has six coefficient/carry pairs: `(9,1),(11,1),(12,0),(14,0),(16,0),(16,1)`. The same phase9 row has coefficient5,6,or7 和 prefix carry0. | Independent source/API/math review passed; strict pending. |

These restrictions retain the complete finite cap, its original clock, 和 its actual carries. They do not establish a full Fourteen or OneEighteen exclusion, an entry statement for196, or a resolution of P196. Each source has matching provenance 和 independent review records under `provenance/` 和 `source_reviews/`.

## Original05 outcomes

The sole original push run is [51735868677](https://github.com/taco-jpg/p196-algorithm/actions/runs/51735868677), source commit `9528d93c33b84ddd2aa530549b8cb0affbced801`, attempt1. Its fixed scope was312 accepted inputs,26 new targets,70 endpoint prints. All three jobs ended in failure; two earlier targets have complete successful triples.

| Group | Completed original candidates | Actual following failure |
|---|---:|---|
| corridor | 0 | `EightBulkTwoNinesFiveFive` compile exit1,10.3406s. The rewrite expected inlet1 while the displayed hypothesis retained local `C 4`. |
| thirteen | 1: `EightBulkNineThirteenTail` | `EightBulkThirteenTenNonzero` compile exit1,2.9237s. The original log contains four elaboration/rewrite diagnostics. |
| fourteen_one | 1: `EightBulkFourteenOneArithmetic` | `EightBulkFourteenOneOpening` compile exit−9,1200.6461s, `wall_timeout=false`, empty log. The cause 和 tactic location remain unknown. |

The two successful candidates remain unadmitted:

- `EightBulkNineThirteenTail`: source `5ef61ead213336315a105ec9b63c1ffb5a610afc97b78ef7569ae4b2625d81bd`, object `a9f1f30b3014cff38670332022fe0985fde246007ea96e160ee870b226728f3b`, five endpoint audits.
- `EightBulkFourteenOneArithmetic`: source `72effe9df80dd6ef0c1f19a165a506d3cfa197d8ad80f4b18c240cf3eae1343f`, object `f9d145285571bd36ef3a8e9a149fdb762783430a85765a9f0b75cf06b14c6506`, two endpoint audits.

The masters, diagnostic logs, 和 Fourteen failure receipt are under `original05/`. A separate reviewed data-reader source is being wrapped for original artifact inspection while the native host is offline. Its wrapper has acceptance delta0 和 does not compile or replay a proof.

## Reviewed source repairs

[EightBulkTwoNinesFiveFive.lean](sources/P196/NeutralNineCap/EightBulkTwoNinesFiveFive.lean) adds one definitional `change` before the existing rewrite. Its136-byte insertion changes the displayed inlet `C 4` to its definitionally equal literal1. The prior source, original failure, public contracts, 和 every other source byte remain bound in its provenance.

[EightBulkThirteenTenNonzero.lean](sources/P196/NeutralNineCap/EightBulkThirteenTenNonzero.lean) folds the full closing rows into the existing `X`/`Y` aliases 和 explicitly simplifies two first-cell list identities. The three edit groups reverse exactly to the original source. The accepted defining `window`/`digits` APIs were read when reviewing this repair.

Both repaired sources remain strictly pending. The Fourteen opening failure remains unrepaired in this immutable source cut.

## Sole original06 activation

- Source commit: `26c15040a743f008a3a63d417b868a9549d10adb`.
- Parent: checkpoint35 commit `5892b1686e2fa4d911b420ca51bd90755985072f`.
- Root tree: `bb460feec1ac85f11b2e16201161981bcfd2fbed`.
- Branch: `research/2fda-hosted-registry-continuation06`.
- Original push run: [51740147037](https://github.com/taco-jpg/p196-algorithm/actions/runs/51740147037).
- Scope: one `twelve` group,24 sources,51 endpoint prints.
- Root activation review: `628044d7ea58f49bf5c9d09305c44cc73cd4bad0`.

The complete101 controls,121 deployment leaves, workflow, parent, 和 unchanged sibling paths were bound before activation. Runtime verification requires all632 accepted source/object members. Limits remain1200 CPU seconds,1210 wall seconds,8GiB address space, 和 one thread per stage.

Original05 results, these five new sources, the two new repairs, 和 dependent `FourBoundary` are outside that frozen batch. This checkpoint does not admit an original06 result.

## Preservation

This increment has parent checkpoint36 commit `a38acd9544f5daa080d83a79831ecc521d0cfa9a`, tree `d8819b72f94d6a9a493bd32301058e4a7b88e8c7`. Existing repository siblings 和 earlier checkpoints remain intact.

Checkpoint36's completed Library save is [P196_Neutral9_Checkpoint36_Increment.zip](https://chatgpt.com/library?file_id=libfile_6d6374656ff48191b764c6498f06bc0a&account_id=personal), SHA256 `6c3079b578498a8360b029fce0dc129de1760f1ffd6c823300dd278c99f7d56f`,76803 bytes.

The native workspace is offline. This checkpoint is preserved through immutable Git objects 和 its isolated research branch. No new native file materialization, complete632-member local rehash, local proof invocation, or checkpoint37 Library upload is claimed. Active-main integration 和 its repository maintenance checks are not claimed.
