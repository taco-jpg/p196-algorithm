# Original K1 pairSum integration scope

This packet restores the lost integration draft for owner28. Its mathematical registry 和 type contracts cover exactly three modules 和 22 advertised endpoints. The authoritative, mutable acceptance state is in `integration_binding.json`; this scope note is not an acceptance receipt. Hosted proof acceptance 和 owner28's canonical integration/publication gates are recorded separately there.

The frozen source candidate is `20782650bc086abb550f15dcb552bfab73c1f737`. Repository conventions were read during the previous execution at main `9ff39289f208901c6c193bd1d71ac573d7c83d12` 和 recovered from those exact prior reads. No fresh remote search, main mutation, or remote-ref mutation was performed for recovery.

## Exact source scope

| Canonical source path | SHA-256 | Advertised endpoints |
| --- | --- | ---: |
| `lean/P196/K1MaskNormalization/ClearBit.lean` | `1d95d8fc8cf3f332e00e12e5912f2a3f60a9ef70db79ea77fb0751da8916e04c` | 6 |
| `lean/P196/K1MaskNormalization/PairSum.lean` | `058e7e022d132e55f5f9dde63b8fc82e0d83679de20148ed5ca94b892feec479` | 5 |
| `lean/P196/K1MaskNormalization/PairSumWord64.lean` | `022199556c5a1e95cc7cb9c080361ca78f4c8293bb1b4212a5711c3ea9c0c3de` | 11 |

All advertised endpoints use namespace `P196.K1MaskNormalization.PairSum`. Supporting declarations inside these same modules remain within the complete compilation 和 replay dependency chain; they are not additional advertised endpoints. Every source hash 和 byte count was checked against the frozen attempt4 manifest.

No Lean source, original source comment, theorem statement, import, or source hash was changed by this recovery. The source capsules remain at their existing paths; this packet contains integration metadata 和 external audit inputs.

## Mathematical contracts

**ClearBit.** Executable `ctz` selects a set position in each nonzero Nat mask; every smaller position is absent; 和 the selected position lies within a known finite mask width. `clear a` is exactly `a &&& (a - 1)`. It strictly decreases a nonzero mask 和 removes exactly the selected least set bit. The universal `testBit_clear` statement includes zero. The convention `ctz 0 = 0` only totalizes the function; live-loop contracts retain the nonzero guard.

**Nat pairSum.** The sparse loop recursively clears the least set bit 和 unions the shifted right mask. Membership at index `k` is equivalent to existence of the original represented indices `x` 和 `y` with `k = x + y`. `pairSumAcc_eq` connects the literal accumulator order with union against that same pair-sum mask. Under `0 < b` 和 input-mask bounds below `2^b`, output support is below `2^(2*b-1)`.

**UInt64 pairSum.** The literal word loop checks zero before CTZ, clears through the original word subtraction/AND operation, 和 unions the full shifted right mask. Under `2 <= b <= 32` 和 both digit masks below `2^b`, the word loop exactly corresponds to the Nat loop, including every initial UInt64 accumulator. There is no extra accumulator bound. `pairSum64_spec` states exact independent-mask sum support; `pairSum64_sound` retains each fixed represented input pair; 和 `pairSum64_lt` supplies legal coefficient support for a later normalization stage.

The original C++ reference remains pinned by Git blob `e84723cbd3d0d0c4321701227a2d623895af86e6`. The model covers the indicated word operations. It does not establish a C++ compiler or ABI theorem.

## Separation from existing results

This registry owns only the three modules above. It does not register or duplicate root7's `Norm`, `Bounds`, or `Word64` normalization modules or endpoints. Its source import chain uses only these modules 和 the pinned Lean Init library, without Mathlib.

The future normalization/pairSum composition module is excluded. Directional sweeps, window indexing, DFS enumeration/exhaustion, physical-trajectory existence, 和 a verdict on the original P196 conjecture are also outside these 22 endpoints.

Independent-mask sum completeness does not imply physical joint realizability of every mask cross-product. Concrete-pair soundness preserves exactly the supplied represented input pair without adding a physical independence assumption.

## Canonical format

`registry/K1PairSumWord64.json` targets the single canonical fragment path `lean/registry.d/K1PairSumWord64.json`. Its only top-level key matches the filename stem. It records the exact three-module list, 22 endpoint names, complete `endpoint_modules` ownership, 和 root `P196.K1MaskNormalization.PairSumWord64`.

The fragment 和 three `axiom-audit/` files reuse the [canonical verifier pattern](https://github.com/taco-jpg/p196-algorithm/blob/9ff39289f208901c6c193bd1d71ac573d7c83d12/tools/verify.py): group endpoints by owning module, import that module, then issue fully qualified `#print axioms` requests. The audit groups contain 6, 5, 和 11 endpoints. They are external audit inputs, not additional registered proof modules.

`type-audit/TypeAuditK1PairSumWord64.lean.txt` contains 22 explicitly type-annotated `#check` commands with exact source binders 和 conclusions. It introduces no theorem or definition. Its SHA-256 is `d9da5315a7ca673a6271d769f9d71d80a1d165bfa3cfd3e9004af694e9abcc31`, byte-for-byte identical to the lost packet. Thus the advertised endpoint contracts survived the intervening source repairs unchanged.

Owner28 retains canonical catalog generation, reference/preservation/checkpoint checks, changed-source verification, evidence binding, 和 publication. This packet changes no generated catalog, verifier, axiom policy, toolchain, Lake configuration, or legacy `lean/registry.json`. The existing catalog remains authoritative.

## Evidence handling 和 recovery checks

`integration_binding.json` contains the accepted/pending split, prior receipt-carrier provenance, source identities, 和 pending owner28 gate. For these exact source hashes, an actual hosted result can update those evidence fields without changing the mathematical registry or type contracts. The binding does not manufacture observed axiom sets or a Word64 object hash. Its allowed-axiom list is policy, not observed output.

Recovery checked the three source hashes 和 byte counts, matched all source axiom-print endpoint lists with the manifest, checked 22 distinct endpoint names 和 complete ownership, regenerated the canonical imported audits, 和 verified exact recovery of the type-audit hash.

No Lean, Lake, native checker, workflow launch, canonical verifier, catalog mutation, or remote write was performed by this preparer. No new mathematical result was created during recovery.
