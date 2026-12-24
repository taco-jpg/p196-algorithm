# Permanent exact accepted137 recovery

All 273 closure modules / 819 source, object, and Lake trace files are recoverable with their original bytes. The original selected gate accepted137 modules at source `101a0d1980ee4e6d4c63766f40e900c80b4bab02`, run `51599670150`. No proof was compiled, replayed, or restored into an active Lean tree during this recovery.

## Durable inputs and minimal delta

| Archive | Exact original137 files supplied | Location |
|---|---:|---|
| Existing accepted123 base | 777 | Commit `17893bac401246bc89a8a2eecbf0d251e9e3ad53`, `calculation/x07_finite_accepted/d524703d7e1ba8f9c37f9aacbf4741d04dc43f81/51593247148-1/accepted-base.zip` |
| Existing history41 evidence | 15 | Commit `94715072722d0bad71cf90a354ceef13965754b4`, `calculation/x07_adaptive_collision/verification/history41/history_local_verification_5472258e.zip` |
| New `accepted137_delta.zip` | 27 | This directory |

The27 delta members are6 sources,7 objects, and14 Lake traces. The six accepted129 additions contribute18 files. The eight accepted137 additions already have all8 source files and7 exact object files in the history41 archive; the remaining object and8 traces are preserved in this delta. Existing matching source/object bytes are reused rather than copied again.

The one different history41 object is `CriticalFrontLiveHistory.olean`: the historical local object has SHA256 `acc74187fe72888c143eeb7efc0c37ddd2113d51e79c50483b7723d58119d351`, while the exact accepted137 object has SHA256 `9006fb80678f68b9a804a263f56ef2988cad29c375ba2faef06cf254aa93fd83`. The older archive stays unchanged. The new delta preserves the accepted137 object. This byte difference is not a claim that the old local proof was invalid.

All777 base files were compared to the original137 manifest and matched. Both pre-existing ZIPs were also bound to their actual immutable Git blob identifiers, not only to previously printed archive hashes. `recovery_map.json` gives an exact archive/member/hash/size locator for every819-file manifest entry. Missing components: none.

## Original provenance

`original137_intake.zip` is the unchanged authenticated output artifact17774303842 from intake run51602814960/job159495513996. Its member `original/manifest.json` is the exact original273-module manifest. The same archive preserves the original report, native replay ledger, ledger binding, project registry, toolchain, original verification log, original artifact metadata, and the intake receipt.

| Original bytes | SHA256 |
|---|---|
| Manifest | `80f3e10727fb12ad140da81bce866c19288c87b311016c48acfa9604f9ff442f` |
| Native ledger | `f1974873942152425a31d6588e07de4f464a62e5975ac6fd0c257d64e9d24144` |
| Native ledger binding | `a4b73eeb856533cc3ca6cb1c6c446cae5ea594a4caae58b49c1819abecaf4aff` |
| Accepted137 report | `77b48725b95aac993fbeb14a662102370ba0c1044f294efb2f2ba1ef3900219c` |
| New27-file delta ZIP | `98aa0411180bbe4b8c84879fd51c3003380c5fe48cdb23d4c31ffa4422ab27d1` |
| Unchanged original intake ZIP | `8afcd8e9ece040e0fc9d9736b8b3a2c40eb201bb96248b7a13c481265df15d3d` |

The full original dependency ZIP was authenticated with SHA256 `41a4ce6a79ac277d1ac4d716243d4f1b1d641579a04c5669e535000e4c553d9b` before extracting the missing delta members. It is not duplicated here. Recovery guarantees exact original member bytes; the original container hash remains provenance for that authenticated source archive.

## Read-only verification

The supplied verifier needs only Python's standard library and the four permanent archives. It verifies all819 file bytes, the original metadata and binding, and the exact manifest inventory. It does not need a Lean toolchain or the expiring Actions dependency artifact.

```sh
python3 verify_recovery.py \
  --map recovery_map.json \
  --base /path/to/existing/accepted-base.zip \
  --history /path/to/existing/history_local_verification_5472258e.zip \
  --delta accepted137_delta.zip \
  --intake original137_intake.zip \
  --receipt /path/to/recovery-verification.json
```

`verified_recovery_receipt.json` records the successful run on these exact permanent inputs. `build_recovery_delta.py` preserves the original extraction/provenance procedure. `recovery_receipt.json` records the completed archive mapping, and `durable_git_blob_binding.json` records the two reused Git blob bindings.

No native ledger entry was inferred, synthesized, or modified. This checkpoint preserves existing accepted evidence and does not add a theorem-acceptance claim.
