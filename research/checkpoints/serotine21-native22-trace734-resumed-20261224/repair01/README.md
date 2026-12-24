# Trace734 repair01 controls overlay

Status: `SOURCE_ONLY_UNLAUNCHED_NO_NEW_ACCEPTANCE`.

This separate overlay binds the independently reviewed source repair `03af4f1ee39a41dfc309c9069df7563af035829800da4d4887ddae794d2a791d` (625861 bytes). The original source `430dd03685808ef327e9a62d6e67a2902cbc57769ed1e3eaf117a71772f8f771` (620934 bytes) remains the immutable target member of the original `f25bdf42b3981f0aba53a9b8b91a9947c9ce2a52` packet. The old controls 和 actual failed-run artifact remain untouched.

The controller has precisely two textual changes: its exact source hash 和 source-byte-length assertion. The734 endpoint audit, ordered name inventory, resources, compile/replay/audit commands, failure handling, collection script, launcher, workflow, 和 runtime materializer are unchanged.

The restoration wrapper first checks the original packet target, all655 payload records, 和 all99 accepted source/object pairs using their original pins. The original target object remains absent. Only after these checks does it validate the separate repair source, the exact independent review `dbb7b6f3d9fdd91e0231f133e7d2f8c110dff20b9c5381b1cb7d7043576eb5a1`, 和 the actual failed-run context for run51667493872 / head `4b0d88bf7a5f57563233c53427da2748ae4d2b7a`.

The active target is installed with exclusive binary creation into a new regular inode, followed by mode0444 和 byte/hash checks. It is never hardlinked to or written through the original source. Both source files, both source identities, the exact original candidate manifest, 和 a new `source_repair.json` restoration record are retained in actual results. `original_archive_target` in the plan equals the original packet's target record exactly; the active `target` points to `controls/target_repair.lean.txt`.

`build_repair01.py` deterministically builds this overlay from local frozen inputs. `STATIC_CHECK.json` records byte-preservation 和 Python-AST checks; these checks execute neither the restoration wrapper nor the gate controller. `diffs/` contains exact changes to the controller, wrapper, plan, 和 control manifest.

The local `controls/` directory is intended for the **same** repository prefix `research/checkpoints/serotine21-native22-trace734-resumed-20261224/controls` in the parent's separately reviewed repair commit. The workflow file remains byte-identical at `.github/workflows/serotine21-native22-trace734.yml`; its finite branch, permissions, 和 paths remain unchanged. The parent owns publication 和 actual execution.

The original run failed compilation. The repaired source has no compiled object, official replay result, imported audit result, or new mathematical acceptance in this preparation. Native invocations:0. Network calls:0. Remote writes:0.
