# Actual runtime locator repair

The original run 51686431727 staged all 27 imports and failed before target Lean invocation. Its actual `elan which` diagnostic rejects `--toolchain` and advertises `elan which <command>`. The toolchain installation itself succeeded.

The repaired locator passes the already pinned `leanprover/lean4:v4.19.0` through the standard `ELAN_TOOLCHAIN` environment and invokes `elan which lean`. The returned executable still must pass the existing exact compiler SHA, shared-library SHA, version and official checker validation. The only other changes are the bootstrap file digest in control.json and the control digest in the inert workflow candidate.

All original source/control/workflow bytes and four original install/locator logs/receipts are preserved beside this note. The complete failed artifact remains with root publisher10. Target source592c, full two-type audit79d9, 27 original imports, same-object replay, three proof stages and resource limits are unchanged. Static AST/digest/minimal-diff checks passed; no new Lean process or native acceptance is claimed. Root10 remains sole publisher/activator.
