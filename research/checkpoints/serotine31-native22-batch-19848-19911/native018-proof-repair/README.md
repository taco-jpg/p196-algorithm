# Native018 proof-body repair

Status: **source-only, uncompiled, not installed**. The same pending module contains 22 saved actions 和 83 fixed endpoints. The 42 previously accepted actions / 118 endpoints retain their existing status. This packet makes no new acceptance claim.

## Exact repair

`ClausePermutationTransport.sortedFormula_eval` adds `unfold sortedClause` immediately before its existing `rw`. This exposes the merge-sort expression needed by the existing permutation theorem application. Its statement 和 the other four helper declarations/proofs remain byte-identical.

Each `SavedStep19898Direct.localFormula_relabel_perm` through `SavedStep19909Direct.localFormula_relabel_perm` replaces the one-line kernel decision with explicit-definition simplification followed by `<;> decide +kernel`. The simplifier receives the original target/representative literal definitions, `sortedFormula`, `sortedClause`, `CNF.relabel`, `CNF.Clause.relabel`, `negUnits`, `rename`, `List.mergeSort`, 和 `List.merge`. It uses the existing sorting equations before requesting a decision on the residual concrete permutation proposition. No sorting definition or theorem statement changes.

The other ten action namespace bodies remain byte-identical. All 83 endpoint names/statements, all clause literals, polarity/order, saved IDs, renamings, imports, 和 plan step records remain unchanged. The standalone presentation still contains 65 modules; 13 proof bodies change, while 52 complete sources remain unchanged. Final planned execution packaging remains 43 modules / 64 actions / 201 endpoints.

## Primary-source basis

The restored Lean 4.19.0 toolchain's `Init/Data/List/Sort/Basic.lean` defines `mergeSort` by well-founded recursion on length. `Init/Tactics.lean` documents the resulting reduction limitation for ordinary/kernel `decide`. `Lean/Elab/Tactic/ElabTerm.lean` implements the kernel branch by submitting the decision proof through `mkAuxLemma`; the failed log shows that this reduction did not finish. `Init/Data/List/Sort/Lemmas.lean` supplies the split projections 和 sorting equations used in the repair. Primary file hashes 和 relevant locations are recorded in `primary_source_evidence.json`.

The actual failed attempt remains in `history/attempt001`, including its exact source, plan, compiler receipt 和 full log. It exited 1 after 13.025541 seconds, produced no object, 和 ran no replay or imported audit. Its `sorryAx` entries are error placeholders; they provide no acceptance evidence. `history/f19` preserves the old standalone presentation 和 source-generation inputs. The earlier grouped signal -9 history remains unchanged in the original native bundle.

## Current files

- `current/lean/.../SavedRupRemaining19848_19909.lean`: revised combined source, SHA256 `5538ee9d7670c4f2fc85ec1f3c0f33b6162f26a1191e7fc6d089644cb7883edb`, 155255 bytes.
- `current/verification_plan.json`: revised 83-endpoint plan, SHA256 `ccdc3c4273cc5db4ef67619eea2a1f50e5e7f809dcbc593970f448f2621f5fb0`.
- `current/body_equality_report.json`: exact combination of revised standalone namespace bodies.
- `current/data/`: coherent standalone plans, combined plan/body-map copies, source union 和 execution union.
- `current/generate_permutation_transports.py`: unchanged data/renaming generation with a narrowly added proof-text emitter.
- `current/publication/aggregate_acceptance.py`: only the explicit combined-source hash 和 byte-count pins change; verification rules remain unchanged.
- `minimal_delta.json`: exact install-file list, hashes, 65-source inventory, 22 action comparisons, 和 all 83 statement-byte checks.
- `global_dependency_resolution.json`: records the frozen global source packet's old f19 dependency 和 this candidate's unchanged 83-statement API. The global archive remains unchanged; acceptance of the replacement remains pending.
- `diffs/`: exact unified diffs.

The runner remains SHA256 `741973f699698796d727a7ea3b321fb201d8409d8ccd905f95a3af2f4321fef2`. The native bundle, accepted receipts, runtime limits, imported source/object pins, 和 failure evidence were not modified by preparation.

## Source-only reproduction

Run the following in a fresh output directory, retaining the exact pinned raw CNF/LRAT files at their recorded read-only location:

```bash
python3 -B /workspace/scratch/e102c19e4b8e/repair018_f19/prepare_repair.py \
  --source-root /workspace/scratch/e102c19e4b8e/repair018_f19/history/f19 \
  --failure-root /workspace/scratch/e102c19e4b8e/repair018_f19/history/attempt001 \
  --output-root /workspace/scratch/e102c19e4b8e/repair018_reproduced
```

This invokes only Python source emitters 和 byte/hash/static comparisons. Reproduction into a different directory retains identical Lean source bytes, but path-bearing JSON provenance names the new directory. No native tool, checker, solver, Git/ref operation, or publication is invoked.

Root owns installation, independent-review disposition, 和 the full same-module compile/replay/audit retry under native018. No staged object or successful receipt accompanies this candidate.
