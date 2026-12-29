# Exact typed clauses for the actual 196 checker

This checkpoint studies both directions of the existing native CNF encoding at a fixed DFA size. It supplies no passing model for 196. Decimal196 remains open.

## Reverse native closure

[NativeReverse.lean.in](NativeReverse.lean.in) proves `Agent104.DFASafety.NativeCNF.Reverse.closed_iff_native` for arbitrary original DFAs. Original admissible one-step closure is equivalent to the existence of the existing native 45-state Rc and X rows. The reverse direction `horn_of_native` maps both unstarted canonical states to native INIT and all other states by their carry block and delayed digit. Its relation is exactly `fun s => rc (code s)`. The kernel checks `every_edge` and `every_terminal` over every row of the canonical tables. The terminal extra, input slot and output slot are preserved. The proof consumes the existing `closed_native_closure_witness` in the other direction.

[The compilation, replay and imported audit](history/NativeReverse/01/result.json) all passed. Each endpoint is listed with its exact type and axioms in the [imported log](history/NativeReverse/01/audit.log). The new closure equivalence uses propext and Quot.sound. Every source and object hash is SHA-256.

## Reproduction and scope

The source base is [24312e308a8bac32b6d3105f1531c98e688690c3](https://github.com/taco-jpg/p196-algorithm/commit/24312e308a8bac32b6d3105f1531c98e688690c3). [providers.json](providers.json) identifies the exact 33 original source/object pairs. The four accepted vendor and typed clause objects were recovered unchanged from the main archives under `docs/audit/history`. The other objects were reused read-only from the shared import cache after checking their sources against Git. No accepted proof, solver trace or search was rerun to derive this result. A preliminary checker help invocation had no selected target and was interrupted. It supplies no evidence.

Use the pinned Lean 4.19.0, the listed P196 objects under a single import root, and official lean4checker at e11f65c651ed. In a fresh directory, restore each source with the final .in removed. Use `LEAN_PATH=.:/path/to/imports`, `LEAN_NUM_THREADS=1`, and `CHECKER=/path/to/lean4checker`. Run `python3 check.py NativeReverse`. The runner records the exact compile command, same-object replay and imported type/axiom audit. Each successful compressed object is also supplied as Base64 of XZ data, with its uncompressed digest in the corresponding result record.

This is draft research outside the active build. No canonical registry integration, catalog refresh, repository-wide verification, external DIMACS correspondence or historical solver verdict is asserted. The finite typed-rule decoder is in progress.
