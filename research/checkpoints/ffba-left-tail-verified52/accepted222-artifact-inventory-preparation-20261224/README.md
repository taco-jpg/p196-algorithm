# Exact accepted222 artifact inventory preparation

Status: **prepared only**. No job has been activated and no artifact binary has been inspected by this preparation. There is no compiler, Lean replay, theorem promotion, registry maintenance, or branch update.

## Frozen inputs

The exact222 accepted-source package is at commit `e2a1eb974d57cfd167029c3f61a78c15bf319d3c`, directory `research/checkpoints/ffba-left-tail-verified52/accepted222-source-recovery-20261224`. Its manifest SHA256 is `ecb1858ecb558b66cbd3220f3754167cc1600747ab64c39c6c2f35bef6eb6d77`. The input file pins exactly five original ZIPs, including the terminal focused95 artifact17779893923. It does not enlarge accepted222 with the extra forward-checker or new rejection leaf.

The script verifies all222 source hashes, each actual import list, the local topological dependency order, and the complete input-file digest before downloading anything. Every archive download must match its pinned size and SHA256.

## Output semantics

Matching original object hashes are stored once under `objects/<sha256>.olean`. The exact source package and original acceptance pointers accompany them. `restore_map.json` maps each accepted module to the verified source and the matching object, when present.

The final report declares object absence only after all five archives and their nested ZIPs have been scanned without an error or unsupported container. Otherwise the report is explicitly partial and `missing_exact_object_modules` is null. Absence means absence from these five pinned inputs; it does not assert global unavailability. Unmatched or stale object bytes are recorded as diagnostics and never installed.

No imported module is recompiled or replayed. The program has not yet been executed; this is a source review candidate.

## Parent-owned activation

`workflow.draft.yml` is stored here as inert text, outside `.github/workflows`. After independent review, the parent can copy it to an isolated workflow branch that also contains this preparation and the unchanged source package. Its permissions are read-only, and its sole task is inventory plus artifact upload. It contains no inherited registry-maintenance stage.

The output upload runs even if the inventory is partial, preserving inspected exact bytes and the error record. A complete inventory exits successfully even if some expected objects are absent: discovering that subset is the intended result, and does not authorize a later proof rebuild.
