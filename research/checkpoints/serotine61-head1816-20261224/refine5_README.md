# Initial fifth-cell coherence refinement for First228 head1816

**Status: COMPUTED_ONLY_PENDING_LEAN. All 26 new Lean source files are UNCOMPILED.**

One guarded query starts from each of the saved23 literal four-coefficient roots with each fifth coefficient0..18:437 initial prefixes. The same five cells are retained through the original phases0..6. Phase7 removes its actual left border, leaving four inspected coefficients; it never inspects a sixth cell. The later moving phases15 and22 refresh the actual fifth coefficient. Every transition uses the existing prefix predicate with its true high gate, exact left border, and binary overapproximation of the reverse suffix carry. Full physical width at least5 suffices throughout.

After exactly24 actual opening edges,210 initial prefixes survive and227 have no abstract path. Third0 retains140 prefixes and third9 retains70. Every one of the23 four-coefficient roots still has at least one surviving fifth coefficient. No entire third subgroup or four-coefficient root has been excluded.

The saved23 roots are literal input data. Their classification theorem is not assumed to be established. The new Lean draft imports only the existing Refresh and PeriodicAdapter modules, not any uncompiled four-cell classification theorem. Its general endpoint explicitly assumes membership in the literal four-root list. The five-coefficient root shape itself supplies physical width at least5, so the new endpoint needs no separate minimum-width theorem.

## Exact computed fifth restrictions

| Four-coefficient root | Surviving fifth coefficients |
|---|---|
| `18,16,0,0` | `0,1,2,3,5,6,7,10,11,12,14,15,16` |
| `18,16,0,2` | `0,3,4,5,8,9,12,13,14,17,18` |
| `18,16,0,3` | `2,3,11,12` |
| `18,16,0,4` | `0,1,2,3,4,5,9,10,11,12,13,14` |
| `18,16,0,6` | `3,4,5,6,8,9,12,13,14,15,17,18` |
| `18,16,0,7` | `3,4,8,9,12,13,17,18` |
| `18,16,0,8` | `2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18` |
| `18,16,0,9` | `0` |
| `18,16,0,11` | `0,3,4,5,8,9,12,13,14,17,18` |
| `18,16,0,12` | `2,3,11,12` |
| `18,16,0,13` | `0,1,2,3,4,5,9,10,11,12,13,14` |
| `18,16,0,15` | `3,4,5,6,8,12,13,14,15,17,18` |
| `18,16,0,16` | `3,4,8,9,12,13,17,18` |
| `18,16,0,17` | `2,3,4,5,6,7,8,11,12,13,14,15,16,17,18` |
| `18,16,0,18` | `0,9` |
| `18,16,9,9` | `9,10,11,12,14,15,16` |
| `18,16,9,11` | `0,3,4,5,8,9,12,13,14,17,18` |
| `18,16,9,12` | `2,3,11,12` |
| `18,16,9,13` | `0,1,2,3,4,5,9,10,11,12,13,14` |
| `18,16,9,15` | `3,4,5,6,8,12,13,14,15,17,18` |
| `18,16,9,16` | `3,4,8,9,12,13,17,18` |
| `18,16,9,17` | `2,3,4,5,6,7,8,11,12,13,14,15,16,17,18` |
| `18,16,9,18` | `0,9` |

## Lean draft

Sources are in `sources/P196/N228Head1816Fifth/`: one literal Data module,24 independent Certificate modules, and Opening. The certificate producer reads the saved transition packets and origin labels; it does not reevaluate prefix arithmetic or run the query again. It selects the227 extinct origins, retaining their exact saved frontiers. The resulting 24th frontier is empty.

The primary proposed endpoint is `N228Head1816Fifth.first228_allowed_five`. It states that, for original `First228 Q`, independent `k : Fin 3`, an input four-prefix `P ∈ allowedFour`, and the actual shape `Q (76*k.val) = (P ++ [c]) ++ T`, the five-prefix `P ++ [c]` belongs to the listed210 `allowedFive` prefixes.

Three proposed corollaries expose sharp restrictions:

- `first228_009_fifth_zero`: `[18,16,0,9,c]` forces `c = 0`.
- `first228_018_fifth_binary`: `[18,16,0,18,c]` forces `c = 0 ∨ c = 9`.
- `first228_918_fifth_binary`: `[18,16,9,18,c]` forces `c = 0 ∨ c = 9`.

The full draft uses24 edges. The stored computation shows that the18 excluded fifths of `[18,16,0,9,c]` already die at edge15, so a separate smaller16-edge certificate can be extracted without repeating the query; no such smaller theorem is claimed here.

Static generation checks bind all25 state arrays and both allowed lists to `literal_certificate.json.gz`; all24 step declarations have the correct phase and adjacent frontier indices. Only phases15 and22 refresh. No `sorry`, `admit`, `axiom`, or `native_decide` occurs in the generated Lean sources. Elaboration, kernel evaluation, dependency/object audit, and same-object replay remain unperformed. This is a source checkpoint, not a verified theorem or resolution of P196.

## Recovery files

`intent_manifest.json` was saved before execution and binds the exact program, helper, literal frame source, predicate, dimensions, width schedule, and query scope. `RUN_ONCE_STARTED.json` is an exclusive immutable guard. `completed.json` binds the final result. Each `phases/phaseNN.json.gz` retains all source and target prefixes, hexadecimal origin bitsets, and every accepted abstract transition with its actual-fifth choice and reverse-suffix-carry choice. Origin-bit indices refer to `result.json.starts`. `progress.json` is the final per-phase checkpoint.

`refine_initial_fifth.py` is the sole query. `generate_literal_draft.py` only extracts stored certificate data. The frozen helper and literal frame source are included in `inputs/`, so another execution does not need to reconstruct the predicate.

Result SHA256: `bc267800ddf1fbb81e93590851e87520cfad903226845f7c6d04b3fdf38f5abc`.
Intent-manifest SHA256: `56fa742cd0ba07ed2eb8cee7ba896b02d26a181b9a87d395d32b95139bb829a4`.
