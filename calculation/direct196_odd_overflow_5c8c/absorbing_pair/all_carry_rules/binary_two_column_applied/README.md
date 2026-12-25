# Guarded two-column saved-record update

Status: **conditional source-only; native verification pending**.

The exact reviewed TwoColumn predicate matches eight represented saved states. Two were already rejected by the pinned baseline. The six remaining records are 153, 157, 165, 181, 189, and 193, all mask7 at cut13. Their complete state identities, saved parent/edge indices, and proof conditions are retained in `certificate_delta.json`.

This rule consumes two original columns sharing the SAME intermediate state array. For the selected late complete rows, root width at least47 and the fixed width offsets give every participating P-through-E width at least48. The required columns13 and14 are therefore both present. All original admissibility, map, transition, emission, growth, and first binary-D conditions remain required. An abstract half-path state with no such physical width/map linkage is not rejected by this packet.

The m5,b0 unknown count changes **841 to835**, and its mask7 count changes **25 to19**. No new backward rejection is obtained from the already saved complete rows. The seed family remains open. The unchanged m6,b0 baseline has738 unknown records, including300 mask7, and150 cut23 boundary records, including15 mask7. No new transition queries or centre computations were performed.

The original certificate and graph are preserved as immutable inputs. This packet is an overlay: it does not assign zero outgoing degree or a one-column rank to the six states. All other unknown rows remain unknown. The source-only local16/50 inventory remains unchanged.

## Remaining m5 mask7 groups

Port order in each tail is L,K,J,I,H,G,F,E; a port is [low,high,delay.toNat]. All listed records are at cut13. Full R/P ports are retained in `remaining_m5_mask7_patterns.json`.

| L-through-E tail | Records | Original certificate IDs |
| --- | ---: | --- |
| `[[1,1,0],[1,0,0],[0,0,0],[1,1,0],[1,1,9],[1,1,0],[1,1,0],[0,0,0]]` | 5 | 154, 162, 166, 182, 190 |
| `[[0,1,0],[0,1,0],[1,0,0],[0,0,0],[0,0,9],[1,1,0],[1,1,0],[0,0,0]]` | 3 | 568, 584, 588 |
| `[[0,0,0],[0,1,0],[1,0,0],[0,1,0],[1,0,8],[1,1,0],[1,1,0],[0,0,0]]` | 5 | 579, 1161, 1165, 1175, 1179 |
| `[[0,0,0],[0,1,0],[1,1,0],[1,0,0],[0,0,9],[1,1,0],[1,1,0],[0,0,0]]` | 3 | 1153, 1156, 1170 |
| `[[0,0,0],[0,1,0],[1,0,0],[0,1,0],[1,1,9],[1,1,0],[1,1,0],[0,0,0]]` | 3 | 1162, 1166, 1180 |

## Reconstruction

Authenticate the original files named in `source_provenance.json`, then call `applySavedTwoColumn` from `apply_saved.mjs` with the parsed certificate, graph, and the two exports from the exact copied `predicates.mjs`. The function uses only saved nodes/edges. `validation.json` records the checks performed on those exact bytes.

The source review receipt and the audit-only two-print correction are pinned separately. No Lean acceptance, actual orbit occurrence, complete all-width exclusion, or newly closed b0 seed family is claimed.
