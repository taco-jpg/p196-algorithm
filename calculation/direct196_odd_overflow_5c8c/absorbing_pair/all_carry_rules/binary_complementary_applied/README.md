# Complementary eta1: guarded saved-record update

Status: **source review PASS; native verification pending**. This module remains outside the frozen local16/50 queue.

The exact first-column ports force the next P delay to be at least6, next L nongrowing low/high00, and next K high0. A second original column on those SAME P/L/K states forces the delay to be at most4. The first binary D condition is retained; no second binary D condition is introduced.

The complete source and all three full expected types were independently reviewed against BinaryTail14. The exact selector is copied unchanged. Its physical guard retains a first column on P-through-E and a second column on P/L/K, sharing the identical intermediate state array.

## Saved-record effect

Three previously open records, 1162/1166/1180, are removed at cut13. They have a valid second-column index14 below the minimum participating width48 under the explicit late-root-width47 premise. Five other represented matches were already rejected in the baseline.

After the previous six-record eta0 overlay, the m5,b0 unknown count changes **835 to832**, including **19 to16 mask7**. No new seed or predecessor closes by backward propagation. All1128 saved m6 continuing-graph states were checked and none match; its previous counts remain unchanged. There is no new outgoing-row query, no graph completion claim, and no native acceptance.

The original saved graph and certificate remain immutable. This is a two-column conditional actual-row overlay, not a one-column dead-state assertion.

## Remaining m5 mask7 groups

Tail order: L,K,J,I,H,G,F,E. Each port is [low,high,delay.toNat]. Every listed record has depth13. Full R/P ports are in the accompanying exact pattern file.

| Tail | Count | Original certificate IDs |
| --- | ---: | --- |
| `[[1,1,0],[1,0,0],[0,0,0],[1,1,0],[1,1,9],[1,1,0],[1,1,0],[0,0,0]]` | 5 | 154, 162, 166, 182, 190 |
| `[[0,1,0],[0,1,0],[1,0,0],[0,0,0],[0,0,9],[1,1,0],[1,1,0],[0,0,0]]` | 3 | 568, 584, 588 |
| `[[0,0,0],[0,1,0],[1,0,0],[0,1,0],[1,0,8],[1,1,0],[1,1,0],[0,0,0]]` | 5 | 579, 1161, 1165, 1175, 1179 |
| `[[0,0,0],[0,1,0],[1,1,0],[1,0,0],[0,0,9],[1,1,0],[1,1,0],[0,0,0]]` | 3 | 1153, 1156, 1170 |

Use the immutable baseline files and prior overlay named in `source_provenance.json`. `apply_saved.mjs` consumes only those existing saved records and the exact selector; it contains no transition oracle. All previous physical-width and source-only limitations remain in force.
