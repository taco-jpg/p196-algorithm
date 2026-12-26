# Compact transition separator: proof repair 1

Status: source-only; the repaired module has not compiled.

The original sibling run51828614641 completed Characterization's strict compile, same-object replay 和 three audits. Its successful stage must not repeat. Compact failed at line37 with a filtered-list membership type mismatch; its original compiler log 和 nonzero receipt are preserved here.

This repair changes one proof fragment. Explicit simplification with `falseRcKeys`, `List.mem_filter` 和 `decide_eq_true_eq` yields membership in `rcCandidates N` together with `¬ True`, so the branch is contradictory. The simplification pattern is already used by the accepted private `mem_falseRcKeys` proof. Every theorem statement, import, other proof fragment 和 selected endpoint is unchanged.

The next native operation must compile only this repaired Compact module and perform its still-unrun first official replay/two audits. No result or P196 resolution is asserted by this source packet.
