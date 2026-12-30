# Rounds 6-8 tools (Studio, 2026-10-31 .. 2026-11-01)

Sources behind `results/computations/exterior-census/reachdisk-rounds-six-through-eight.md` / `reports/computations/exterior-census/reachdisk-rounds-six-through-eight.md`. Same graph as `../reach.cpp` / `../reachmt.cpp`
(see `../README.md`); these versions keep the visited set on disk and add backward cones and the window filter.

| file | what |
|---|---|
| `bands/reachdisk.cpp` | round 6: external-memory forward BFS (reachmt with on-disk visited set, resumable manifest). Design: `design/forward-disk-bfs-design.md` |
| `bands/backdisk.cpp` | round 7: backward cone from target keys through predecessors, same keys / ROT quotient. Design: `design/backward-cone-design.md` |
| `bands/window.cpp` | round 7: window abstraction (sound over-approximation for every T on a clock word). Proof and checks: `design/window-filter-soundness.md` |
| `window-filtered-search/backdisk.cpp`, `window-filtered-search/reachdisk_wc.cpp` | round 8 versions (window filter inside the cone, `WIN=w`; forward run with window check) |
| `window-filtered-search/reach_w.cpp` | single-thread reach with parent pointers, WIRE mode (left-end reconstruction) |
| `window-filtered-search/verify_ext.py`, `window-filtered-search/equiv.py`, `window-filtered-search/brute_exterior_equivalence.py` | premise (B): reach left ends vs the Agent120 exterior system (`calculation/neutral_band_search.py`); `design/exterior-reachability-equivalence.md` |
| `window-filtered-search/m8dump.cpp`, `window-filtered-search/a10m.cpp` | chain 6 (clock (01)^8, m = 8 cycles) and the Agent10 E2 cone with its controls |
| `forward-search-queue/run_forward_bfs_queue.py`, `backward-cone-queue/run_backward_cone_queue.py`, `backward-cone-queue/*.sh`, `backward-cone-queue/specs.py` | queue runners and target specs as run on the Studio (paths assume `~/p196_run`) |

Build: `c++ -O3 -std=c++17 -pthread X.cpp -o X` (`window-filtered-search/a10m.cpp` includes `<bits/stdc++.h>`, so it needs g++). Positive controls are listed in each design note and in the report.
