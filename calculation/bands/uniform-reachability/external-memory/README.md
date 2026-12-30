# Rounds 6-8 tools (Studio, 2026-10-31 .. 2026-11-01)

Sources behind `results/bands/uniform/external-memory-reachability-rounds-six-through-eight.md` / `reports/bands/uniform/external-memory-reachability-rounds-six-through-eight.md`. Same graph as `../reach.cpp` / `../reachmt.cpp`
(see `../README.md`); these versions keep the visited set on disk and add backward cones and the window filter.

| file | what |
|---|---|
| `bands/reachdisk.cpp` | round 6: external-memory forward BFS (reachmt with on-disk visited set, resumable manifest). Design: `design/FORWARD_DISK_DESIGN.md` |
| `bands/backdisk.cpp` | round 7: backward cone from target keys through predecessors, same keys / ROT quotient. Design: `design/BACKWARD_DISK_DESIGN.md` |
| `bands/window.cpp` | round 7: window abstraction (sound over-approximation for every T on a clock word). Proof and checks: `design/WINDOW_FILTER.md` |
| `window-filtered/backdisk.cpp`, `window-filtered/reachdisk_wc.cpp` | round 8 versions (window filter inside the cone, `WIN=w`; forward run with window check) |
| `window-filtered/reach_w.cpp` | single-thread reach with parent pointers, WIRE mode (left-end reconstruction) |
| `window-filtered/verify_ext.py`, `window-filtered/equiv.py`, `window-filtered/brute_r8.py` | premise (B): reach left ends vs the Agent120 exterior system (`calculation/bands/neutral/neutral_band_search.py`); `design/EXTERIOR_CORRESPONDENCE.md` |
| `window-filtered/m8dump.cpp`, `window-filtered/a10m.cpp` | chain 6 (clock (01)^8, m = 8 cycles) and the Agent10 E2 cone with its controls |
| `forward-drivers/run_r6.py`, `backward-drivers/run_r7.py`, `backward-drivers/*.sh`, `backward-drivers/specs.py` | queue runners and target specs as run on the Studio (paths assume `~/p196_run`) |

Build: `c++ -O3 -std=c++17 -pthread X.cpp -o X` (`window-filtered/a10m.cpp` includes `<bits/stdc++.h>`, so it needs g++). Positive controls are listed in each design note and in the report.
