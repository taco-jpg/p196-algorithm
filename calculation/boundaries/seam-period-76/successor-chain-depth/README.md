# N76 seam chain depth (base 10)

Question: does the N76 fixture (`lean/P196/SeamPeriod76/AssemblyModEleven/Data.lean`) admit seams Q_0, ..., Q_75 (Q_76 = Q_0) whose 76
original edges are all accepted by `mwedgeOK 10`? Then `N76CycleLift` gives a positive decimal Lychrel number.
`N76DeterministicSuccessor` makes the successor of a seam unique and width-preserving, so it suffices to follow one seam of
width w from phase 0: D(w) = the largest number of consecutive original edges t = 0, 1, ... that any of the 19^w seams of
width w gets accepted. A cycle needs D(w) >= 76. Result and exact scope: `results/boundaries/seam-period-76/width-exclusions/width-through-14-cycle-depth.md` (COMPUTED).

| file | role |
| --- | --- |
| `mw.py` | independent Python mirror of the Lean checker (`mwedgeOK`, `nextJ`, trims) and of the N76 fixture |
| `fixture.json`, `extract_fixture.py` | the three coefficient tables of `Data.lean`, and the script that regenerates them |
| `phases.txt`, `export_phases.py` | per-phase data for the C++ programs, generated from `mw.py` |
| `satgen.py`, `depth_sat.py` | CNF encoding of "edges 0..T-1 accepted" (CaDiCaL via python-sat); exact D(w) by SAT |
| `n76.h`, `depth.cpp` | C++ port of the successor map; exhaustive search over all 19^w seams of width w |
| `surv.cpp` | per-phase one-step survival rate of uniformly random seams |

Reproduce (run in this directory; needs g++ and `pip install python-sat`):

    python3 extract_fixture.py --check    # fixture.json equals the tables in Data.lean
    python3 export_phases.py --check      # phases.txt equals what mw.py produces
    python3 mw.py                         # model check against big-integer reverse-and-add: "mismatches: 0 of 300"
    g++ -O3 -march=native -pthread -w -o /tmp/n76_depth depth.cpp
    for w in 0 1 2 3 4 5 6; do /tmp/n76_depth $w 2 | head -1; done   # maxdepth = D(w); w=6 takes about 2 minutes
    python3 depth_sat.py 3 13             # D(w) by SAT, about 7 minutes; every model is re-checked by mw.edge_ok
    python3 satgen.py 14 76 open          # prints UNSAT: no seam of width 14 has 76 consecutive accepted edges (7 to 8 minutes)
    g++ -O3 -march=native -w -o /tmp/n76_surv surv.cpp && /tmp/n76_surv 30 200000   # survival per phase (0.026..0.251), then the log10 sum -67.2, about 2 minutes

Expected D(w), w = 0..13: 1, 1, 1, 3, 6, 7, 11, 13, 14, 15, 18, 21, 24, 25.
`satgen.py W T [open]` with T = 76 and no `open` asks for the closed cycle Q_76 = Q_0 directly.
