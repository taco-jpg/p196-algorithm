# Open birth towers: run to completion

These are the 28 towers that r13c (results/computations/closed-histories/birth-towers-period-16-and-55.md) left UNDECIDED after its time caps. Every earlier run stopped on a time cap; none of them went this deep.

| runfiles | clock, period | what "all die" decides |
|---|---|---|
| L24_if7475 (1) | 01, L = 24 | every closed 24-history of clock 01 is 8-periodic |
| L32_* (14), L40_* (3) | 01, L = 32 / 40 | the same at L = 32 / 40 |
| N48_* (6) | 0001, L = 48 | every closed 48-history of clock 0001 is 12-periodic, P(12) |
| N60_* (2) | 0001, L = 60 | the same at L = 60 |
| CAP54a_if61 (1), CAP56b_if49 (1) | (001010101)^6, (00100101010101)^4 | the two imprimitive census words of T = 54 and 56 |

Run from this folder: `bash run_open_towers.sh ../src/khr.cpp 24`. There is no time cap and the node cap is 2e9 (override with `NODECAP=...`). It writes `logs/<name>.out` (RDIES = dies, RSURV = stopped by a cap, decides nothing), `logs/<name>.err` (a progress line every 50 levels) and `logs/summary.txt`.

The only code change to `khr.cpp` is that progress line. A tower whose kept count stops changing in K over thousands of levels is a candidate new decimal head; keep its .err and dump it before stopping it.
