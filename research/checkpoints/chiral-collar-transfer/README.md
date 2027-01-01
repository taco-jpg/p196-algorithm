# Chiral-center spatial transfer checkpoint (2026-12-31 Pacific)

**COMPUTED / mathematical reduction, NOT LEAN-VERIFIED. Decimal Lychrel existence remains unresolved.** No actual complete return or all-time certificate was found.

Target: attach an exterior to the checked `Fusion196.P53Chiral3Center` body-and-terminal renewal (source blob `4072b899501e5cc247eeab5e4ad8f4da42806a40`, [constructive interface](../constructive-interface/README.md)). The body tile [3,3,18] returns after 24 GFFF clocks with one additional tile. The real terminal is retained.

## Exact transfer construction
For each temporal phase the cut stores ascending carry l, descending carry h, and growth delay d when applicable. For a coefficient q in 0..18 choose outgoing high carry b in {0,1}, enforce floor((q+b)/10)=h, and set next low=floor((q+l)/10), next high=b. The emitted coefficient is (q+l) mod 10 + (q+b) mod 10 on F, or (q+l) mod 10 + d on G. Outgoing growth delay is (q+b) mod 10. These are the original folded-transducer equations. At the real head enforce q(t)>0 and initial carry/delay. For a static cap, one spatial edge enumerates q(0) and all feasible carries, closing q(T)=q(0). A complete cap corresponds to a head-to-body path, with arbitrary spatial width. Backward edges enumerate left low carry and delay instead.

For a moving collar add a coefficient obligation at each advance clock to every cut vector. At an advance, match the current column's emission to the left obligation and pass the next-time coefficient to the right obligation. Nonadvance clocks have ordinary recurrence. At the left boundary use the stock emission and at the right use the first old body emission. Both ports and all shift obligations match. The chiral body rotates by one column per advance (temporal phase t+4s modulo 12 after s advances). Thus arbitrary fixed collar width is covered for the chosen periodic mask, not arbitrary masks or nonperiodic collars.

## Computed results
- Static T12: forward 136652 states, all processed; backward 438 states, all processed. Static T24: backward 63948 states, all processed. No head-to-body path. The three body phase rotations are equivalent by four-clock translation. T36 timed out: 22192 processed, 1972737 discovered, UNKNOWN.
- Moving T24: all eight evenly spaced three-advance masks (k,k+8,k+16), k=0..7, at all three accessible nine-stock rotations, exhausted forward. At rotation zero the respective vertex counts were 152584,151605,141720,131235,152584,151605,141720,131235. No collar at any width for these masks. Irregular mask (3,4,17) also exhausted; 35 other sampled irregular masks remained UNKNOWN.
- T12 head-reachable stock census: 136652 vertices, 136995 distinct labeled outgoing edges over those vertices. Three scalar self-loops, all constant nine (three phase rotations); three length-three closed walks, zero proper length-three cycles. Exactly one nontrivial SCC, size nine, nine internal edges. At packed vertex 673244829 the phase-zero tile is [4,8,1,15,4,0,5,5,18]. A phase-zero head cap reaching it is [10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,8,12,17,10,4,6,4,0,5,5,18]. Independent direct carry reconstruction verified twelve temporal rows and spatial rotation by three at t+4, six at t+8. This is a component, not a complete seed.
- Bounded exploratory 72-clock lattice9-to-chiral searches: two offsets (0,4) of nine evenly spaced advances and three spatial/phase choices; widths 1–3 all UNSAT, width4 two UNSAT and four UNKNOWN, width5 all UNKNOWN. Free scalar calendar T24 four masks, widths 1–4 UNSAT, widths 5–6 UNKNOWN. No extrapolation.

## Reproduction
Sources in this directory are the exact executed Git blobs:
- static_graph.cpp: 2d01c5d6c7e09098217df86d9ffade1b98114408
- moving_graph.cpp: 6f3f7613ed00bb4cae02bafb2a8ad50a227e1c52
- stock_cycles.cpp: 71b28e3b8a7ff4c3b4d43f7274181d050a919308

Compile on Linux with g++ -O3 -std=c++17. Example:
```sh
g++ -O3 -std=c++17 static_graph.cpp -o /tmp/static_graph
/tmp/static_graph 12 0 4 2000000 60
/tmp/static_graph 24 0 4 2000000 60
g++ -O3 -std=c++17 stock_cycles.cpp -o /tmp/stock_cycles
mkdir -p /mnt/data
/tmp/stock_cycles 12 0 2000000 60
g++ -O3 -std=c++17 moving_graph.cpp -o /tmp/moving_graph
for rot in 0 1 2; do
  for k in 0 1 2 3 4 5 6 7; do
    /tmp/moving_graph "$k" "$((k+8))" "$((k+16))" 2000000 60 100 2000000 "$rot"
  done
done
```
The stock census serialization is only valid for T12. EXHAUSTED requires every state processed, UNKNOWN is not exclusion. Full local checkpoint includes the Python arithmetic replayer, phase data, bounded SMT scripts, and output logs with hashes. This checkpoint is not an accepted Lean proof; no toolchain was available locally for strict Lean compilation. No new axiom or theorem placeholder.

Next actual existence obligation: attach the nine-column exterior to the genuine center with a nondepleting macro, possibly irregular/higher-period or nonstationary. Do not promote a component, scoped obstruction, or finite safe trajectory to existence. Serotine could not register this research agent (capacity limit).
