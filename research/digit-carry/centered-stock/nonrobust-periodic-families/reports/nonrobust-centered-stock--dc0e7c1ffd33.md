# Nonrobust true-centered periodic stocks and signed moving-cut debt (2026-12-31)

**OPEN.** Exact finite graph computation, constructive paper criterion, and reproducible C++/Python search; no Lean-verified existence proof. Original decimal reverse-and-add and Lychrel196 definitions unchanged. Repository README still reports unresolved at entry. Previous checkpoint: [free-calendar quotient](../free-calendar-periodic-quotient-20261231/README.md), [centered free calendar](../centered-periodic-free-calendar-20261231/README.md).

## Distinct constructive enlargement

Drop the earlier requirement that each periodic body alone contain a high coefficient and a non-{0,11} coefficient. Require those two safety witnesses in the complete row (cap OR body) at every phase. Also retain every smaller spatial period dividing p. This permits nonrobust periodic phases to be protected by the actual exterior, rather than rejecting them at the body graph. A uniformly all-nine body is allowed only in an even-length centered row; its two possible carry loops have l=h=e, and emit a constant body 18 when e=0, or 0 when e=1. The actual cap must select e by its incoming carry.

Write a complete coefficient row Q=C ++ w^infinity[0:M] ++ reverse(C), where M mod 2p=m, C[0]>0, and w[j]=w[(m-1-j) mod p]. In odd width the true center w[(m//2) mod p] must be even. In a non-all-nine body the loop carries l,h are determined by the nearest non-nine on each side of the cut. Normalize both scans, obtaining low digits A and high digits B. For actual overflow g the body successor w'[i]=A[i]+B[(i-g) mod p]. The cap must normalize low-to-high from zero to l and high-to-low from h to actual overflow g; on growth the emitted last high digit of the cap must equal the pending periodic B[-1]. The true center and exact reflection follow from normalization. This is the same original physical map, not a relaxed carry witness. Head coefficient and actual next head select the graph edge jointly with g and the two loop carries.

For a fixed-width cap recurrence, any complete closed path with nonzero growth has total growth a positive multiple of 2p. All safe phases lift to arbitrary sufficiently long complete periods by the carry-loop insertion identity in the preceding checkpoint. A repeated normalized state is therefore a sufficient all-time construction, with finite seed obtained from the first integer image of the initial coefficient row. No such path found.

## Body/head growth SCC census

The graph first enumerates all reflected admissible centered periodic words, then retains growth SCCs in the body-only graph and in the product with head dynamics. No whole-row cap assumption is used in this necessary graph.

| p | body growth-live vertices | head/body growth-live vertices | SCCs in head/body graph | largest SCC | primitive-p live | primitive-p nonrobust |
|---:|---:|---:|---:|---:|---:|---:|
|1|20|360|4|216|360|180|
|2|40|720|4|432|0|0|
|3|1140|16944|11|11940|15864|4434|
|4|1248|13296|11|8112|11856|2624|
|5|33340|397040|7|261380|395240|60470|
|6|42072|523092|17|334536|489204|59556|

p=5 and p=6 supply substantially larger free-calendar recurrent candidates than the prior robust p=4 graph. These are relaxed head/body graphs, NOT physical cap cycles. The period-2 live vertices all have minimal period 1. A periodic bulk map cannot increase minimal spatial period: if d divides p and the input repeats every d, the unique loop carries (or an all-nine constant carry mode) and the shifted output repeat every d. Thus a proper-period collapse cannot be undone by subsequent interior updates alone; a seam would have to regenerate the stock.

## Physical fixed-cap search

Exhaust every starting cap of widths 1..3 at p=1..4 and widths 1..2 at p=5..6 (head fixed by node). Run actual complete cap map until the safety/seam/live gate fails or a state repeats. Then adaptively mutate the best surviving starts at all larger widths through 30. Counts:

| p | exact starts | adaptive starts | accepted transitions | deepest passing prefix |
|---:|---:|---:|---:|---:|
|1|137160|540000|2659510|42|
|2|274320|540000|2694250|42|
|3|6455664|540000|4096944|39|
|4|5065776|540000|4000175|43|
|5|7940800|840000|6018568|42|
|6|10461840|840000|6636748|40|
|total|30335560|3840000|26106195|43|

No cycle or horizon reached. Exact starts exhaust only the stated widths and centered-period family; adaptive starts are samples, not an exclusion.

## Moving cut and signed debt

Normalize a full reference row with body length 8p+m. Find the shortest nonempty exterior prefix C' such that the remaining centered body is p-periodic. For a symmetric output Y of length L the minimal cut is
  k=max({1} union {1+min(i,L-p-1-i): 0<=i<L-p, Y[i]!=Y[i+p]}).
Indeed a mismatch must be discarded on the left or on the right; by symmetry its smaller mirrored index is the exact threshold. Retain at least 4p central positions. Put m'=(L-2k) mod 2p, choose the new body from the first p retained entries, and measure the reference length change by
  delta=(L-(2|C'|+8p+m'))/(2p).
Actual extra stock changes by delta if the paired insertion edge lifts. For a closed normalized cycle, summing 2p*delta=g+2(|C|-|C'|)+(m-m') gives 2p*sum(delta)=sum(g)>0. This telescoping relation is independent of the local direction of the cut. A certified cycle with finite maximum prefix debt suffices for a finite seed: select initial extra stock larger than that debt and repeat by induction. In a candidate proof, every edge must pass the original carry-loop/shifted insertion identity and true-center test; finite expanded-row controls do not replace that proof.

Unconstrained adaptive run at p=5, initial width 1: 10000 starts, 3161126 quotient transitions, 93894 expanded-row checks, max horizon 500; no return found. Further widths interrupted by execution time. Longest trajectories can mislead: explicit initial C=[4], w=[16,3,8,8,3], m=1 survives 500 exact normalized transitions but loses 34 extra stock blocks and collapses to homogeneous body [16]*5; final cap width 272. Independent Python ordinary integer reverse-add from 35 extra blocks passed all 500 steps, minimum remaining reserve 1; initial integer 393 digits, final 598 digits. This is a depletion example, not a renewal or Lychrel proof.

To avoid rewarding depletion, stop each scout when cumulative stock falls below -2. This is a search heuristic, not a necessary constraint for all cycles. p=5 and p=6, widths 1,3,5,10,20,40,60, 2000 adaptive starts each: 28000 starts, 1161756 transitions, 34491 expanded-row comparisons, maximum depth 85, maximum observed stock increase +1. Then require minimal body period exactly p (avoid scalar collapse), with 3000 starts at each width: 42000 starts, 1477927 transitions, 43878 expanded-row comparisons, maximum depth 76. All controls agree; no regenerative cycle. The two-block debt constraint can eliminate valid cycles of larger temporary debt.

## Replay

Python dependencies: networkx, numpy, scipy. C++17. Generate small graphs with body.py, larger ones with fastbody.py. Run:
    for p in 1 2 3 4; do python body.py "$p" > "live$p.txt"; done
    for p in 5 6; do python fastbody.py "$p" > "live$p.txt"; done
    g++ -O3 -std=c++17 scout.cpp -o scout
    for p in 1 2 3 4; do ./scout 3 20000 < "live$p.txt"; done
    for p in 5 6; do ./scout 2 30000 < "live$p.txt"; done
    g++ -O3 -std=c++17 moving.cpp -o moving
    for p in 5 6; do ./moving 2000 2 0 < "live$p.txt"; done
    for p in 5 6; do ./moving 3000 2 1 < "live$p.txt"; done

The moving program consolidates the locally run budget/primitive variants into two flags; the original exact local source and logs are preserved in the accompanying user-delivered zip. An unbounded debt scout can be approximated with a large second argument; cap-size 300 and horizon 500 still limit it. No Lean 4.19.0 executable available in runtime, so no claim of kernel checking. Serotine authenticated status succeeded but join refused at owner agent capacity; no other registrations were modified.

## Next constructive direction

Use the large primitive-p=5/6 SCCs, especially phases needing cap-provided safety, as interfaces for a two-stock construction with genuine seam birth. Search joint recurrence of cap, two stocks and true center, tracking both independent signed debts rather than rewarding long trajectories. The single-stock collapse example demonstrates why maintaining a periodic tail by replenishing a virtual reference is not sufficient; each real stock must have nonnegative net change, or a verified transfer/rebirth must restore it. No positive finite decimal seed has been certified.
