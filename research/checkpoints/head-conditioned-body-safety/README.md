# Head-conditioned periodic-body safety classification

2026-12-31 Pacific. **Exploratory exact arithmetic, not Lean-verified, not decimal Lychrel existence.**

The previous robust chiral ring result establishes closure under both unconstrained clocks for a particular period-three family. Here we instead couple a cyclic body to the actual one-column exterior clock automaton. The exterior coefficient h in 1..18 and actual incoming high carry b in {0,1} give g=floor((h+b)/10). The next exterior coefficient is 2h+b if g=0, and (h mod 10)+1 if g=1. Allow both b. The head therefore restricts the clock sequence, including the original growth bound, without assuming a calendar.

For a cyclic raw coefficient profile q, a coefficient <=8 resets the carry to zero, 9 passes it, and >=10 resets it to one. On a safe cyclic word there is a non-nine coefficient, so carries in each direction are uniquely determined. With normalized low/high digits L_i,H_i, cyclic F gives L_i+H_i and G gives L_i+H_(i-1). Rotation commutes with the updates. Mark a cyclic profile unsafe for the **body-only sufficient** criterion if all q<=9 or all q in {0,11}. A safe body contains a witness against both original palindrome-output patterns. This is not a necessary condition for a finite integer to be safe.

Exact graph vertices are (rotation class of cyclic profile, exterior h). The two b edges use the actual head clock and successor head. The greatest all-calendar safe set is the complement of backward reachability from unsafe cyclic profiles. A DFS either finds a path to unsafe, or checks all reachable edges and certifies a closed set; a capped search is unknown, never treated as a proof. A positive cyclic result is conditional on physical persistence of that body, not an actual finite seed.

## Results

All cyclic profiles over 0..18, including lower periods:

| period p | head/profile roots | refuted | closed safe | unknown |
|--:|--:|--:|--:|--:|
|1|342|324|18|0|
|2|3420|3402|18|0|
|3|41382|41040|342|0|
|4|588240|588222|18|0|
|5|8914230|8914212|18|0|

For p=1,2,4,5 the only robust rotation class is the constant 18 word (all 18 heads). For p=3 the additional 324 pairs are precisely the 18 chiral rotation classes (permutations of (a,9,18-a), 0<=a<=8) times the 18 heads.

For mixed tiles (a_i,9,18-a_i), a_i independently 0..8, exact targeted DFS:

| period | roots | refuted | closed safe | unknown |
|--:|--:|--:|--:|--:|
|6|810|627|183|0|
|9|4482|4320|162|0|

In period six, the 21 extra safe roots of primitive period six are genuinely head-conditioned; all mixed roots fail under unconstrained F/G. The complete reachable head-conditioned p6 graph from these tile roots has 5757 vertices, 637 safe vertices, 313 non-period-three safe vertices, and exactly one cyclic SCC, of size 180, with no primitive-six vertex. Consequently these nonuniform safe profiles are transient into period three, not a new recurring stock. For p9 mixed tiles no primitive-nine root survives, even with head restriction. The p9 targeted search visited 529389 distinct vertices; no root was capped.

Run the companion classifier:
```
g++ -O3 -std=c++17 classify.cpp -o classify
for p in 1 2 3 4 5; do ./classify all "$p" 10000; done
for p in 6 9; do ./classify mixed "$p" 10000; done
```
The output includes every certified closed vertex and its two successors in graph files for independent SCC checks. No changed original definitions, no new Lean assertion, no proof of an all-time finite seed. Distinct next lane: search controlled (rather than adversarial-clock) periodic body cycles for simultaneously matched actual exterior and center.
