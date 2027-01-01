# Representation-switch renewal, exact guarded graph (2027-01-01)

**OPEN. No Lychrel witness or Lean theorem.** Original decimal coefficient dynamics; prior input controls from [rank-guided contact](../rank-guided-contact-20270101/README.md). The main repository README and external references still report existence unresolved.

A stock representation is a literal symmetric folded row with disjoint periodic intervals, retaining actual parity and center. Use deduplicated encodings from K in {3,4,5}, four interval scoring policies, p<=12. Include zero-clock representation switches between encodings of the same actual row, and one-clock physical edges between every encoding pair of the sampled source and successor. For each source stock enumerate possible destination stocks by overlapping cuts and period divisibility. At a concrete floor, test the exact normalized successor (or equality for a representation switch), recheck insertion conditions at the floor, and test simultaneous perturbation. The mathematical insertion argument is the original paired-insertion identity: disjoint source cut intervals, mirrored shifted high cuts in growth, both carry loops, output insert aligned into a destination periodic interval. For a zero-clock edge the two expansions insert identical words at corresponding cuts of the same row. Insertions within one periodic destination commute, with p/r units of its stock per source unit. No general completeness claim for these encodings or guards. The program tries floor zero on all live stocks, then concrete reference floors, not every possible intermediate floor. Dead stocks are fixed. It is conservative, not exhaustive over decimal trajectories.

For the exported guarded affine graph with physical tick t in {0,1}, each source count x_i at least floor F_i and each dead count fixed, let y_j=b_j+sum_{f(i)=j}(p_i/r_j)(x_i-F_i). Choose nonnegative stock weights w and arbitrary offsets o. The exact rank R(u,x)=o_u+sum_i w_ui*p_i*x_i decreases by at least t*s for integer scale s>=1 if (i) w_ui>=w_v,f(i) for each live stock and (ii) the rank drop at the vector F is >=t*s. Therefore arbitrarily many zero-clock switches cannot compensate for infinitely many physical steps. In a finite graph an infinite path eventually stays in a strongly connected component; if it has infinitely many physical ticks then that component contains a physical edge. The integer checks cover every such component. This proves a rank obstruction for the exported affine graph independently of LP tolerances. It is not a global result about reverse-and-add and not Lean verified.

## Results
- 2242 input physical pairs; 2749 representation vertices, 29903 distinct guarded edges.
- 47054 accepted simultaneous perturbation controls (physical or identity), 21610 rejected guard attempts, no assignment enumeration truncations at the fixed cap 64.
- Independent ordinary integer reverse-and-add: 1187 newly emitted physical controls passed, with exact palindrome exclusion and center validity.
- Four SCCs with physical edges: 783 vertices/7910 edges, 895/11179, 206/3507, 294/3029.
- Exact integer rank scales 4,3,1,1; all 25625 internal edges verified, including 10532 physical and 15093 identity edges.
- Graph SHA256 f8be0e78ba6326c1a826bce4b29e1455dbcf02fbb8b0f350d3e2bb85cc8516fb; rank JSON 9b44eb0be321fd966c74f45d2ddc695cc5455eec1924412e209cbe274bf4365b.

A distinct simultaneous multi-stock perturbation search sought genuine returning excursions violating these ranks. Timed out after the first 300 fully logged trials (36000 physical transitions, 5759 same-component anchor hits, no rank violation or self-cover reported through that point); no exhaustive conclusion. Next: symbolic alternative guard/overlap synthesis and nonperiodic collar excursions, rather than longer walks within this graph. Serotine authenticated but status does not expose free slots; no new registration or post. Lean 4.19.0 not installed; no new kernel verification.

## Reproduce
Use the exact controls.txt from the preceding checkpoint's local archive or regenerate it with that checkpoint's instructions (solver ranks and thus targeted ordering can depend on environment). Use C++17 and Python scipy/networkx.

```sh
g++ -O3 -std=c++17 alternate.cpp -o alternate
./alternate 12
python rank_alt.py
python verify_alt.py
python integer_alt.py
python rank_weights.py
```

The separate downloadable archive preserves the exact inputs, graph, rank certificates, execution logs and interrupted excursion source. No existence proof has been found.
