# Direct true-center extension of the free period-eight exterior graph

2026-12-31 Pacific. **COMPUTED / conditional mathematical construction, not a Lean proof and not a decimal Lychrel witness.**

## Exact original semantics and construction

Use the unchanged state and terminal equations in [FoldedCarryTransducer/Definitions.lean](../../../lean/P196/FoldedCarryTransducer/Definitions.lean) and the original graph data in [p8_scc.txt](../../../calculation/decimal_frontier/lattice_formats/p8_scc.txt) (blob dd81a09902e0165a1f54683770e7e3c20824167c). The clock is GFGFGFGF. Unlike a fixed Q20 or Q48 ring or a Q20-to-chiral seam, allow any spatial path through the reachable period-eight exterior graph, and attach the *actual* finite center directly. No prescribed inner body, stock rank, or spatial period is used.

A graph vertex is the tuple of low carries L[t], outgoing reverse high carries H[t], and delayed high digits Y[t] on the four G phases. For a column q_t and guessed inward high bit b_t, impose
```
floor((q_t+b_t)/10)=H[t]
A_t=(q_t+L[t]) mod 10
B_t=(q_t+b_t) mod 10
q_(t+1)=A_t+(g_t ? Y[t] : B_t)
Lnext[t]=floor((q_t+L[t])/10)
Hnext[t]=b_t
Ynext[t]=B_t   (G only)
q_8=q_0
```
Root has L=0, H=g, Y=1, the original genuine leading carry. Restrict the first column to 17,8,17,8,17,8,17,8. Thus every G output has outer digits 1 and 7, and every F output has odd outer pair sum 17; every actual output is nonpalindromic. The initial positive seed also has odd outer sum 17.

At a cut vertex v, keep a finite suffix w of exactly K mirrored pair coefficients and a true center c (absent or a decimal digit). For each actual phase, carry-normalize w from L[t], then the actual center coefficient 2c if present, and reverse(w). Require the resulting outgoing high carry to equal H[t]. For G use Y[t] at the first cap column and the computed high digit of the previous column thereafter. In G from even to odd, the actual center is the last high digit (or Y when K=0). In G from odd to even, append the genuine extra pair (old center output digit + last high digit, or Y when K=0). Exactly then the true folded pair count grows by one. Advance the cut by one spatial graph edge v->v', requiring its phase-(t+1) coefficient to equal the newly exposed first output pair. Remove that first pair from the cap, retaining K pairs. Otherwise keep the cut and K pairs. This uses the true terminal rather than an independently selected inlet or a fake center.

For each phase the concatenation of the root-to-v exterior path and cap normalization is a complete genuine original carry path. When the cut advances, the new edge supplies a real next-phase coefficient; future phases are checked against v'. The exterior does not change at already existing positions except by its time-periodic column evolution. If a nonempty eight-clock macro cycle of these states is found, choose the root path to its initial v and realize each q by high digit min(9,q), low digit q-high, with the actual optional center. The head q0=17 ensures positivity and time-zero nonpalindromicity. On each macro lap, the entire spatial path is extended by exactly two edges per eight clocks, without removing prior columns. Repeat the finite sequence of exact macro edges forever. Induction gives a genuinely growing ordinary integer orbit with all-time nonpalindromicity. The original Lean soundness bridge would then need to be instantiated and kernel-checked.

Restricting the advancing cut to a cyclic SCC loses no periodic macro cycle: any such cycle's spatial vertices follow a closed directed walk, so all are in one cyclic SCC. A fixed-width cap is not a fixed spatial period or fixed exterior prefix: arbitrary paths through the component are allowed. This is a sufficient positive certificate format, not a general exclusion for all Lychrel seeds or unbounded caps.

## Executed exact graph search

Reconstructed the reachable spatial graph independently using uint32 keys for 8 low bits, 8 high bits and four delayed digits. The first-column restriction yields 244,769 reachable vertices and 263,568 labeled edges, with all three recurrent SCC sizes 1,104,20,20 (1,144 cyclic vertices). The original unrestricted graph has 244,785 vertices and 263,584 edges. For every cap state at phase zero, enumerate all eight exact clocks, including both genuine growth extensions. DFS over the resulting finite macro graph, without any fixed cycle-length limit.

| K | macro states | macro edges | closed cycles |
|---:|---:|---:|---:|
| 0 | 12,584 | 12 | 0 |
| 1 | 239,096 | 218 | 0 |
| 2 | 4,542,824 | 3,652 | 0 |
| 3 | 86,313,656 | 68,134 | 0 |

Every listed state was visited; no macro cycle was found. These are bounded-cap exact computations, not a kernel-certified exclusion or an all-width claim. Code is in free_exterior_center.cpp. Run:
```sh
g++ -std=c++17 -O3 free_exterior_center.cpp -o free_exterior_center
./free_exterior_center 3
```

Earlier controls in this session: direct deterministic center-relative quotients of both period-20 and the period-48 published exterior rings verified all eight physical exterior phases. For all canonical initial suffixes of length 0..2, all 11 true center choices, and all spatial offsets, cap bound 32 and horizon 500, all trajectories left the bound (or joined a previously exiting trajectory); 79,420 starts per Q20 ring and 190,608 for Q48. This does not establish eventual escape without a cap bound. A separate arbitrary-middle boundary invariant search (exact exterior prefix and true centered suffix synchronized by the growth bit) found no universal safe class for combined widths 2..5. That abstraction allowed fresh unknown interior carries, so it does not exclude an actual invariant with additional middle structure.

## Status and next constructive target

No actual witness. The direct free-exterior approach is distinct from a fixed Q20-to-p3 moving seam. It can close at arbitrary temporal multiples of eight, with no fixed spatial ring. The remaining task is to obtain a positive macro cycle with a wider or adaptively represented cap, or replace the stationary exterior assumption. Do not interpret the finite census as evidence that all finite caps are impossible.

Serotine registration returned AGENT_LIMIT; local Lean/lake unavailable. No new kernel replay was performed, no original definitions modified, no branch created.
