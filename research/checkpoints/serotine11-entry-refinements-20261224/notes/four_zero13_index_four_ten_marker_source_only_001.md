# Actual value-ten marker transport — source-only

Status: complete Lean source; no native compilation, kernel replay, or imported endpoint audit has been executed for this target. The exact e06 dependency still requires genuine native006 acceptance before this target can enter a native gate. R90's generic marker/output result is already accepted from its original CI evidence. This record does not assert conjecture resolution or branch exclusion.

## Same actual history

Fix the existing inputs `t,L,W,d,e,g`, with `110 ≤ t`, the literal `NongrowthRun t L 4 d e`, the supplied canonical `g` at `orbit 196 (t-4)`, its overflow carry1, 和 the same postgrowth coefficients `e1=e3=0`, `e4=10`. The e06 endpoint chooses `h,U` at `orbit 196 (t-5)` while retaining both full coefficient joins:

- `nextColumns (columnSum h U) U i = columnSum g W i` for every `i<W`;
- `nextColumns (columnSum g W) W i = columnSum e L i` for every `i<L`.

The proof keeps precisely these witnesses 和 joins. It also retains `U+1=W`, `W+1=L`, the overflowing carry of `h`, the prefix `[9,9,10,9]`, `h4=g4=9`, the low/reflected `g` carries0/1 at indices4 和 `W-4`, 和 the inward `h` carry0 at `U-4`.

## Width 和 marker

The accepted `DecimalWidthGrowth.numeric196_width_bounds (t-5)` provides another canonical representation at the same ordinary orbit clock, with `(t-5)+11 ≤ 4*U` after canonical uniqueness. Since `t≥110`, the same retained width satisfies `U≥29`. No new width estimate is proved.

Apply accepted `ZeroGapCarryCompletion.source_prefix_output` to this complete admissible source `columnSum h U`. Its prefix output is `[10,9,0,carry_h(U-4)]`; the retained inward carry0 makes that exactly `[10,9,0,0]`. Its width is `U+1`, so the required output width≥4 follows.

The accepted `ZeroGapMarkerOutput.long_zero_gap_has_first_high_output` then selects `j` with `4≤j<U-4`, `h_j≤8`, 和 `h_i=9` for `4≤i<j`. Since the retained `h4=9`, `j=4` is impossible; therefore `5≤j`. The generic theorem also gives the original complete-source carry ports `carry_h(i)=1` 和 `carry_h(U-i)=0` for every `4≤i≤j`.

## Transport to the same g

The generic output strip is `nextColumns(h,U,i)=9` for `4≤i<j`, with `nextColumns(h,U,j)=h_j+10` in `[10,18]`. The inequalities `j<U-4` 和 `W=U+1` place every used output index below `W`. Apply the retained full h-to-g equality at those exact indices, giving `g_i=9` on `[4,j)` 和 `g_j=h_j+10` in `[10,18]`. This uses the supplied actual `g`, not a new word chosen independently.

No second-growth or LowExit theorem is imported. No coefficient property at `e_j` is asserted. The result narrows the same actual e4=10 history by locating a physical high marker in its immediate actual predecessor; it neither excludes this branch nor proves that it occurs.

## Native obligations

The source has one public theorem. The prepared imported audit checks its full elaborated type 和 axiom inventory. The target still requires a strict compile, official replay of that exact object, 和 the imported audit after all exact imported receipts are accepted. No native007 controls are created by this source packet.
