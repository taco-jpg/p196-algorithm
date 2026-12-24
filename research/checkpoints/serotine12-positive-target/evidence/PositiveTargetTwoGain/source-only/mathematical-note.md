# Same-target restriction at an exact odd gain of two

Status: source-only Lean draft. No native compilation, kernel replay, imported axiom audit, or trajectory evaluation has run for this module. Its three new endpoints 和 the imported positive-target drafts await the canonical gate. The exact source hash is recorded in `source-manifest.json`.

## Statement scope

Let the actual source row be `P t` 和 the actual target row be `P ((t+1)%228)`. The supplied boundary states are `s,z`; the supplied predecessor states are `p,q`. Retain original `LeftCaps228 P`, both boundary realizations, both predecessor realizations, both `GoodPredecessor` predicates, 和 the original `RefinedBoundaryEdge t s z`. Assume odd `t`,

\[
s.\mathrm{run}+\mathrm{move}(t)+2=z.\mathrm{run},\qquad z.\mathrm{run}\le18.
\]

Write `c=s.carry` 和 `l=(tableFrame (t%76)).lowIn`. The source-only endpoint `actual_two_gain_target_pair` produces the same physical decomposition

\[
P(t)=(E\mathbin{++}[a,b])\mathbin{++}[4+10c,4+10c]
       \mathbin{++}9^{s.\mathrm{run}},
\]

\[
P((t+1)\bmod228)=D\mathbin{++}[w,z.\mathrm{defect}]
       \mathbin{++}9^{z.\mathrm{run}},\qquad q.\mathrm{previous}=\mathrm{some}(w).
\]

The actual inlet of the absorbed pair is `lowPort a b (exitCarry E l)=1-c`; its reverse exit is `c`. Its route is exactly

\[
\mathrm{Route}\bigl(\mathrm{state}(1-c,c),
   [4+10c,4+10c],\mathrm{state}(c,1-c)\bigr).
\]

The actual target predecessor 和 defect therefore satisfy

\[
w=\mathrm{previousOutput}(a,b,\mathrm{exitCarry}(E,l),c),
\quad z.\mathrm{defect}=\mathrm{defectOutput}(a,b,\mathrm{exitCarry}(E,l),c).
\]

The endpoint retains the original target crop equality, the exact equation for the supplied `q.inlet`, the bounded actual prefix, 和 the full reverse-exit `highGuard` from the original edge. It does not introduce a replacement guard or a free target state.

## Exact argument

1. The original odd `RefinedBoundaryEdge` gives `z.carry=s.carry`. Its nonabsorbing alternative contradicts the exact gain-two equation, so `s.defect=4+10c`.
2. Accepted `Positive.actual_positive_predecessor`, applied to the same supplied `p`, gives `p.previous=some(4+10c)` 和 `p.inlet=1-c`. No source-pin theorem is reproved.
3. Accepted `realizes_pair` gives an actual prefix `F` with `P t=F++[4+10c,4+10c]++9^s.run` 和 `p.inlet=exitCarry F l`.
4. The pending general positive-target adapter supplies the same physical absorbed word `B` with `B.length+s.run+move t=z.run`, so `B.length=2`. Cancel the identical old terminal nines in its source equality 和 the equality from step 3. Core Lean `List.append_inj'`, using equal suffix lengths, identifies `B=[4+10c,4+10c]` 和 `F=E++[a,b]`.
5. The actual source prefix equality gives `lowPort a b (exitCarry E l)=exitCarry F l=p.inlet=1-c`. Bounded source normalization gives `c<=1`. At `c=0`, reverse-normalizing `[4,4]` from1 exits0; at `c=1`, reverse-normalizing `[14,14]` from0 exits1. Thus the same absorbed word has reverse exit `c`.
6. Substitute these two physical ports into the general adapter. Its existing output, crop, inlet, route 和 high-guard equalities are preserved.

The proof does not enumerate trajectories or reconstruct a neutral grammar. The bound18 suffices; no nonempty-`E` premise or eighteen-tail numerical certificate is needed.

## New target exclusion

`actual_two_gain_target_previous_ne_extreme` additionally takes `RefinedGoodBoundary ((t+1)%228) z` 和 `PinnedPredecessor ((t+1)%228) z q` for the same target. It concludes

\[
q.\mathrm{previous}\ne\mathrm{some}(18\,s.\mathrm{carry}).
\]

The target phase is even because `2` divides228. For `c=0`, the actual pair entrance ports are `(1,0)`. If the emitted predecessor were0, the pending scalar port lemma would make the emitted defect odd. The strict carry-zero band makes that defect5 or7; the accepted predecessor pin allows respectively8/17 or2/11, excluding0. For `c=1`, actual ports `(0,1)` with emitted predecessor18 would force odd defect11 or13; the accepted pin allows respectively7/16 or1/10, excluding18. These arguments use the two pending `PositiveTargetExtreme` corollaries directly.

`actual_two_gain_target_previous_ne_extreme_of_clock` obtains the target pin with accepted `actual_pinned`. Its complete original physical carry-clock hypothesis `hC` remains explicit. The lower-level consumer keeps the target pin explicit instead. Neither variant derives a carry clock from a projected route.

## Limits 和 pending obligations

All three Lean proof bodies are present without placeholders or new axioms. They remain uncompiled drafts; source review cannot establish elaboration or kernel acceptance. The positive-target adapter, scalar ports, 和 extreme-target module are explicit pending dependencies. The original exact228 cap, the refined edge, the target strict band, 和 either the supplied target pin or the original `hC` are genuine hypotheses. The source makes no claim of cap existence, membership in the196 orbit, global cap impossibility, or resolution of P196.
