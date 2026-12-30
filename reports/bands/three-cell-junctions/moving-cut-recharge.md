# V3MovingRecharge: actual-carry recharge with moving inner cuts

**LEAN-VERIFIED.** This package supplies complete original W20/V3 junction identities for a coupled neutral conversion, resolves its returned carry mismatch, and charges the absorbed inner tile to the ordinary decimal orbit's counter. It also proves the actual post-conversion boundary conditions through the first required moving repair. The remaining problem is a source-compatible return with a sustainable counter budget. No such return, invariant class, decimal Lychrel witness, or decision about196 is supplied.

**Current follow-through for the displayed returned-state pairing:** [V3MovingCarryFailure](moving-carry-failure.md) proves the next three complete original splices at phases11–13, then `Left.phase14_equal_inlets` gives both actual inlets0. The opposed-carry premise of this prescribed neutral formula therefore fails at14. Its later right-only factorizations are conditional diagnostics, not a whole continued trajectory. Different actual returns or channel states remain outside that scoped failure.

## Exact setting and attribution

The background words `B t`, `U t`, `V t`, `C t`, the actual carry normalizations, and `mwNextJ` are the existing definitions in `V3JunctionClosure`, `V3JunctionTail`, and `V3NeutralChannel`. Write

\[
\operatorname{word}(L,q,R)=L\mathbin{++}9^q\mathbin{++}R.
\]

The complete symmetric template is `MovingWall.mwtm B U J V C a k`; `a` counts outer U tiles and `k` counts inner V tiles. These counters are distinct from a neutral-run length.

Theorem7 of [REPORT_220](../constant-runs/exact-band-algebra-paper.md) already gives the erosion/absorption law for neutral spacers and nonuniform4/14 production of9s. That local production mechanism is prior work. `PaperBandBudgets`, [`AgentW27TwelveEdgeNineRecharge`](../../boundaries/centre-renewal/twelve-edge-nine-recharge.md), [`AgentN24HybridNeutralLatticeFront`](../mixed-band-interfaces/hybrid-neutral-lattice-front.md), and `Agent6NineRailCentreRenewal` provide relevant prior formalizations or differently scoped constructions. This package adds the actual complete W20/V3 coupling, its compatible returned caps, and its exact moving-cut accounting; it does not relabel the old production law as a discovery.

## Mirrored left source and the consumed packet

For any bounded prefix P, w in {6,15}, and y in {7,16}, the source

\[
L=P\mathbin{++}[w,y,4]
\]

has actual low exit0. `Mirror.paired_left_recharge` establishes its even/odd transport, including the intermediate actual low exit1 and returned actual low exit0. The intermediate suffix is `[13,11,14]`; the returned suffix is `[7+κ,4,9]`, where κ is the actual carry of the computed remainder. This is a local suffix statement, with no cap return assumed.

`Consumed` appends a separate transient packet:

\[
A_0=\operatorname{word}(L,n+1,[14]).
\]

The actual low exit of A0 is1. The even transport gives `word(L1,n,[4,4])`, whose actual low exit is0. The following odd transport gives the returned mirrored cap followed by `9^(n+3)`. The source coefficient14 is consumed. Its regeneration has not been proved.

## Two complete coupled splices

The right source is

\[
R_0=[4,9,14,2,9,10],\qquad R_1=[14,14,4,7,12,0].
\]

Their actual high exits at phases2 and 3 are0 and 1. At the second step the complete right output is

\[
9^3\mathbin{++}[15,4,1]\mathbin{++}V_4.
\]

Define `R2=[15,4,1]++V4=[15,4,1,4,10,10]`. Its actual high exit at phase4 is1.

The original left recharge ending in14 would return low exit1, conflicting with this high exit. `Converter` records that exact failed coupling. `Coupled` supplies a different actual left source:

\[
L_0=U_2\mathbin{++}[6,7,4],\quad
L_1=\operatorname{leftEven}(2,L_0,0,1),\quad
L_2=\operatorname{returnedMirror}(2,U_2,6).
\]

For any n,q≥0, define

\[
\begin{aligned}
A_0(n)&=\operatorname{word}(L_0,n+1,[14]),\\
A_1(n)&=\operatorname{word}(L_1,n,[4,4]),\\
J_0(n,q)&=\operatorname{word}(A_0(n),q+1,R_0),\\
J_1(n,q)&=\operatorname{word}(A_1(n),q,R_1),\\
J_2(n,q)&=\operatorname{word}(L_2,n+q+6,R_2).
\end{aligned}
\]

`Coupled.first_complete_splice` and `second_complete_splice` prove

\[
\begin{aligned}
\operatorname{mwNextJ}_2(J_0(n,q))
 &=U_3\mathbin{++}J_1(n,q)\mathbin{++}V_3,\\
\operatorname{mwNextJ}_3(J_1(n,q))
 &=U_4\mathbin{++}J_2(n,q).
\end{aligned}
\]

Every source bound, carry condition, and port equality in these two identities is discharged. Neither endpoint assumes an accepted edge or a cap return. They include n=0 and q=0.

At the returned state, `lowCarry 4 L2=0` and `highCarry 4 R2=1`, so the actual carries remain opposite. The neutral count increases by4, from `(n+1)+(q+1)` to `n+q+6`. One transient14 has been consumed and one V tile has been absorbed. Positive neutral growth alone therefore does not supply a sustainable cycle.

## Ordinary decimal meaning and the exact tile cost

`Ordinary.trim_edge_iff_junction` changes only `pJR`, the inner cut at the junction, in the existing full MovingWall edge. For every bounded source J and every r≥0,

\[
\operatorname{mwedgeOK}_{10}(\operatorname{trimEdge}(t,r,J,K))
\iff
\operatorname{mwNextJ}_t(J)=U_{t+1}\mathbin{++}K\mathbin{++}V_{t+1}^{r}.
\]

All nonjunction conditions come from the existing actual-carry background theorem. This equivalence retains the full original edge checker; integer equality does not replace word equality.

For the coupled pair, the checked inner cuts are1 and 0. Both centre cuts are1. `Ordinary.ordinary_pair` uses the existing `MovingWall.mwedge_step` soundness theorem to prove, for a,k≥2,

\[
\operatorname{step}_{10}^{2}
 \bigl(\operatorname{val}_{10}(\operatorname{mwtm}(B_2,U_2,J_0,V_2,C_2,a,k))\bigr)
=\operatorname{val}_{10}(\operatorname{mwtm}(B_4,U_4,J_2,V_4,C_4,a,k-1)).
\]

Here `step 10` is ordinary decimal reverse-and-add. The theorem also provides nonpalindromicity of both source integers. Its purpose is the exact counter accounting for this conversion, not a finite-survival record. The outer counter stays fixed; the absorbed tile costs one inner tile.

## Actual continuation from the returned caps

The returned state can itself be a starting family. A successful invariant based there would not need to regenerate the transient14 used to enter it.

`PostConversion` computes the right caps at phases4 through10:

| Phase | Right cap |
|---|---|
|4|`[15,4,1,4,10,10]`|
|5|`[5,10,5,5,5,2]`|
|6|`[12,0,11,10,10,4]`|
|7|`[2,3,2,3,2,5]`|
|8|`[5,6,4,6,4,10]`|
|9|`[15,11,10,10,10,5]`|
|10|`[11,4,2,2,1,11]`|

`PostLeft` starts at the concrete L2 and computes the left cap using these actual right exits. It proves the source bounds, actual carry opposition, and required odd left ports. Thus `PostLeft.complete_steps` gives six **complete original** fixed-cut splices, indexed by n<6:

\[
\operatorname{mwNextJ}_{4+n}
 \bigl(\operatorname{word}(L_n,q+\operatorname{growth}(4+n),R_n)\bigr)
=U_{5+n}\mathbin{++}\operatorname{word}(L_{n+1},q,R_{n+1})\mathbin{++}V_{5+n}.
\]

The q in this formula is the output run length of that individual step; each even input has one additional neutral coefficient. The statement does not silently hold the neutral count constant along the chain.

At phase10 the actual right port is `[6,5,2]`, which is unequal to V11. `post_fixed_port_failure` rules out a unit-inner-cut splice for this exact cap, independently of the bounded earlier word. Keeping the complete port instead gives

\[
R_{\mathrm{repair}}=[1,6,6,4,3,3,6,5,2].
\]

`PostLeft.complete_moving_repair` proves the full zero-inner-cut splice with the actual left cap, and `repair_carries` proves actual opposition at phase11. The non-V port is retained in the new cap.

For the twelve-step block beginning at phase2, zero inner cuts at phases3 and 10, with every other inner cut equal to1, leave the total inner budget one tile below a returning cycle's requirement. `post_budget_obligation` proves this exact ledger. It neither supplies the remaining steps nor excludes a different moving-cut schedule or a return based directly at phase4.

## Verification and remaining obligation

Seven Lean4.19 modules expose41 audited endpoints. Each public source was compiled on one CPU with an8GiB address-space limit and independently replayed by the version-matched official `lean4checker`. The six contributed modules retain their frozen private source provenance. The shared `word_bound` helper is imported rather than duplicated. Root's ordinary-integer bridge receives a separate semantic review.

The open construction obligation is an actual source-compatible cap return, or a closed invariant family, with every boundary condition and every counter cost accounted for. This package does not prove that obligation. It supplies a concrete compatible state and the exact repair/cost equations that a completion must satisfy.

The unmodified repository gate `python3 tools/verify.py --changed 4e2e713003d97114c93a9b5a1cfb5b9ae2725893` completed **ALL CHECKS PASSED**: seven builds, seven fresh official independent kernel replays, and 41 standard-axiom endpoint audits. It used one CPU, an8GiB limit,113.480 seconds, and 614148KiB peak child RSS. The exact ordinary bridge received an independent semantic review, including the possibility that final k−1=1 when the initial k=2; the theorem does not assert another step in that case.
