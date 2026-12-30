> **English reading copy.** This is a translated presentation of [the preserved source](ARGUMENT.md). Historical identifiers, paths, evidence, status, and limitations retain their original meaning; this reading copy does not revalidate them.

# Original53 depth3 high-port history

Status: complete Lean proof source, **UNCOMPILED / NOT REPLAYED**. This is a new necessary relation for original caps, not an accepted theorem or an active constructor cut.

## Exact scope

For an original `capsB width rows=true`, width at least3, use each actual start `t=53+80*k.val`, `k:Fin3`, independently. Let `z=Q_t.getD2 0`, `r=z%10`, and

- `u=JointChargeSupport.highCarry t Q_t 3`;
- `v=JointChargeSupport.highCarry (t+2) Q_(t+2) 3`;
- `w=JointChargeSupport.highCarry (t+3) Q_(t+3) 3`.

Each is the exit of normalization of the reversed SAME-row suffix after dropping3 coefficients. These are depth3 ports; the depth2 inlets at54/56 remain distinct.

The proposed `CarryHistory` is:

| r | Necessary ports |
|---|---|
|0|v=0|
|1|u=0, v=1, w=0|
|2|v=1|
|4|u=1, v=0|
|5|v=u, and u=1 implies w=0|
|6|u=1, v=1|
|7|u=0, v=1|

No completeness or realizability is claimed for these local alternatives.

## Retained algebra

The existing joint53 support writes the source prefix as `[12,10+4*d,10*d+r]`, where d is0 or1 and r lies in[0,1,2,4,5,6,7]. Let e be the actual depth3 high carry at54. The original same-prefix equations give:

- row54 prefix `[5,1+9*d,p]`, with `p=2*r+1+u`;
- row55 prefix `[7,6,q]`, with `q=(p+d)%10+(1-d)+(p+e)/10`;
- row56 prefix `[14,12,s]`, with `s=q%10+(q+v)%10`;
- row57 second `a=(s+1)%10+2+(s+w)/10`.

The already accepted `OuterSecond53.caps_second_trace` supplies both middle prefixes; it also ensures q+v<10. The already accepted `OuterSecond57.caps_outer_second57` supplies a in{2,7,9}. With bounded coefficients and binary ports this forces s in{4,6,9,13,15}; s=9 additionally forces w=0. Substitution yields the table above. The p=9 branch must retain both choices of d and e; the draft does not infer unique carries from merged diagnostic representatives.

These formulas are an independently written mathematical argument. Their Lean version uses six closed finite implications over the original four-edge `partialEdgeB` checker, the existing joint support, exact middle prefixes, original head guards and actual second57 domain. It does not rerun the earlier eight-edge joint diagnostic or build a new transition census.

## Direct next-column obstruction

At width at least4, let x=Q_t.getD3 0 and a=highCarry t Q_t 4. The original physical identity is

`u=(x+a)/10`, with `a<=1`.

Hence the draft proves the following conditionally on successful verification:

- r in{4,6} implies x>=9, and x=9 implies a=1;
- r in{1,7} implies x<=9, and x=9 implies a=0.

Thus it would exclude actual four-coefficient extensions with r in{4,6},x<=8, or r in{1,7},x>=10. The boundary9 is not dropped. This is an original-cap, shared-row restriction, with no frozen root-mask premise. No unary solver gain, cap witness, all-width exclusion or P196 conclusion is claimed.

## Files and ownership

`OuterThird53PortsFinite.lean.txt` proposes the exact finite four-edge checker, `CarryHistory`, `history_of_check` and `history_of_four_edges`. Its two simple port projections feed the physical result; they are not counted as separate discoveries.

`OuterThird53Ports.lean.txt` proposes `caps_high_port_history` and `caps_fourth_obstructions`. The adapter uses actual take3,take3,take3,take3,take2 prefixes and actual suffix carries, including the empty omitted suffix at width3. The fourth-cell endpoint separately requires width>=4. Existing append-normalization and prefix-transfer scaffolding is reused.

Root retains the sole compiler/gate. Joint53 source1405717e has mathematical acceptance at rooteae1efde with2fresh replays/3audits; recoveryccd28a63/run51582456331 repairs one diagnostic-path reference without Lean edits; original53/57 is mathematically accepted at6a38 with3fresh replays/9audits, with recovery receipt98c2dca. Source/object acceptance for this NEW package is unresolved. No compiler, solver, propagation, Boolean census or diagnostic producer has been invoked here.

Fresh issue inspection found Terminal53, backward45..53, global49-third2 and phase51 second/lowCarry3 owned by494839. This distinct depth3 HIGH-carry scope was announced in issue481/comment8032418724; exact overlap feedback is still welcome. No existing owner source or active constructor input was changed.
