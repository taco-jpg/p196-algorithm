# SAME G8/G5=8: two surviving ancestor rows

Status: complete Lean source/full imported audits, author text comparison 36/36, independent review pending, native compilation/replay/audit 0. P196 remains open.

## New consequence

The original23 hypotheses of actual196000_terminal100_ten_eight_eight_ancestors remain unchanged. The complete previous conclusion is the first conjunct. The original canonical tuple a/K, e/J, b/H is selected once; its complete previous witness is retained.

Under the existing branch G3=10, G4=8, G5=8, the SAME Q/S rows satisfy:
- Q5=10, ordinary Q6=1, reflected Q5=1, reflected S6=1.
- Either (Q4,S4,S5,ordinary S6)=(7,13,4,0), or (16,17,14,1).

No D6, width, carry, row-map or witness assumption is added to the actual endpoint. The result does not exclude the whole G8/G5=8 branch.

## Exact arithmetic reduction

The retained ancestor alternatives for U4=10 give (Q4,S4,reflected S5)=(7,13,0) or (16,17,1). The original S-to-Q flat emission at5, ordinary S5=1, SAME Q5=1+9*reflected Q5, plus S4<=S5+10 give three rows:
(7,13,10,4,1,1), (16,17,1,10,0,0), (16,17,10,14,1,1),
ordered as (Q4,S4,Q5,S5,reflected Q5,reflected S6).

The middle row is impossible. Its original B-to-S edge has B4=8+9p, ordinary B5=p, S5=10. The existing growing_actual_interior_balance is used with A=8, B=2 at index5; it gives B5=2+9r, ordinary B6=r. The existing growing_output_bounds with A=2 at index6 gives S6>=1.

With ordinary S6=1, reflected S6=0, the SAME flat S-to-Q map yields 3<=Q6<=18. The original Q-to-U growing map has Q5=1, ordinary Q6=0; its delayed term is (1+(Q6+innerQ)/10)%10. The new small scalar proves U6>=2. This contradicts the complete retained parent's U6<=1.

Both remaining rows are returned with their exact ordinary S6 values. Every interior bit is the corresponding original carry, never a separately chosen bit.

## Reuse / boundaries

The complete physical_ten_ancestor_eight_upper result is retained. TenElevenGrowingPorts is retained without weakening. The accepted growing_actual_interior_balance and growing_output_bounds APIs are invoked directly; their generic proofs are not duplicated.

The physical endpoint explicitly assumes 7<=H, derives 7<=J/K and all active5/6 guards from J=H+1, K=J, L=K+1. The actual endpoint obtains the stronger H>=8 from its original complete witness. Reflected5/6/7 ports use the original row widths.

## Verification limits / history

Six selected source/audit bodies have exact immutable Git readbacks. Four complete public contracts have14/11/21/23 inputs; seven audit examples include complete expansions. The full7132-character source parent,34296-character expanded parent,1792-character named witness and6312-character expanded witness are retained.

The first author comparison passed36/36. No source repair or Lean failure occurred in this packet. Earlier pre-dispatch interruptions have no execution credit. Preliminary checkpoint87196142c4e2c45eb1205ca6a4ca8d0c98ee7205 is preserved.

No Lean compiler, Lean parser, official replay, enumeration, workflow, ref or branch action was performed by this author.
