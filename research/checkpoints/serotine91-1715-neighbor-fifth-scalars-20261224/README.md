# Private neighbor fifth-coordinate arithmetic

Status: COMPLETE SOURCE, UNCOMPILED.

This excluded fragment contains two private cell definitions 和 seven private theorems for the owning OuterOne1715NeighborFifth module. It imports only PrefixObstruction. No public endpoint, ordinary-number witness or P196 verdict is asserted here. The owning researcher supplies actual-source, width, canonical 和 numeric transports.

The OuterCell 和 GCell definitions use the accepted10690 normalization from carrier2efb5d3b. The new proofs split the bounded high carry before solving a chosen arithmetic case. They do not combine several physical columns into one omega context.

The scalar conclusions are the exact requested ones:

- outer1 fixes source10 和 low carry1.
- second7 selects source6/low0/high0 or source15/low1/high1.
- third6 selects source9/low0/high0/future0 or source18/low1/high1.
- third15 fixes source18/low1/high1.
- fourth9, for10<=w<=14, fixes x+9=w 和 low0.
- fourth18 selects x+9=w/low0 or x=w/low1.
- delay_bounds proves w<=((x+v)%10)+10 和 (x+v)%10<=w-8 under those alternatives 和 v<=1.

For the last proof, x+9=w places x+v below10, while x=w places its quotient by10 at1. The proof uses Nat.mod_eq_of_lt or Nat.mod_add_div in the corresponding branch.

Every mathematical claim above has its complete Lean proof body in the source. Compilation 和 kernel verification remain pending. No finite row table was rerun. No workflow, active ref, main source or accepted proof object was changed.

The source is an integration fragment: copy its private definitions 和 lemmas into the owning namespace before the physical transports, avoiding duplicate definitions already present there. The exact signatures 和 source digest are in fragment.json.
