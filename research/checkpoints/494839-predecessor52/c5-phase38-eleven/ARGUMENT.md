# Original38 eleven-prefix history

## Statement 和 status

The complete excluded Lean source proves a proposed necessary condition under original capsB 和 an independent offset b in {0,80,160}. Its sole extra premise is the actual phase-38 four-prefix [6,3,9,11]. The conclusion fixes the same phase-37 four-prefix [12,11,4,5], its actual H37(4)=1, 和 the fifth-coordinate bounds Q37[4]<=14 和 Q38[4]<=9.

Compilation, official replay 和 axiom auditing remain pending. This is a source candidate, not a new accepted theorem or a full C5 exclusion.

## Exact argument

The stationary37 edge has known head12 和 physical left-low inlet1. Its four output equations force second37=11 和 exactly two possible original four-prefix/carry combinations:

| Original37 prefix | H37(4) |
| --- | --- |
| [12,11,4,5] | 1 |
| [12,11,9,5] | 0 |

The same moving36 edge has known head13 和 left-low inlet0. Its first two outputs [12,11] force second36 in {8,17} 和 third36 in {3,12}. In the second phase-37 alternative, its next two outputs [9,5] force fourth36=15, fifth36=9, 和 actual H36(5)=0. Normalizing that same five-prefix gives L36(5)=1. The target carry is the actual H37(4)=0. Thus the accepted MovingNineTail endpoint applies at depth5 to the same36->37 edge 和 rules out this alternative. No source/target suffix carry is equated.

For the surviving phase-37 prefix, moving36 forces fourth36 in {1,10} 和 fifth36 in {4,13}. At the next coordinate the low digit is at most9, while the corresponding high digit is at most5. Hence the actual phase-37 fifth coefficient is at most14. The stationary37 equations then give (Q37[4]+H37(5))/10=1 和 Q38[4]=Q37[4]%10+(Q37[4]+H37(5))%10. Together with the actual binary inlet 和 Q37[4]<=14, this gives Q38[4]<=9.

All prefix inlets are extracted from the existing caps_window_partial_edge theorem at their original time. Moving36 uses k->k-1, while stationary37 uses k->k. Width6 comes from caps_width_six, so the depth-six projection introduces no extra width hypothesis.

## Scope

This common result removes the fifth38=14 alternative when the first surviving second-C5 history is specialized later. No other C5 branch is excluded here. Phase37 has clock0; this proof never invokes a clock1 stationary-tail theorem on that edge. The sole tail contradiction is on moving36.

The seven private list/projection helpers are exact copies from root source887d5a85; caps_edge_at is copied from PrefixWindowCaps. All new arithmetic uses symbolic bounded quotient-bit cases. No transition table, native solver, numerical search, or new census was run.
