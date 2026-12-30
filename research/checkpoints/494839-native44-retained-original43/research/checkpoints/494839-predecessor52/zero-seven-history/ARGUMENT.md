# Shared inverse of actual40 [2,0,7]

The [source](Terminal40ZeroSevenHistory.lean.txt) assumes original capsB, an independent offset b in {0,80,160}, 和 the actual prefix at b+40 equal to [2,0,7]. Width at least3 is supplied by the existing caps_width_four theorem.

The actual stationary39 edge first forces second39=9 和 the normalized inward carry through third39 equal to1. Its third output is
7=(z39+1)%10+(z39+H39(3))%10.
The same actual38 predecessor, whose head is6, bounds z39 by13. At z39=9 the output is0. For10<=z39<=13, the output identity becomes26=2*z39+H39(3). The actual binary carry therefore gives z39=13 和 H39(3)=0.

Equality in the actual38 predecessor bound forces second38=3, third38=9 和 H38(3)=1. The conclusions are prefixes 和 suffix carries of the same original rows:

| Actual row | Prefix | Actual suffix carry at depth3 |
|---|---|---|
| b+39 | [10,9,13] | 0 |
| b+38 | [6,3,9] | 1 |

Eight private list/normalization/inverse helpers are copied unchanged from the credited Terminal40ZeroThird source. The sole new arithmetic specialization is symbolic; no transition census is generated.

The target carry at39 is0. The stationary-nine dual hypothesis at that target is therefore absent; this result does not assert a contradiction. Both C5 continuations may consume the shared history.
