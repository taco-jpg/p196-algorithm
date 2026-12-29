# Three-row induction limitation

The accepted tenth profile fixes the source13/14/15 state at cut10 to (1,0,0,0,1,1,9), in loA,hiA,loB,hiB,loC,hiC,prevB order. The new source records three literal Column instances:

| Source state | Coefficients x,y,z | Destination state |
|---|---|---|
| (1,0,0,0,1,1,9) | (4,9,18) | (0,0,0,0,1,1,9) |
| (0,0,0,0,1,1,9) | (4,8,17) | (0,0,0,0,1,1,8) |
| (0,0,0,0,1,1,8) | (4,8,16) | (0,0,0,0,1,1,8) |

At allowed base160 the source13/14/15 scalar coefficients are4/8/16, with scalar carries0/0/1. Both final last-cell identities hold:2*4=8 and8+8=16. Every Column boundedness premise is retained. A contradiction from the three-row Column relation plus these shared scalar exits alone would therefore be false.

This witness does not assert the original caps predicate, the phase11/12 coupling, phase16 or any subsequent edge. It identifies the need to retain additional rows when pursuing a whole-branch induction. No numerical diagnostic, finite predicate query, existing graph, or accepted native was replayed. The source remains uninvoked until Root's first original.
