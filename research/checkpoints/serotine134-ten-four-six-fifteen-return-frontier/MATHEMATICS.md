# Task52 SAME low-second return

The source treats actual canonical rows [10,4,6+9*b,5+2*e+9*c], binary b/e/c 和 width at least5. It preserves the original e through Task49's full four-clock parent. Every mathematical result below is a candidate Lean statement; compilation remains pending.

## Exact incoming cover

The SAME predecessor is either NG at width W with [5,2,3+4*b,2+10*b+e+5*c], low[0,0,0,0,b], high[0,0,0,b,1-c]; or G at width W−1, forcing b=c=0 with [9,14,1+9*a,4+2*e+9*v], low[0,0,1,a,v], high[1,1,a,v,t]. Growing source width is at least7; L=7 implies v=0. Both alternatives retain one actual canonical witness, exact next width 和 every column join.

## Width exclusion

Widths5 和6 contradict reflected columns in the original row. At width7, central parity forces c=1, excluding growth. In NG, b=0 produces the three-step chain below, whose final [1,5,10,11] row invokes Task44's width bound at the SAME clock. For b=1, central parity in the first predecessor forces e=1; its next NG predecessor has central column9, impossible at width7. Thus W≥8.

## Guarded closed return

For b=0,c=1, the three SAME NG predecessors are:
[10,4,6,14+2*e] ← [5,2,3,7+e] ← [2,11,1,3+e] ← [1,5,10,11].

Original e remains in the first two rows 和 reflected carry cuts. Task44's incoming API at its parameter0 supplies the SAME G predecessor of the final row, width W−1 和 four earlier clocks. Task49's high-second cut forces its new a2=0. This returns to the input family [10,4,6+9*b2,5+9*c2], with e=0. Applying the new width bound to that actual returned row gives W≥9 in the guarded input arm.

Deleting one conclusion insertion recovers the entire Task49 wrapper byte-for-byte. Original witnesses, e, first-G alternative, four clocks, joins, carries 和 literal W=8→c=1 boundary all remain. The extension gives W−1≥8 at the original terminal 和 embeds the full further four-step return under b=0,c=1. Relative to Task44's original input, this is eight nested predecessor steps 和 width W−2.

## Exact remaining obligations

This is a guarded return, not a universal exclusion or uniform descent. The G b=c=0 branch 和 NG branches with b=1 or c=0 remain open, with complete contracts in RESIDUAL_OBLIGATIONS.json. No Task45–50 theorem is widened; V1's Task51 is separate.

## Evidence boundary

Eighteen private declarations are literal from Task44 source6e519. Seven new scalar lemmas use explicit binary cases 和 omega. Their58 new bounded cases/2128 states have38 satisfying assignments 和 zero counterexamples, captured once. No retained scalar, author, original, object, or native proof suite was replayed. Source/API checks are not kernel acceptance.
