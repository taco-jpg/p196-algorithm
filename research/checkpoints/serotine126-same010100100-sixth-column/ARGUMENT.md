# SAME010100100 sixth-column checkpoint

Status: computational extension complete; new arithmetic source complete but UNCOMPILED; physical transport in progress. P196 remains unresolved.

## Exact reuse
The only inputs are PREPARED_INPUTS.json and the 3072 saved fifth survivors at f74be6d342769544b30faae8f9ba3bee1e5b9c59. The earlier 2,607,104 fourth-to-fifth candidates were not rerun. No accepted theorem was recompiled or replayed. A single new execution tested 3072*19*512=29,884,416 sixth extensions.

Let q_t=(iterPairs s L t).2 and W_t=(iterPairs s L t).1. Write d_t=q_t 3, y_t=q_t 4, z_t=q_t 5; B_t=carry q_t(W_t-4), C_t=carry q_t(W_t-5), E_t=carry q_t(W_t-6). The saved record fixes every d_t,y_t,B_t,C_t and the actual low-four carry. The new test uses (z_t+E_t)/10=C_t, actual low-five inlet (y_t+carry q_t 4)/10, and the exact nongrowth/growth emissions. Its nine new E_t values are a necessary relaxation of a physical word, not an assertion of realizability.

## Actual result
44,440 extensions retain 1,136 of the3072 old fifth histories,75 of the83 old fourth paths, and all11 fourth pairs. The old154 correlated tuples(d0,y0,d6,y6) shrink to111. The43 removed tuples are in summary.json. The complete44440 records and2305 projected six-coordinate tuples are preserved. Finite survival does not prove physical existence; finite failure is not a P196 verdict.

## New symbolic obstruction under development
For the SAME actual history, d0=9 and d6=5 imply y6 is not9. This new claim does not assume y0=4. The accepted initial_nine_fourth_trace gives B2=0,B4=B5=1 and d1=d2=18,d3=17,d4=15,d5=12.

Assume y6=9. The fifth equations first force y2=8: growth1 gives y2>=8 and C2's quotient gives y2<=9; y2=9 forces C2=0,y3=9,y4<=8, contradicting B4=1. Hence y3=17+C2, the actual high quotient at3 forces B3=1, y4=16+C2, y5=13+2*C2+C4, and y6=7+4*C2+2*C4+C5. Thus C2=0,C4=1,C5=0,y3=17,y4=16,y5=14. Growth1 with y2=8 forces B1=0,y1=9,C1=0. These deductions use actual shared cuts, not independent scalar rows.

Now the actual sixth quotient at2 gives z2<=9. Growth1 gives z2=(z1+1)%10+9, so z2=9. The same C2=0 forces E2=0. Nongrowth2 then gives z3=18. Its actual high quotient forces C3=1. Growth3 gives z4=17. Nongrowth4 gives z5=15+E4>=15, whereas the SAME C5=0 demands z5<=9. Contradiction.

The complete arithmetic proof body and full imported type are saved. They have not run through Lean. The next source obligation is to bind these scalar premises to the SAME iterPairs trajectory by reusing accepted fifth-history/initial_nine_fourth_trace APIs plus Foundation emissions at index5. No additional width premise is needed: the accepted physical_fifth_history derives all widths>=6 from initial749. No future terminal-row premise is used by the local symbolic contradiction; the eventual consumer will preserve the original full caller premises.

## Resume without duplication
Do not rerun the new29,884,416-case producer unless a concrete specification error is found. Reuse all saved output bytes. Do not claim the new Lean source compiles before an authorized native gate. No active Lean tree, ref, workflow, registry or native process was changed. Issue481 direction announcement:8054393748.
