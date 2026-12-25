# Initial(9,6), row6fourth9, fifth6 obstruction

Status: COMPLETE_UNCOMPILED_SOURCE. Independent review 和 native verification are pending. Original decimal196 remains UNRESOLVED.

Use the same original iterPairs rows 和 actual paired columns. Write X_r for fourth, Y_r for fifth, Z_r for sixth; C_r is the high carry into fifth, E_r into sixth. The selected initial9 trace gives X1=X2=X3=18, X4=16, X5=14, X6=9 和 low fourth inlet1 at rows1..5.

InitialY0=6 gives Y1=Y2=12+C0, Y3=5+2C0+C2, Y4=14+2C0+C2, Y5=9+4C0+2C2+C4. The original trace forces B5=1. If Y6=6, the NG equation Y6=(Y5+1)%10+(Y5+C5)%10 with Y5≤16 forces Y5=12,C5=1. The displayed Y5 profile then forces C0=0,C2=C4=1; hence Y3=6,Y4=15.

Actual sixth propagation gives Z2=(Z1+1)%10+(12+C1)%10≤12. The actual C2=1 cut 和 E2≤1 imply the NG image Z3≤6. The next actual cut gives C3=0; growth then yields Z4=Z3+6≤12. The actual C4=1 cut 和 E4≤1 give Z5≤6. This contradicts the actual C5=1 cut with E5≤1.

The proof uses seven private lemmas, each involving at most four Nat variables. The public proof merely composes these lemmas 和 has no omega call. No enumeration, earlier-row independence replacement, initial-sixth restriction, later-prefix assumption, or width-seven premise appears.
