# Parameterized first U-four transition — incomplete mathematical work

Status: PRELIMINARY_ARGUMENT_NOT_LEAN_VERIFIED. Direct owns formalization. P196 remains UNRESOLVED.

Retain SAME A/E/U rows, both incoming growths 和 NineRunState at i with phase k in {4,5}. Put j=i+1 and assume the supplied exit U_j=4. The existing outgoing profile retains T_j=R_j=Q_j=9. The actual E-growth emission with previous E_i=9, EL_j=0, EB_i=EB_j=1 forces E_j=14 和 EL_(j+1)=1.

Write b=carry A(j), c=carry A(Awidth-j), p=carry A(j+1), d=carry A(Awidth-(j+1)). The previous NineRunState gives A_i=k+9b. Combining the actual A→E growth equation with the A column equation gives
A_j+k+c=14+10p,
c=(A_j+d)/10,
p=(A_j+b)/10.
All four symbols are actual carry values with binary bounds.

Preliminary classification:
- k=4: A_j=9,p=0,c=1,d=1,b=0.
- k=5: either A_j=9,p=0,c=0,d=0,b=0; or A_j=18,p=1,c=1, retaining b,d as their actual bits.

For k=4, the published accepted GrowingNineUpperCutBoundary theorem at76077e9430c63e577964f1cc8cbce99c4023e75c applies to q=A,index j, giving E-back_(j+1)=0. Its exact conclusion concerns the next row. Original acceptance51844442989 is published at6bfc033f; R95 retains original object-custody recovery, so reuse requires its genuine-object path without recompilation.

The phase5 arms remain separate. Uniform post-four closure 和 disappearance of the A18 alias remain open. Preserve the original first-exit witness, alternating phase, predecessor coefficients 和 every correlated carry.
