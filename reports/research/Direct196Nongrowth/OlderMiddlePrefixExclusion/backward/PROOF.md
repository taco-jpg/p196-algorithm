# Older branch: the sixth output is eighteen

Status: analytic proof with complete Lean source and imported full-type audit; Lean execution has not occurred.

Let M have width N and K,J have width L=N+1. The same rows satisfy a growing M→K edge and a nongrowing K→J edge. J also has a nongrowing next step H. Assume N≥6, M4∈{6,15}, K4=11, J4=3, carry(K,4)=1, carry(J,4)=0 and H4=6. The theorem concludes H5=18.

Use b_Q(i)=carry(Q,L_Q−i) and barred output at the reflected coefficient. Foundation gives
output(Q,i)+10 carry(Q,i+1)=Q_i+carry(Q,i)
and
barOutput(Q,i)+10 b_Q(i)=Q_i+b_Q(i+1).
All carries are bits and all outputs lie between0 and9.

At J4, the low output is3 and the next low carry is0. Because H4=6, the reflected output is3. Its reflected equation forces b_J(5)=0. At K4, the low output is2 and the next low carry is1. Since J4=3, the reflected output is1, forcing b_K(5)=0.

The reflected equations at position5 now give J5≤9 and K5≤9. The growing M→K edge gives K5=output(M,5)+barOutput(M,4). For M4=6 or15, the reflected output at4 is at least5. Hence K5≥5.

If K5≤8, its low output is K5+1, and its reflected output is at least K5. Then J5≥2 K5+1≥11, contradicting J5≤9. Thus K5=9. Its low output is0, its reflected output is9, and J5=9. The J reflected equation gives its reflected output9; its low output is also9. Therefore H5=18.

This argument uses no chosen center, finite width census, marked spatial index, or local selected certificate. The complete generic Lean endpoint keeps nineteen explicit arguments. Its two private helpers unfold the exact nongrowing and growing output formulas; the arithmetic steps use omega.

For actual196 integration, the established OlderIncomingForks source supplies the older canonical rows. The caller must derive the two low carries and the joins from those rows. The independent forward theorem with H3=16,H4=6 and next(H)4=13 gives H5≤9. The contradiction therefore excludes the exact G4=13 retained case. The G4=14 alternatives in the broader r∈[5,8] parent are preserved; there is no bare H-prefix exclusion for all r.

The exploratory six-column inverse calculation is preserved separately. Its surviving prefix paths are only necessary overapproximations, not complete words. The local scalar checker tested160 combinations and found four surviving necessary states, all with K5=J5=9,H5=18. Neither calculation is used as an unproved premise by the Lean source.

No compile, imported-object replay, or full audit has yet been run for this source. No actual196 occurrence, universal invariant, or resolution of P196 is claimed.
