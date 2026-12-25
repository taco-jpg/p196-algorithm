# Eighth-column SAME-history continuation — argument draft

Status: mathematical derivation / Lean source under construction; no native acceptance.

Dependency: source-only ForwardSeventh pair14963f9d079cdf942729aa293b18b0fcc286cec4. The new public theorem retains its exact eleven callers. Conclusion guards are initial s5=1, row6 fourth-index4=18, initial s6=9, initial s7=9. There is no premise concerning s8.

Use Rk=(iterPairs s L k).2, Wk=(iterPairs s L k).1, Zk=Rk5, Uk=Rk6, Vk=Rk7, Ek=carry(Rk)(Wk-6), Fk=carry(Rk)(Wk-7), Gk=carry(Rk)(Wk-8).

The prior public profile supplies widthL>=9, E0=1 through its separate pressure endpoint, E2=1, E5=0, Z6=5, F1=1, F2=0, F5=1, U6=18. Actual row laws then give U1=9, U2=13, U3=7, 12<=U4<=13, U5<=8. Their corresponding low carry7 values are 0,1,0,1,0.

From initial V0=9: G0=G1=1, G2=0, V1=V2=V3=9. At the TRUE growing row3, V3=9 和 low carry8=0. The generic growing boundary applied with k=7 yields G3=1 -> G4=0, using the actual W4=W3+1 transport.

The new exact recurrence is:
V4=16+G3,
V5=13+2*G3+G4,
V6=6+4*G3+2*G4+G5.
All G values are actual cuts, not independent witnesses. Thus V6<=11.

For the future tail, U6=18 和 Z6=5 give low carry7(row6)=1. The row6 growing step also gives U7=14, hence low carry7(row7)=1. Therefore
V7=(V6+1)%10+8+(V6+G6)/10,
V8=(V7+1)%10+(V7+G7)%10.
The terminal row9 bound, with both actual low/upper carry bits bounded by1, forces V8<=14.

If V6=8, then V7=17 和 V8=15+G7, contradiction. If V6=9 和 G6=0, then V7=8 和 V8=17+G7, contradiction. Consequently V6 is in {6,7,9,10,11}, V6=9 -> G6=1, 和 G4=1 -> G5=G6=1.

No complete branch exclusion or actual196/global-selection claim follows here. This is a next-column necessary profile. The reduced incoming V/R/Q invariant countercontrol remains intact; its false propagation rule is not used.
