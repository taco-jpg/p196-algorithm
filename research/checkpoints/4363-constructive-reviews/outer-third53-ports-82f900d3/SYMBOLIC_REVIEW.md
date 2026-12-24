# Independent symbolic review of the phase53 depth3 history

Status: PAPER DERIVATION / SOURCE SEMANTICS ONLY. The corresponding Lean versions are the complete, still-uncompiled OuterThird53PortsFinite.lean.txt and OuterThird53Ports.lean.txt at commit82f900d3540245a667037f3500efac76e0f4e661. No finite census, compiler, checker or solver was run for this review. The existing canonical imports were read at94b921834d08a668fdba67f352c8781d37457b70.

## Shared variables and actual ports

At any one of the three independent starts t=53+80k, let the accepted joint source prefix be [12,y,z]. Put r=z mod10 and let β=0 when y=10, β=1 when y=14. The accepted JointPair gives z=10β+r with r in{0,1,2,4,5,6,7}. Define u=H_t(3), c1=H_(t+1)(3), v=H_(t+2)(3), w=H_(t+3)(3), where H_s(j) is the reverse-normalization exit of the SAME actual row after dropping j coefficients. All four ports are binary. No two rows are identified.

The first odd update, whose head12 resets the low carry to1, yields the phase54 prefix [5,1+9β,Z], where
\[
Z=2r+1+u.
\]
The next even stationary update has low carry0 after its head5. Its third coefficient B at55 is
\[
B=((Z+\beta)\bmod10)+(1-\beta)+\left\lfloor\frac{Z+c1}{10}\right\rfloor.
\]
These are the unchanged original normalization/window equations. They keep c1 free.

The accepted middle prefixes are row55.take2=[7,6] and row56.take2=[14,12]. Head7 resets the low carry to0. The second output12 forces B+v<10. Consequently the third output at56 is
\[
C=2B+v.
\]
At the moving phase56, head14 and second12 give low carry1 into C. Cropping the actual first raw coefficient gives the actual second at57:
\[
D=((C+1)\bmod10)+2+\left\lfloor\frac{C+w}{10}\right\rfloor.
\]
The already accepted second57 theorem supplies D in{2,7,9}. With0≤C≤18 and0≤w≤1 this forces
\[
C\in\{4,6,9,13,15\},\qquad C=9\Longrightarrow w=0.
\]

## Substitution into the same four-edge equations

| r | B for u=0 | B for u=1 | Necessary history |
|---|---:|---:|---|
|0|2|3|v=0|
|1|4|5|u=0,v=1,w=0|
|2|6|7|v=1|
|4|10+c1 if β=0; c1 if β=1|2|u=1,v=0|
|5|3|4|v=u; u=1 implies w=0|
|6|5|6|u=1,v=1|
|7|7|8|u=0,v=1|

For r4/u0, β0 contradicts B+v<10, while β1 yields C≤3, outside the allowed set. Every other row follows directly from C=2B+v. These are exactly the seven branches of CarryHistory. A port absent from the conclusion is unconstrained by this necessary argument; no physical realization or converse is asserted.

## The fourth coefficient and the exceptional value9

At width≥4 let x=Q_t[3], inward=H_t(4). The EXISTING private JointPhysical.high_carry_step is
\[
H_t(3)=\left\lfloor\frac{x+\mathrm{inward}}{10}\right\rfloor,
\qquad0\le\mathrm{inward}\le1.
\]
Thus r4/6 forces x≥9, with x9 requiring inward1. Residues r1/7 force x≤9, with x9 requiring inward0. The coefficient9 is retained with its actual inward carry; it is not removed by either reset argument.

This reviews caps_high_port_history and caps_fourth_obstructions. Their actual source correctly retains width bounds, original complete capsB, each independent lap, the same-row dropped suffixes, and the moving56 crop. It does not substitute the separately discussed depth2 inlets at54/56. The owner's strict compilation, official replay and axiom audit remain required before any theorem or constructor-cut acceptance.
