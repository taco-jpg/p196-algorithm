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


## Further paper consequences, not yet new Lean acceptances

The same equations give a precise future depth2 port, rather than a globally fixed phase56 inlet. The third56 coefficient C is respectively
\[
4+2u,\ 9,\ 13+2u,\ 4,\ 6+3u,\ 13,\ 15
\]
for r=0,1,2,4,5,6,7. The C9 cases retain w0. Hence
\[
H_{56+80k}(2)=\left(\left\lfloor (Q_{53+80k}[2]\bmod10)/2\right\rfloor\bmod2\right).
\]
Under the same JointPair, this is equivalently \((\lfloor z/2\rfloor+\lfloor y/4\rfloor)\bmod2\), or z.bit1 XOR y.bit2. A Lean proof must retain the actual third56 coordinate; CarryHistory alone does not state that coordinate. The actual-row extension remains with the existing proof owner.

For the coherent fourth-column extension when z53=6 or16, let β=0 or1 respectively, x=Q53[3], a=H53(4), b=H54(4), c=H55(4). The proposed shared-column equations are
\[
x54=((x+\beta)\bmod10)+((x+a)\bmod10),\qquad
x55=((x54+1)\bmod10)+4+\lfloor(x54+b)/10\rfloor.
\]
The just-reviewed history requires \(\lfloor(x+a)/10\rfloor=\lfloor(x55+c)/10\rfloor=1\).
All coefficients are at most18 and a,b,c are binary.

The source carry forces x≥9. If x9, then a1 and x54 is9 (β0) or0 (β1); both force x55≤5, impossible for the required next carry. For x≥10 put n=x−10 and S=2n+β+a=x54. The next carry requires x55≥9. The displayed formula for x55 gives exactly the necessary alternatives4≤S≤8 or13≤S≤18. Therefore:
- z53=6 implies x53∈{12,13,14,16,17,18}.
- z53=16 implies x53∈{11,12,13,16,17,18}.

Boundary data is retained: β0/x14 forces a0; β0/x16 forces a1 and c1; β1/x11 forces a1 and c1. In either branch S4 or S13 requires c1. These are necessities of the same actual equations, not realizability claims. This symbolic arithmetic check ran no enumeration and introduced no constructor cut. Corresponding actual Lean adapters and their gate remain pending with the original depth3 proof owner.
