# Same-row arithmetic for the C sixth refinement

Let s=Q43[5], q=H43(6), u=Q44[5], d=H44(6), k=H44(5), v=Q45[4], r=H45(5). Original43.take5=[11,12,14,15,9] and H43(5)=0 give:
(s+q)/10=0,
u=(s+1)%10+(s+q)%10,
Q44.take5=[3,6,10,11,9].

The SAME44 row supplies k=(u+d)/10. Its original moving edge gives:
Q45.take4=[9,7,3,1+k],
v=(u+1)%10+(9+k)%10.

The actual45 stationary edge gives Q46[3]=(1+k)+(1+k+(v+r)/10)%10 and Q46[4]=v%10+(v+r)%10. Coefficients are at most18; all actual omitted-suffix carries are at most1. Actual46[3] in{4,13} therefore forces k=1 and(v+r)/10=0. Actual46[4] in{2,11} leaves(v,r)=(1,0)or(5,1).

Consequently v=(u+1)%10 and u>=9, so u=10or14 respectively. The original43 inlet equation gives s<=9. The boundary s=9 would give q=0,u=9,v=0, contradicting both surviving v values. Thus s<=8 and u=2s+1+q; this forces(s,q)=(4,1)or(6,1). Substitution in the actual row identities yields every prefix in the report.

The proof derives the phase45 fourth choice from actual46; it does not assume another profile theorem or substitute a new carry. Width6 is included. Existing structural/list/high-carry helpers are credited copies; no new tail induction, finite census, solver invocation, free suffix realization or P196 verdict occurs.

Pending work: strict Lean4.19 compilation; official replay of the exact object; imported axiom audits of both endpoints after fixed31/current23 prerequisites receive genuine acceptance. These sources remain outside those fixed scopes.
