# SAME index4 join 和 conditional Original13 elimination

Status: SOURCE_ONLY_UNCOMPILED. The selected source has not entered Lean, replay, or imported-audit execution. All claims below describe the authored source consequence; native acceptance remains pending.

## Result

Under the existing SAME W3=11/P2=11 guard, the actual index4 maps force
  S4=R4=W4=9, P4=0,
  cS5=0,cR5=1,cP5=0,cW5=1,
  betaS5=betaR5=1,betaP4=0,betaW4=betaW5.
The three older T alternatives remain, with the smaller fifth-coordinate set:
  T4=9 -> cT4=0,cT5=0,betaT4=betaT5=0;
  T4=18 -> cT5=1,betaT4=1.
The old T3=9 branch has cT4=1, so only T4=18 survives there.

The retained W->v->c maps now exclude the conditional a3=4/P2=11 arm. The SAME a3=4/P2=2 alternative remains. No initial a3 row is removed.

## Exact reduced system sent before computation

The reduced equations were delivered to Root before source construction. No bounded arithmetic enumeration, closure run, seed generation, or prefix lookup was performed.

Let t,s,r,p,w be T4,S4,R4,P4,W4. Let sigma=cT4; cT,cS,cR,cP,cW denote the respective forward cuts5. Let bT,bP,bW be reflected cuts4, 和 dT,dS,dR,dP,dW the respective reflected cuts5. S 和 R already have reflected cut4=1.

All five coefficients are at most18. Every carry variable is at most1. IndexFourSystem additionally retains T2,T3,cT3,betaT2,betaT3, the full three-fork disjunction, the actual index3 carry recurrences, 和 the original growing fourth-output8 equation.

The exact next forward/reflected equations are:
  cT=(t+sigma)/10, cS=s/10, cR=(r+1)/10,
  cP=(p+1)/10, cW=(w+1)/10;
  bT=(t+dT)/10, 1=(s+dS)/10, 1=(r+dR)/10,
  bP=(p+dP)/10, bW=(w+dW)/10.

The actual maps are:
  s+10(cT+betaT3)=t+T3+sigma+bT;
  r+10(cS+1)=2s+dS;
  p+10(cR+1)=2r+1+dR;
  w+10(cP+1)=p+19+bP.

Every T fork gives T3+sigma=10*betaT3, so the first map reduces to
  s+10cT=t+bT.
The quotient equation implies s<=10. The two reflected equations 和 the S->R map then force s=r=9,dS=dR=1,cS=0,cR=1: s=10 would instead give r<=1, incompatible with betaR4=1.

The R->P map gives p=0. Its reflected recurrence gives bP=0, 和 its next forward carry is0. The P->W map gives w=9. The W recurrence then gives cW=1 和 bW=dW.

This is one symbolic reduction, not eight or more separate scalar searches.

## All T alternatives retained

| Prior T prefix | New T4 alternatives | Required new ports |
|---|---|---|
| [12,18,8,0] | 9 or18 | 9: cT5=0,betaT4=betaT5=0; 18: cT5=1,betaT4=1 |
| [12,18,17,0] | 9 or18 | Same new-port correlation |
| [12,18,17,9] | 18 | cT5=1,betaT4=1; betaT5 remains a bit |

The raw core includes three closed Lean feasibility proof bodies, one for each old fork. Their exact scope is IndexFourSystem only:
- first fork: T2=8,T3=0,T4=9;
- second fork: T2=17,T3=0,T4=9;
- third fork: T2=17,T3=9,T4=18.
All have S4=R4=W4=9,P4=0, dS=dR=1, bP=0, bW=dW=0. Other displayed free bits are fixed to0 in these witnesses.

These are complete local assignments for the displayed scalar system, with by-decide proof bodies awaiting compilation. They contain no Admissible, Canonical, symmetric-word, orbit-history, or Original13 realization assertion.

## Deriving actual room and every real port

actual_index_four_system takes the five actual coefficient functions with their original widths, Admissible records, full source-to-target maps, mode bits, retained T/S ports, 和 the old guarded R/P/W fields. It applies the exact Foundation forward/reflected equations at4. Concrete indices4+1/4-1 are explicitly normalized.

The bridge derives rather than assumes every required width bound:
- The lower SAME-W bridge takes its explicit generic clock10<=k, SAME Canonical W, 和 actual low carry at3.
- The existing canonical T is at k-4. numeric196_width_bounds plus decimalLength_of_canonical gives5<=width(T).
- Existing width laws give5<=width(S),width(R),width(P),width(W).
- For the higher original record, its retained100<=k-4 supplies the lower clock. SAME W canonicality 和 carryW3=0 come from the old nongrowing record/FiveSevenFourIncomingPorts.
- The later W->v->c maps use room derived from that same W canonical clock 和 unchanged width equalities.

The generic lower bridge has seven explicit inputs. Its extra explicit Canonical W/low-three/clock fields are already present or derived in the higher supplied record. The higher theorem retains exactly four inputs k,H,a,hOld; no new Original13 time, width, carry, band, or history premise is introduced.

## Original a3=4/P2=11 contradiction

The exact retained port clauses give:
  a3=4 -> c3=12,beta_c4=0,v3=2,W3=11,betaW4=0.
Under P2=11 the new result gives W4=9,cW5=1,betaW5=betaW4=0. The true nongrowing W->v equation yields v4=9.

The v3=2/cV3=1 recurrence gives cV4=0; v4=9 then gives cV5=0. The genuine growing v->c equation at4 is therefore
  c4=11+betaV4,
so c4>=11. The retained beta_c4=0 and the actual reflected recurrence require
  0=(c4+beta_c5)/10,
a contradiction.

The whole parent already says P2=2 or11. Therefore the new SAME-parent conclusion is a3=4 -> P2=2. It is not a3!=4 和 does not exclude the entire original B/G/E row.

## Exact residuals for a3=5 and6

For a3=5, still guarded by SAME P2=11:
  v4=9;
  c4=11+betaV4;
  betaV4=betaV5;
  a4=3+2*betaV4+beta_c5;
  3<=a4<=6.

For a3=6, still guarded by SAME P2=11:
  v4=0;
  betaV4=0;
  c4=3;
  a4=7+beta_c5, hence a4=7 or8.
The exact reflected V equation sharpens the suggested c4=3-or4 to c4=3: v4=0 and betaV5<=1 force betaV4=0.

Both P2=2 alternatives remain open. No post-departure or following-row band is assumed.

## Survivor map

| Initial a3 | Retained W3 | New consequence |
|---|---|---|
| 4 | 11 | SAME P2=2; the P2=11 conditional arm is excluded |
| 5 | 11 | P2=2 open; ifP2=11, the exact v4/c4/a4 correlation above |
| 6 | 11 | P2=2 open; ifP2=11, v4=0,c4=3,a4=7 or8 |
| 9 via c3=9,v3=9 | 9 | Unchanged |
| 9 via c3=14,v3=4 | 12 | Existing P2=2 consequence unchanged |

E1=1 remains outside the E1=0 ancestry composition. All original thirteen inputs, selectors, first-hit data 和 actual witness records remain in their immutable supplier; no new full13 wrapper is created.

## Source custody 和 remaining task

The new predicate preserves the complete261654 SAME record before appending the new guard. The higher predicate preserves the complete old higher result before appending the SAME P/R refinement 和 original-coordinate clauses. Both public supplied theorems also return their whole old input predicate.

Raw audit5/49; SAME attachment audit6/34; combined11/83. All five definitions have complete Iff.rfl body audits. All six public theorem types, ordered inputs 和 fully qualified applications are explicit. Axiom queries are present without invented outputs.

The remaining mathematical cases are the a3=4/P2=2 alternative, both a3=5/6/P2=2 alternatives, the new guarded fifth-coordinate families for a3=5/6, both a3=9 subarms, 和 E1=1. No extra earlier-prefix step is selected. A useful continuation must test these exact fifth-coordinate/carry restrictions against the retained actual downstream or reflected conditions.
