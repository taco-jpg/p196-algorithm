# Conditional continuation from the Eight6 row

## Status and exact scope

This is a symbolic follow-up to the bounded no-second-return companion. It preserves every other retained branch. It does not assert global realization, a new actual-orbit premise, a uniform return to NineRunState, or a completed induction. The ReflectedExitTransport endpoint is source-reviewed and canonically pending.

Write qlow(j)=carry q j and qback(j)=carry q (width(q)-j). All letters below name the SAME supplied admissible row functions. A and E are the incoming widths; L=E+1=A+2. The incoming transitions A→E→U grow; U→T→R→Q do not grow.

## Exact Eight6 entry

Let z=x+1 and w=x+2. Under the existing condition Q(z)=9, the retained continuation tables imply that U(w)=13 selects the sixth Eight row. Its original phase is 4, because the phase5 Eight profile forces U(w)=9.

The exact entry profile is:

- A(w)=5+9*Aback(w), Alow(w+1)=Aback(w).
- E(w)=9, Elow(w+1)=0, Eback(w)=Eback(w+1)=1.
- Ulow(w+1)=1, Uback(w+1)=0.
- Tlow(w+1)=0, Tback(w+1)=1.
- Rlow(w+1)=1, Rback(w+1)=0.
- Q(w)=9.

This differs from the original NineRunState precisely in the two displayed R cuts. The original no-second-return statement therefore remains intact.

## Parameterized state and room

At an index i, retain phase k∈{4,5}, A(i)=k+9*Aback(i), Alow(i+1)=Aback(i), E(i)=9, Elow(i+1)=0, Eback(i)=Eback(i+1)=1, and the six next U/T/R cuts (low 1,0,1; reflected 0,1,0).

For the next-column theorem require i+1<A, the existing two growth agreements and three nongrowth transitions, and the ordinary Q ports at i with global W-small. If Q(i)=9, the accepted ordinary-prefix endpoint derives the cover Q(i+1)∈{0,1,2,4,9}; that cover is not an extra actual-orbit assumption.

The incoming growth identity gives 9≤E(i+1)≤k+10≤15. The E→U identity gives U(i+1)=E(i+1)%10. Hence U(i+1)≤5 or U(i+1)=9; if k=4, the upper alternative sharpens to ≤4.

## Six exact next-column rows

Let v=i+1, eta=Uback(v+1), theta=Tback(v+1), phi=Rback(v+1). The tuple order is
(U_v,T_v,R_v,Q_v,eta,theta,phi,Ulow(v+1),Tlow(v+1),Rlow(v+1)).

| Case | Exact tuple |
|---|---|
| Four A | (4,9,9,9,0,1,0,0,0,1) |
| Four B1 | (4,10,0,1,1,0,0,0,1,0) |
| Four B2 | (4,10,0,2,1,0,1,0,1,0) |
| Four B4 | (4,10,1,4,1,1,1,0,1,0) |
| Five | (5,12,4,9,1,0,0,0,1,0) |
| Nine | (9,9,9,9,0,1,0,1,0,1) |

These rows follow from the public physical_reflected_five_nine_transport endpoint plus the actual R emission, actual R reflected recurrence, and the derived Q cover:

1. U=9 forces eta=0,T=9,theta=1,R=9. Current Rback=0 forces phi=0; Rlow=1 then gives Q=9 and next Rlow=1.
2. U=4,eta=0 gives the same T/R/Q values and reflected bits, with next Ulow=0.
3. U=4,eta=1 gives T=10,R=theta and Q=2*theta+1+phi. The ordinary cover leaves (theta,phi)=(0,0),(0,1),(1,1), yielding Q=1,2,4.
4. U=5 gives T=11+eta,R=2+2*eta+theta and Q=5+4*eta+2*theta+phi. If eta=0, Q lies in 5..8 and violates the cover. Thus eta=1,theta=phi=0,Q=9.

The 81 numeric substitutions recorded in SUPPLIED_ROW_CHECKS.json verify only the nine displayed rows. Completeness is the preceding symbolic split, not a search claim.

## Conditional nine continuation

In the Nine row, E(v)=9, Elow(v+1)=0 and Eback(v+1)=1. The same incoming phase balance used by UniformNineRun is

A(v)+Aback(v)=(9-k)+10*Alow(v+1).

The actual A reflected recurrence and binary carry bound imply
Alow(v+1)=Aback(v) and A(v)=(9-k)+9*Aback(v).

Therefore the displayed modified-R-cut state persists at v with phase 9-k. The six outgoing next cuts remain low (1,0,1), reflected (0,1,0). This is a conditional one-column statement only.

## Center boundary for this state

The state itself cannot hold at i=A/2.

- If A=2i, then L=2i+2. Rlow(i+1) and Rback(i+1) refer to the same carry index but are 1 and 0.
- If A=2i+1, then E=2i+2. Elow(i+1) and Eback(i+1) refer to the same carry index but are 0 and 1.

A finite first-4-or-5 exit theorem is a prospective consequence once the exact state, inherited ordinary Q ports and room invariant are formalized. No induction theorem is asserted here.

## The five exit and its next column

The Five row is possible only for phase k=5, since phase4 gives E(v)≤14. At the Five row:

- E(v)=15.
- The A→E growth equation and output≤9 force Aback(i)=0, A(i)=5, Alow(v)=0 and Aback(v)=1.
- The actual column and reflected equations then force A(v)=9, Alow(v+1)=0 and Aback(v+1)=1.

The proposed public GrowingBoundary application uses exactly this SAME A row, growth, coefficient9, low-next0 and reflected-next1, to obtain Eback(v+1)=0. Its precise immutable API binding must be checked before source use; no reproof or old native execution is proposed.

Let n=v+1 and assume n<A. With E(v)=15, Elow(n)=1 and Eback(n)=0, E→U gives

U(n)=(E(n)+1)%10+5, with E(n)≤9.

Actual Uback(n)=1 then supplies the lower bound. The three nongrowth emissions with entry lows (0,1,0), reflected cuts (1,0,0), and the ordinary Q cover derived from Q(v)=9 force exactly:

| Case | Tuple (U,T,R,Q,eta,theta,phi,Ulow-next,Tlow-next,Rlow-next) |
|---|---|
| Next two | (10,0,1,2,0,0,0,1,0,0) |
| Next four | (10,0,2,4,0,1,0,1,0,0) |
| Next nine | (10,1,4,9,1,1,1,1,0,0) |

For completeness, U=9 would force T=R=9 and Q=18, which violates the cover. For 10≤U≤14, T=2*(U-10)+eta. The T=9 endpoint again gives Q=18. For T≤8, R=2*T+1+theta, and actual Rback=0 gives Q=2*R+phi. The cover yields R=1,2,4, respectively, and therefore the three rows above.

Thus U(n)=10. Its E equation gives E(n)=4. The SAME A→E growth equation gives E(n)=A(n)%10, while Aback(n)=1 and A(n)≤18 force A(n)=14.

The exact resulting incoming triple is (A(n),E(n),U(n))=(14,4,10). This resembles the earlier fixed-index FiveContinuation result; no fixed actual theorem is shifted by assumption. An existing arbitrary-index physical endpoint should be reused if its full hypotheses match.

## Provenance and exclusions

- R1 continuation owner279499d252be589d369cdd237fb1d049610a5b26, source77422/832b949237b03bbb5b42434d24efbcfd279bb3915f982f534588dc19da9af81f.
- UniformNineRun source19288/b7061b76884f419d0beb6193a55475b2ebc5e37d596f033ceb4a78586c15f921 supplies the existing incoming phase-balance pattern.
- ReflectedExitTransport source6251/550e532c608a97090444f0daf74e333a5f0d03680ebf220103a386f8a2251637, exact blob34a56356daab7c35884b238ee6d7ca06a3af98a4 was directly read. Canonical acceptance is pending.
- Bounded no-second-return packet69df1ad532bf1ac95f2b1c358ce0c9f0d245380e is unchanged.
- The issue505 bounded overlap read is preserved separately with exact URLs, timestamps and body hashes.
- No inverse query, trajectory evaluation, assignment enumeration, Lean execution, old proof replay, controller mutation or ref action occurred in this assessment.
