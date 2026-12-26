# Conditional return from a modified-R five exit

Status: symbolic derivation only. No new native process, new assignment search, or new orbit/inverse query. This does not remove the other exit arms or assert a global recurrence.

## Exact retained input

Use the SAME admissible rows f,a,e,u with A=F+1, E=A+1, L=E+1 and the three recorded growth transitions F→A→E→U. Put T=nextColumns u L, R=nextColumns T L, Q=nextColumns R L. The actual U,T,R clocks are nongrowth. Q grows, its next two rows do not grow, and the same final row W is at most9 at every actual column.

Let v be the first U=5 exit provided by same_rows_swapped_r_first_exit. Its existing FiveFollowingProfile is at j=v+1. This exact profile retains:

- a_j=14, e_j=4, u_j=10;
- a.low(j)=0, a.back(j)=1, a.low(j+1)=1;
- e.low(j+1)=0, e.back(j)=0;
- ordinary Q ports and complete point profile at j;
- Q_j in {2,4,9}, with all three outgoing arms.

The new conclusion is conditional only on Q_j=9. This condition selects the existing second outgoing arm:
u.back(j+1)=T.back(j+1)=R.back(j+1)=1,
T_j=1, R_j=4,
and low cuts at j+1 are (u,T,R)=(1,0,0).
The first outgoing arm gives Q_j=2 or4 and is retained separately.

Set m=j+1. All back indices refer to each row's SAME physical width: A for a, E for e, L for u,T,R.

## Upper bound from the SAME incoming E row

The already established growth identity at m is
u_m = output(e,m) + e_j + e.back(m) - 10*e.back(j).

Since e_j=4 and e.back(j)=0, this becomes the nontruncating equality
u_m = output(e,m) + 4 + e.back(m).
The decimal output is at most9 and the actual carry at most1, so u_m≤14.
This is derived, not added as an incoming range premise.

## Exact U/T/R return from actual cuts

Write x=u_m, eta=u.back(m+1), theta=T.back(m+1), phi=R.back(m+1).
All three are actual binary carries.

The retained reflected cuts give
1=(x+eta)/10,
1=(T_m+theta)/10,
1=(R_m+phi)/10.

The three actual nongrowth emissions are
T_m=(x+1)%10+(x+eta)%10,
R_m=T_m%10+(T_m+theta)%10,
Q_m=R_m%10+(R_m+phi)%10.

These equations force x=14 without assigning free bits:
1. The first reflected equation gives x≥9.
2. If x=9, eta=1 and T_m=0, contradicting the second reflected equation.
3. For10≤x≤14, the first emission is T_m=2*x+1+eta-20. If x≤13 then T_m≤8, again impossible.
4. Thus x=14 and T_m=9+eta. If eta=1, then T_m=10 and R_m=theta≤1, contradicting the third reflected equation.
5. Therefore eta=0, T_m=9. Its reflected equation forces theta=1, so R_m=9. The R reflected equation forces phi=1, and Q_m=9.

The next low cuts are therefore
u.low(m+1)=1, T.low(m+1)=0, R.low(m+1)=0.
The next reflected cuts are (0,1,1). This is the ORIGINAL R-cut convention, not the modified one.

## Exact incoming E and A state

Because e.low(m)=0, the incoming equality is
14 = e_m%10 + 4 + e.back(m).
The actual E coefficient is between0 and18 and its carry is binary. Hence
e_m=9 and e.back(m)=1.
The reflected E recurrence then gives e.back(m+1)=1. The low recurrence gives e.low(m+1)=0.

For the preceding growth a→e, use a_j=14, a.back(j)=1 and a.low(m)=1:
9 = (a_m+1)%10 + 4 + a.back(m).

The actual A reflected recurrence and binary bound give exactly:
- a.back(m)=0 implies a_m=4 and a.low(m+1)=0;
- a.back(m)=1 implies a_m=13 and a.low(m+1)=1.

Equivalently,
a_m=4+9*a.back(m), a.low(m+1)=a.back(m).

Together these are every field of the original NineRunState a e u A E L m 4, with no changed A/E/U row and no phase assumption.

## Ordinary Q ports

FiveFollowingProfile already carries OrdinaryNinePorts Q L j and its complete point profile. Under the retained Q_j=9, the accepted ordinary_nine_prefix_boundary at start j and n=1 supplies OrdinaryNinePorts and complete OrdinaryNineStepProfile at m. This uses the same global W-small statement and clocks. It does not add an actual-orbit premise.

## Room before the SAME center

The generic finite endpoint has v<A/2 or its exact odd-center alternative. The latter explicitly has U_v=4, so the current U_v=5 branch yields v<A/2. Hence j=v+1≤A/2.

Room m<A follows from j≤A/2 and A≥4. The actual initial x+2<A/2 already yields a much stronger lower width.

If j=A/2:
- Even A=2j identifies a.back(j) with a.low(j), contradicting the retained1 and0.
- Odd A=2j+1 gives E=2j+2, so E-reflection identifies e_j with e_(j+1)=e_m. The retained e_j=4 contradicts the derived e_m=9.

Consequently j<A/2, so m≤A/2.
The original NineRunState at m cannot occur at equality:
- Even A=2m gives L=2m+2, identifying R.low(m+1)=0 with R.back(m+1)=1.
- Odd A=2m+1 gives E=2m+2, identifying E.low(m+1)=0 with E.back(m+1)=1.

Therefore m<A/2. The original finite NineRunState theorem can now be applied to this same returned state if a later consumer needs a further first-four witness. This note does not assert an iteration theorem or eliminate the remaining Q2/Q4 and odd-Q1 alternatives.

## Independence boundary

The odd-center U4/Q1 family retains all three SAME F profiles. Its predecessor-to-F question belongs to Root/R95 and is not used here. No GrowingBoundary theorem or unrecorded producer of F is assumed.
