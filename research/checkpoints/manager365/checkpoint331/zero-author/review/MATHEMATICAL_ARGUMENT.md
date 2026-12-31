# Q9 SAME-exit zero-carry gate

Status: SOURCE_ONLY_UNCOMPILED. This is a necessary physical restriction, not a Q9 exclusion.

## Exact retained input

The sole new module imports the frozen TwoEntryTenNineDepartureExit source a21b445d2f477c6c1cb1427104c43940441ccd92. Both public theorem applications retain its complete result first. The generic24 和 supplied-history17 input headers are literal copies of their parent headers. No Actual wrapper, new ancestor, new exit, extra width or age premise is introduced.

For a supplied positive walk count, let s=i+2*count. The existing NineDepartureRestriction supplies the SAME j=s+1 and full NineDepartureExitData, including Q_s=9, previousQ8, Q_(s+1)=0 and all retained H/P/G/Q ports. Together with the existing j<W, this gives s+1<W before either following U/V map.

## One zero-output lemma

For a true nongrowing cell with output0 and reflected incoming carry0,
  Cell x 0 l 0 lo bi,
the reflected quotient gives x+bi<=9. If x+l<10, the ordinary outlet is0 and the emitted equation forces x=l=bi=0. Otherwise binary l and x+bi<=9 force x=9,l=1,bi=0,lo=1, contradicting the emitted equation10=19. Therefore x=l=lo=bi=0.

This single lemma is applied to the actual next V cell and then the actual next U cell. No scalar case table or complete-word search is used.

## V gate

The current V cell has outputQ_s=9 and ordinary inlet1:
  9+10*(alphaV_next+N)=2*V_s+1+betaV_next.
Binary betaV_next is0 by parity. The next V cell therefore has outputQ_(s+1)=0 and reflected incoming0. The zero-output lemma forces V_(s+1)=0, alphaV_next=0, and both next outgoing cuts0.

The current ordinary quotient now gives V_s<=8; its reflected quotient gives N=0. The emitted equation gives V_s=4.

## U gate

The current U cell has outputV_s=4 and ordinary inlet0. Binary betaU_next is0 by parity. Its next cell has outputV_(s+1)=0 and reflected incoming0. The same zero-output lemma forces U_(s+1)=0, alphaU_next=0, and both next outgoing cuts0.

The current quotient equations give M=0, and its emitted equation gives U_s=2.

## SAME last phase

The existing walk(count-1) supplies actual m,n,start,middle on the SAME U/V/Q rows. Its current ordinary inlets are U0,V1. The Q9 parent has already excluded previousQ17, so the retained previousQ8 middle gives N=n and M=(m+n)%2. With M=N=0 and the existing m<=1, both m=n=0.

The proof rewrites only these original witnesses. The public result retains complete TenCarryPhaseAt at s-2 with0/0, complete TenPhaseMiddleAt at s-1 with0/0, and full NineDepartureExitData first. It also retains U_s=2,V_s=4, U_(s+1)=V_(s+1)=0, ordinary U/V inlets0/1 at s, and the exact zero ordinary/reflected carry cuts at s+1 and s+2. No new Q inner-reflected equation at W-(s+2) is asserted.

## Remaining obligation

The original uniform result permits four phase labels. This new necessary condition restricts a Q9 departure to the SAME last label(0,0); it does not prove that label or its full zero gate unreachable on the actual196 history. The missing seed-specific statement is incompatibility of that complete supplied gate with the retained earlier chronology/center/guard. No independent inlet, arbitrary replacement word, finite-k lower bound, whole-branch closure or realization claim is supplied.

The raw17 endpoint itself has no FirstGReturn/PostReturn argument. All earlier raw parent conclusions remain first. The new source and every full type/body/axiom audit await actual Lean gates; executed checks are source/DATA only.
