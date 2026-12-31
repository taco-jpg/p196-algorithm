# Direct-flat Q8/17 U/V inverse

Status: SOURCE_ONLY_UNCOMPILED.

## Exact supplied records

The new module imports only P196.Direct196Nongrowth.TwoEntryReversedHFourTransport, source25df7df2652131d6b4f979d4968b2e728a221375. Its exact c3ed owner supplies TrueUVAt. The public direct_flat_uv_inverse consumes the already-retained H4NineAt W P q h p g u v i 8 9 9 0 1 0 1. Its conclusion retains that entire record first.

The generic public theorem consumes TrueUVAt at the same coordinate and Q=8 or17. The direct-flat application derives those conditions from the supplied record; it adds no canonical/age/width/guard/occurrence premise.

Set U=u(i), V=v(i), Q=q(i), a=carry_u(i), b=carry_v(i), m=carry_u(W-i), n=carry_v(W-i). These are actual supplied functions and cuts, not existentially allocated labels. Uout,Vout denote ordinary cuts i+1; Uinner,Vinner denote reflected cuts W-(i+1).

## Why outgoing cuts agree

A complete nongrowing cell states:
lo=(x+l)/10, back=(x+inner)/10,
y+10(lo+back)=2x+l+inner,
with x<=18 and all four bits bounded by1.

For x<=8 both quotients are0. For x>=10 both are1. At x=9 the quotients are lo=l and back=inner. If they differ, l+inner=1, so y+10=19 and y=9. Thus y!=9 forces lo=back. This is an analytic quotient argument, not a finite tuple enumeration.

Apply it first to the true V->Q cell, because Q8/17 is not9. This yields Vout=n.

Before applying it to U->V, exclude V=9 using the original V cell itself: then Vout=b and n=Vinner, while Q+10(b+Vinner)=18+b+Vinner. Neither Q8 nor Q17 satisfies that integer equation. Therefore V!=9, and the U cell yields Uout=m.

The existing9ac9 zero_ordinary_cell was inspected as a donor argument. Its zero-inlet assumption is not transferred: the new helper proves the result for arbitrary genuine a,b<=1. Only the complete Cell definition is copied literally.

## Complete correlated alternatives

After substituting the two outgoing equalities, the balances are:
Q+20n=2V+b+Vinner,
V+20m=2U+a+Uinner.

Every inlet and reflected bit remains bounded by1.

* Q8,b0: parity forces Vinner=0, hence V=4+10n. The U balance is even, so Uinner=a and U+a=2+5n+10m.
* Q8,b1: parity forces Vinner=1, hence V=3+10n. The U balance is odd, so Uinner+a=1 and U=1+5n+10m.
* Q17: parity forces Vinner+b=1, hence V=8+10n. The U balance is even, so Uinner=a and U+a=4+5n+10m.

The public EightSeventeenUVAt retains the complete original TrueUVAt first, including both quotient equations, both coefficient bounds and the combined balance. It also exposes all eight actual bit bounds and Uout=m,Vout=n. The three alternatives are exhaustive for the supplied physical cells. They are not a construction asserting independent realizability of each bit assignment.

## Direct-flat owner connection

H4NineAt's TrueUVAt projection is supplied.2.1.2.2.1. Its Q8/17 alternatives are supplied.2.2.2.2.1. Both projections are checked against the literal25df definition.

H4TransportData already retains the direct-flat H4NineAt at s+2, the full FlatNineAt, and its same supplied j. Applying the new pointwise theorem to that existing record does not choose a new j or modify any H/P transport. No raw17/Original9 wrapper is added.

## Remaining compatibility edge

FlatNineAt fixes H/P/G and their ports; it does not identify the actual U/V reflected pair(m,n) with(0,1). The existing TenPhaseMiddleAt requires ordinary Uout=0 and Vout=1 plus its full correlated parameter fields. The old TenCarryPhaseAt additionally has Q10 and a different complete starting contract.

The present result therefore exposes the precise actual cuts available for a later compatibility proof. It does not assert old-phase reentry, a selected return, occurrence of any complete word, actual196 membership, or branch impossibility. The old full H4TransportData and its exit alternatives remain unchanged.

## Evidence scope

Public audit3/22/1; inherited full audit335/2919/187. The332/2897/186 parent assertions remain literal. Each public theorem has its complete ordered input/type application; the new predicate has a full Iff.rfl body assertion. Source/audit/hash checks execute only in cloud JavaScript. Lean elaboration, axiom-query execution, native/provider/host/ref activity and enumeration remain0.
