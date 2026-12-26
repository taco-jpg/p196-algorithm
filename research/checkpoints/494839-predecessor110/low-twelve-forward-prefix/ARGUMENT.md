# LOW/N12 actual phase20–22 interface

Status: QUALIFIED_LOCAL_PASS; independent source review pending; official acceptance pending.

## Original scope

`caps_phase20_low_twelve_forward_tenth` retains the original caps, b in {0,80,160}, original phase20 first four cells [12,15,9,3], fifth 3, sixth 5 or14, seventh 2 or11, eighth 7 or16, LOW phase18 first four cells [1,15,12,8], phase20 ninth15, phase21 ninth12. Width at least11 suffices. No phase27, phase31, phase36, chosen carry, independent row, or finite-membership premise occurs.

The compiled existing LowTwelveEleventh theorem supplies E=Q20[9] in {6,15}, with H20(9)=E/10. Its older proof bodies are reused through the imported original object. The existing tail prefix gives Q20.take10=[12,15,9,3,3,14,2,16,15,E].

## Actual forward formulas

Write X=Q20[10], H=H20(11), V=Q21[9], K=H21(10). Actual20 is clock1/moving with inlet1 for each permitted b. The exact partial-window result is

`Q21.take10=[9,5,13,6,8,7,9,13,12,V]`,

`V=(X+E/10)%10+(E+(X+H)/10)%10`.

The actual high-carry recurrence gives H21(9)=(V+K)/10 with K≤1. Actual21 is clock0/nonmoving, so

`Q22.take10=[18,11,6,13,16,15,9,7,5+(V+K)/10,(V+1)%10+(V+K)%10]`.

## Physical boundary restrictions

For E=6, the finite local formula gives 6≤V≤16. Equality16 forces X=9,H=1. The same full actual20 edge has L20(11)=0. The retained moving-nine dual theorem at source depth11 forbids target H21(10)=1; therefore K=0.

For E=15, the finite local formula gives 5≤V≤15. Equality5 forces X=9,H=0. The same full actual20 edge has L20(11)=1. The retained regular moving-nine theorem at depth11 forbids target H21(10)=0; therefore K=1.

Both physical applications retain actual source/target rows, full window, source depth11/target depth10, exact permitted times, both original coefficient9 crossings, 和 the original physical carry endpoints.

## Phase22 projection

The first eight cells are fixed [18,11,6,13,16,15,9,7]. The final two cells satisfy either (5,T) with T=9 or12≤T≤18, or (6,T) with 0≤T≤13. This is a necessary domain of22 distinct prefixes, not a claim that every prefix extends to actual caps. The stronger theorem retains the E,V,K correlations. No later-step enumeration was performed for this module.

## Execution qualification

Attempt01 failed because `by_contra` was unavailable. Its complete source/log/run record is retained. Exactly two exhaustive carry-bit case splits replaced those unavailable tactics; all seven theorem statements, five finite declarations, the original wrapper, imports 和 options are exact.

Attempt02 passed in28.892098812000768 seconds on the retained reported Lean4.19 distribution, with distribution authentication unestablished. The five finite lemmas report no axioms; both actual endpoints report only propext, Classical.choice, Quot.sound. No old proof compilation, replay, canonical registration, accepted-object adoption, or ledger change occurred.
