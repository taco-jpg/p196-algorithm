# Original phase28 third coefficient13 or18

Status: independent source/math/API review PASS; compilation, official replay and endpoint audit pending.

The single public endpoint proves, under original caps and each independent offset b=0,80,160, that the third coefficient of the actual phase28 row is13 or18. Every projection uses the actual source row and its actual highCarry at the specified depth. No new width or carry hypothesis is introduced.

## Original31 restricts the same30 second coefficient

The corrected public Terminal31TenThirdBounds theorem, source c0d92e1372e284f33b25a69bbeee4362e1fc9c5d, gives second31=10 and third31>=9. Its complete upper13 bound is available but is not needed for this new restriction.

Project the actual30 depth3 stationary edge into [8,10,T]. If its source is [15,a,z] with inlet c, the second equation is

(a+1)%10+(15+(a+(z+c)/10)/10)%10=10.

Both actual nested quotients are bounded by1. Splitting only the outer quotient0/1 gives a=4 or a=13. This uses a symbolic digit equation, not a coefficient census.

## The actual30 second4 branch

The same actual29 depth3 edge into [15,4,third30] has source [17,A,B]. The exact copied phase29_four_inverse proves A=11, retaining the actual inner quotient and third-coordinate equation.

Now project actual28 at depth3, so its target is the actual29 two-prefix [17,11]. The moving head equation forces source second7. With q=third28 and c=H28(3), the next equation becomes

q%10+(7+(q+c)/10)%10=11.

The existing public Terminal28ThirdLowerBound gives q>=9. Since q<=18 and c<=1, the same bounded-quotient equation forces q=13; the alternative q4 is incompatible with the original-row lower bound. This branch does not require a newly selected inward carry or a separate fourth-cell assumption.

## The actual30 second13 branch

The reviewed public Terminal30ThirteenHistory domain supplies third30=9 or18. Apply the same actual30 depth3 edge to the original31 third T:

T=(z+1)%10+(13+(z+c)/10)%10.

If z=9, the coefficient9 crossing is retained in the calculation: the output is3 or4, contradicting the actual31 lower bound9. If z=18, the actual quotient is1 and T=13.

The already-complete Terminal31ThirdThirteenEarlier public history, source17233db5f1ce0a4c0c3b577c1327984c8e14878b, then supplies the same actual28 four-prefix [9,7,18,9]. The new adapter takes its third coordinate, giving third28=18. Its deeper26/27 argument and tail-port work are not duplicated here.

## Dependency and proof scope

Four direct physical imports are accepted. Four direct research imports remain source-reviewed but uncompiled/unreplayed: corrected generic31 bounds, original28 lower bound, actual30 second13 history and actual31 third13 earlier history. Their dependency graph does not use this new module, so the composition is acyclic.

Ten private declarations are exact credited copies, with complete bytes and hashes in HELPER_IDENTITY.json. Three short new scalar lemmas and one actual-caps adapter establish the single public endpoint. The result asserts only the13/18 domain; it does not assign any new carry, exclude all original caps, or claim a P196 result. Active priority8 and frozen43 are unchanged. No compiler, solver, census, replay, cache/ledger operation or ref mutation was performed.

Independent review receipt: ee8ac073f7ace1f4477add2ab4b0231195258fe4. The original pending descriptor, argument and report remain preserved in the final package.
