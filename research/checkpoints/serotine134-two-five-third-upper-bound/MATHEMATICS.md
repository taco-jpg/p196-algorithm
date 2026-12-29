# General actual [2,5] third bound

The sole public theorem states that a supplied canonical original196 row with width at least five and folded columns 2 and 5 has third folded column at most 13. It has no fourth-column premise. This is source-only Lean, with independent review and native compilation pending.

## Growing incoming branch

The existing physical head identity makes the incoming leading coefficient 11 and low carry one. Let a and b be the next two reflected carry bits. The new second-cell lemma uses a=(x+b)/10 and 5=(x+1)%10+(11+a)%10. Splitting the explicit bit a gives x=3+9*a. Consequently the delayed summand of the third emission, (3+9*a+b)%10, is at most four; the other decimal remainder is at most nine. Their sum is at most 13.

## Nongrowing incoming branch

The two existing zero/zero cell identities on the same physical predecessor give coefficients 1 and 2, low carry two equal to zero, and reflected carry two equal to one. The actual predecessor obtained from the supplied canonical row is retained at clock k-1. The accepted Actual196OuterOneGlobal.actual196_outer_one_tail is applied directly to that same canonical witness, so its third coefficient x is at most 2+9=11. The third nongrowing cell satisfies y+10*(a+1)=2*x+b with b at most one. Thus y is at most 13.

## Actual history and scope

The literal actual_predecessor utility supplies the canonical predecessor, admissibility, length at least four, exact nextWidth join, and full column join. The proof uses indices zero through two only. The existing canonical width bound supplies k>0. Both incoming carry alternatives are covered; the nongrowing argument is specifically actual and is not asserted for arbitrary admissible rows. No numerical orbit suffix, finite scalar census, old proof suite, native invocation, occurrence, or global closure claim is added.

## Existing evidence and consultation

Twelve private utilities are copied literally from the accepted current TenFourSixteenNineReturnFrontier source. The module imports only the accepted Actual196OuterOneGlobal supplier. Root supplied the initial algebraic route; the current author wrote this new separate module and its full audit. The existing c5f997 obstruction and the fixed native cohort are unchanged.
