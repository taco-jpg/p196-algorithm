# SAME Q18 departure reaches the supplied following exit

Status: SOURCE_ONLY_UNCOMPILED. The actual Lean source is511f34168deb01e591acbc213752dc1b4ba9c41b. The reasoning below describes its intended argument; no Lean compiler, replay, imported type check or axiom output has been produced for this source.

## Exact scope

Start with the SAME TenPhaseExitData at original indices i,j and a positive count. Its TenPhaseWalk supplies the last middle at s-1, where s=i+2*count<=j. The extra premise is only that this selected departure has q(s)=18. The theorem preserves the full original exit data and proves j=s+1 with full GrowingCoupledLowExit at that same index.

The composed generic result retains the complete Q9 result first. The supplied endpoint has precisely the original17 inputs L,W,P,J,a,r,u,v,q,h,p,g,b,c,e,f,old. It adds no raw FirstGReturn or PostReturn premise and makes no new actual-clock/witness selection. Original q7=15 branches, earlier hypotheses and all conclusions stay in the retained parent. The new phase conclusion is conditional on the existing q6=17,a6=15,q7=10 arm.

## Departure uses the actual previous middle

TenPhaseMiddleAt gives q(s-1)=8 with ordinary/reflected inlet0/0, or q(s-1)=17 with inlet1/1. These remain alternatives; neither is discarded. FlatNineAt supplies the original H and P inlet0/1 pairs. All actual Q growing and H/P nongrowing equations, coefficient bounds and carry quotients are obtained from the original context.

At q(s)=18 its ordinary output and current reflected carry are both1. In the q(s-1)=8 case, the actual growing equation is H+10=27. In the17 case it is H+20=37. Thus H=17 in both cases. The next reflected Q carry is bounded by1; it is deliberately not fixed.

H's actual equation gives P=14+the next reflected H carry, so P is14 or15. The P equation gives G at least8. The full nine-band guard restricts G to9 or at most4, hence G=9. The exact P equation then forces P=14 and P's next reflected carry1; H's next reflected carry is0. Ordinary H/P outputs are both1. The full band is recovered through nine_coupled_at and growing_nine_at, rather than being replaced by scalar equalities.

The original supplied exit has G(j)<=4. Since G(s)=9 and s<=j, s<j follows. Therefore s+1<=j<W is available before any following Q map; P=W+1 supplies the H/P room.

## Following cell and the original guard

At t=s+1, the SAME previous Q value is18 and both Q inlets are1. H has inlet1/0 and P has inlet1/1. The actual H reflected quotient forces H<=9. The growing equation is

H + 10*(Qordinary+1) = Q + 19 + Qreflected.

If Q<=8, both Q outputs in this equation are0; H=Q+9, so H=9 and Q=0. If Q>=9, ordinary Q output is1; Q>=10 would also force reflected Q=1 and H=Q>=10, impossible. Thus Q=9 and H is8 or9. These arguments use coefficient/carry bounds and the actual quotients, not an enumeration of possible rows.

Suppose H=8. Its actual nongrowing equation with inlet1/0 gives P17 or18. P's actual equation with inlet1/1 then gives G>=15. The unchanged full guard again gives G=9 or G<=4, a contradiction. Therefore H=9. The H quotient fixes next reflected H=0 and ordinary H=1, giving P=9. P's reflected input1 then fixes its next reflected carry1, with ordinary P=1, and the exact equation gives G=0.

The resulting Q alternatives are retained exactly: Q0 with ordinary/reflected outputs0/0 and only a bound on the next reflected carry; or Q9 with ordinary/current/next reflected carries1/1/1. No stronger Q0-only conclusion is asserted.

Because G(t)=0, the full nine-band alternative is impossible. low_exit_coupled and growing_low_exit preserve the actual whole low-exit predicate, including its carry/map/guard information. If t<j, the SAME original before predicate would force G(t)=9. Hence j=t=s+1. No new exit witness is chosen.

## Preservation and proof dependencies

The five private physical helpers are copied literally from the selected Q9 sourcea21b445d2f477c6c1cb1427104c43940441ccd92, because their private visibility prevents an external qualified call. They are existing facts, not new mathematics. The departure scalar lemma distinguishes previous8 from17; the following scalar lemma combines the existing long-phase eighteen_following_small/following_zero_exit reasoning with complete actual-port conclusions. The supplied parent75ed remains untouched.

The actual middle adapter and generic SAME-exit proof are exact documented adaptations of the Q9 source. Full parent source and API text remain unchanged. The new source has seven public declarations/86 explicit arguments/four definition bodies. Its full audit retains the complete Q9 audit byte-for-byte and adds those seven contracts:315 declarations/2656 explicit arguments/175 definition-body assertions. Every requested #print axioms is preserved or added; these are requests, not observed axiom results.

## Remaining mathematics

This is a necessary conditional restriction. It does not exclude occurrence of a Q18 departure, bound count by a constant, produce an actual recurring macro, or solve the original decimal196 conjecture. The other departure transitions and original q7=15 branch remain separate obligations. The next technical gate is independent source/API review, followed by authorized exact-cone native verification; the current original7 resource contract is unchanged.
