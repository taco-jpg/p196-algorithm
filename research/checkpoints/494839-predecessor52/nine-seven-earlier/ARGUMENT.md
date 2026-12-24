# Residual head45-nine: exact earlier43/44 history

Status: complete source candidate; independent source review, Lean compilation, official SAME-object replay 和 axiom audit pending.

## Original scope

Let Qs denote the original row at b+s for b in {0,80,160}. The only mathematical premises are the original capsB width rows=true 和 Q45.take4=[9,7,7,14]. The accepted width-six theorem supplies every observed coefficient. The head API 和 existing Head45EarlierSeconds consumer provide actual heads42/43/44=4/11/3, second43=12 和 second44=6. All observations use caps_window_partial_edge, with highCarry(b+s,Qs,k) from that same original full row at that depth. No omitted suffix is freely selected.

This premise is relevant to the residual D14/head9 branch isolated by Terminal45NineThreeCut. The result itself does not assume a D-family or actual49 row.

## Four-prefix

The moving44 edge consumes its original first coefficient. A five-cell observation toward [9,7,7,14] forces the remaining44 coefficient domains: third1/10, fourth6/15, fifth8/17. These are necessary marginal domains; no Cartesian realization is claimed.

The same stationary43 four-cell observation has only two third-coordinate cases:
- third43=10, third44=1, with fourth43=2 and H43(4)=1 and fourth44=6, or fourth43=7 and H43(4)=0 and fourth44=15;
- third43=14, third44=10, with fourth43=12 and H43(4)=1 and fourth44=6, or fourth43=17 and H43(4)=0 and fourth44=15.

For third43=10/fourth43=2, the actual43 five-cell relation toward fifth44=8 or17 requires fifth43>=14. The existing public Head9Third43Cut.phase42_ten_two_fifth_bound supplies fifth43<=10 from the actual42 five-cell relation. No duplicate proof of that public bound is introduced.

For third43=10/fourth43=7, the existing Terminal43TwelvePrefixBounds.caps_phase43_twelve_ten_fourth_bounds gives fourth43<=4. Thus this alternative also fails.

For third43=14/fourth43=17, Terminal43TwelveHistory fixes second42=8. The actual42 third-coordinate equation forces its third to6 or15. Its fourth raw output is a decimal residue at most9 plus a high digit at most7, hence fourth43<=16. This rules out17 without needing further earlier-row history.

The first public endpoint therefore returns exactly Q43.take4=[11,12,14,12], its actual H43(4)=1, 和 Q44.take4=[3,6,10,6].

## Fifth coordinates

Extend those same actual43 和44 prefixes by one cell. The actual moving44 edge still gives fifth44=8 or17. With fourth43=12 和 fourth44=6, the stationary43 fourth equation forces the carry quotient from its fifth coefficient to equal1. Its fifth-coordinate equation has only:
(fifth43,H43(5),fifth44)=(13,1,8) or (18,0,17).

The existing public Terminal42FifthBounds.caps_phase43_fifth_bounds supplies the fourteen_twelve component: if third43=14 和 fourth43=12, then fifth43<=16. It is applied to this original43 row, removing18 immediately.

The second endpoint returns exactly Q43.take5=[11,12,14,12,13], actual H43(5)=1, 和 Q44.take5=[3,6,10,6,8]. No bound or equation is transferred between different rows or offsets.

## Source preservation 和 remaining work

Private list/projection helpers are credited copies from earlier W20 sources. The source reuses the existing public42 ten-two fifth bound, the twelve-ten fourth bound, the twelve-second history, 和 the fourteen-twelve fifth bound. The explicit arithmetic steps expose only already bounded carry bits.

Head45EarlierSeconds 和 Head9Third43Cut refer to their reviewed proof-only repaired sources in the pending fixed31 retry. Terminal42FifthBounds has an actual successful unreplayed object from the first fixed31 attempt; official acceptance is still pending. The two Twelve modules are reviewed source candidates, also pending canonical verification.

The source is complete for these two necessary implications. It does not exclude the remaining prefix or decide P196. Earlier40..42 reconstruction 和38/39 constraints remain active research. All new endpoints need real compilation, SAME-object replay 和 axiom audit before being reported as established.
