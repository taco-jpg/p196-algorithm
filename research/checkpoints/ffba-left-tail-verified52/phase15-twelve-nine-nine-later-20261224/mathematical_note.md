# Complete suffix calculation

Let (B=12::9::9::J) with the actual reverse-inlet1 scan of (J) exiting1. Write (K=\operatorname{aligned}(J,1,1)). The retained phase16 word has prefix
[
\operatorname{aligned}(B,1,1)=6::0::0::K.
]
The complete phase16 prefix map gives (Q_{17}=9::6::0::G), with (|G|=|K|+1). Set (g=\operatorname{exitCarry}(G^{\mathrm{rev}},1)), so (g\in\{0,1\}). Its complete aligned image is (Q_{18}=9::13::g::H).

The original phase18 map, including its terminal4, gives the actual phase19 second coefficient3 和 third coefficient (4+g\in\{4,5\}). The length identity proves (|Q_{19}|\ge4); the third coefficient cannot be substituted with the external terminal4. Boundedness of the remaining suffix gives the actual reverse-inlet0 outlet0 at ((Q_{19}).\mathrm{tail}.\mathrm{tail}).

Apply the existing accepted `TwelveOneLaterSecondState` relation on the same Q. Its first two coordinates are now ((3,0)), leaving only the row
[
(3,0,7,14,1,9,6).
]
This fixes the actual phase20/21/22 second cells, phase21 following carry, 和 phase23 head. Both full input traces remain in the public conclusion.

Public endpoints:
- `PhaseFifteenTwelveNineNineLater.zero_zero_phase19_cells`
- `PhaseFifteenTwelveNineNineLater.returning_twelve_nine_nine_later`

These are necessary restrictions on an existing trace. This packet contains no proof of an original196 orbit entry, a First228 witness, or an all-width cap exclusion.
