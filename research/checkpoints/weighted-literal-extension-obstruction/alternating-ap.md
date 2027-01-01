# Alternating two-ended literal extension, weighted gap two

A virtual append edge preserves all digits except the leading digit, which it may replace before appending one digit. A virtual prepend edge preserves all digits except the units digit, which it may replace before prepending one digit. Alternate these two kinds of edge, requiring exact common future f³(n)=f(M) at every edge. The one-digit growth per virtual edge is compatible in principle with two actual clocks per edge; this is not the elementary strict-growth-per-clock obstruction.

For an append edge the exact equality is rev(f(n))+rev(f²(n))=9n+δ(10^L+1), δ=new leading+new units−old leading. For a prepend edge it is the same equality with 9rev(n), δ=new leading+new units−old units. Modulo 3, units, conservative exact normalized mantissa bounds for L≥3, and the actual three-clock/next-representative growth accounting give the finite necessary endpoint graph in alternating-ap.js.

There are four possible recurrent SCCs. Two FGF SCCs have endpoint sums 8 and9. The other two have GFG clocks and pairs 89 alternating with98, or99 alternating with99.

For the FGF SCCs, one append+prepend pair inserts a single stable paired layer at the outer edge. An old layer has digits (L_i,R_i), with left digit L_i and right digit R_i. The next source layers, when read at the same outer column, have raw sums:
- q0=L_i+R_i
- q1=L_i+R_prev
- q2=L_prev+R_prev.

The previous layer at the first ordinary column is the newly inserted layer (intermediate leading digit, original units). For endpoint sum8 the alphabet is L∈{3,6}, R∈{0,3,6}; for endpoint sum9, L∈{3,6,9}, R∈{0,3,6}. The exact transducer carries five original clock rows F,G,F,G,F and two independent F checks of the virtual representatives. It compares the actual low/high emitted digit pairs at the third and fifth original clocks, not merely their sums. The initial true head is respectively 17→8→17→8→17 or18→9→18→9→18 in the actual common-future orbit.

The macro terminal is physical in both parities: an even original source gives a true center digit R_last in the first virtual source, and one extra ordinary pair L_last+R_last in the second; an odd original source has a fixed true center C, giving one extra ordinary pair C+R_last in the first virtual source and the same fixed center in the second. The original intermediate G terminal shifts and signed-free original carry conditions are all checked.

Complete reachable spatial graphs:
- sum8: four actual head stacks, 32 reachable states, eight ordinary arcs, zero even terminals and zero odd terminals (all ten true center digits).
- sum9: four actual head stacks, 36 initial/reachable states, zero ordinary arcs, zero even or odd terminals.

Thus there is no finite source for either recurrent FGF geometry, even before checking further generations.

The remaining GFG SCCs insert paired layers (9,9) only. Eventually all retained variable outer collars are digit9, with fixed middle and outer exceptions. Their actual common-future values have fixed positive low subtraction B (units 7 or8), and long 9 reservoirs at both outer ends. Over the next four actual clocks, these reservoirs retain digit9 outside a bounded cap (raw18 forces carry1, at most one extra cap digit per clock). Choose fixed padding m greater than all these finite cap lengths and smaller than the increasingly long 9 reservoirs. The low m digits have form 10^m−B, and reversed high m digits have form 10^m−D with D>0; choose m sufficiently large to avoid wrap of their sum. Thus low subtraction strictly increases B→B+D at each clock. The virtual AP return instead preserves its fixed low subtraction, contradiction.

This negative applies only to alternating literal two-ended head/tail replacement with one appended/prepended decimal digit and this specific gap-two equality. It is not an exclusion of general same-future rank chains, different clocks, interior insertion, or decimal Lychrel seeds.
