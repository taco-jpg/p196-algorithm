# Fifth-column arithmetic obstructions

Status: complete Lean proof source 和 five full imported type/axiom audits; independent source review 和 native acceptance pending. Imports only the existing Foundation. No finite enumeration, saved-path membership certificate, or physical theorem is used.

## Deriving the old fourth histories

initial_nine_fourth_trace takes the six original scalar recurrences with initial fourth9, the old high-cut guard9+b0<10, 和 binary b1..b5. It proves

    b0=0; d1=d2=18;
    d3=17+b2; d4=15+b2;
    d5=11+2*b2+b4;
    d6=2+4*b2+2*b4+b5.

Consequently d6=4 forces b2=0,b4=1,b5=0 和 trace9,18,18,17,15,12,4. d6=7 forces b2=1,b4=0,b5=1 和 trace9,18,18,18,16,13,7. These consequences use binary bounds 和 linear arithmetic, not membership in the268 computational records. The new public symbolic trace is the reusable Lean dependency for the physical consumer.

The saved-record projection in ORIGINAL_PATH_BINDINGS.json corroborates these literals at the original8 和16 relevant path IDs. That projection is provenance only 和 is not a proof premise.

## Pair(9,4)

nine_four_fifth_equations_impossible retains the exact fifth updates at edges1,2,3,4 和 the high-cut guards at rows2,4,5. The old b1,b3 和 new c2,c4,c5 are explicitly binary. Its result is False.

At edge1, high contribution(18+b1)%10 is8+b1; guardB2=0 forces y2∈{8,9}. The next nongrowth update then gives y3∈{9,17,18}. At edge3, the high contribution is(17+b3)%10=7+b3. The y3=9 arm produces y4≤8, contradicting guardB4=1. The other arms produce15≤y4≤17. Their nongrowth outputs satisfy y5≥11, contradicting guardB5=0.

The additional row3 guard(y3+c3)/10=b3 is unnecessary for this stronger arithmetic sublemma. Actual physical data still retains it; omission from the arithmetic hypotheses creates no new physical assumption. No terminal-row condition is used to exclude this pair.

## Pair(9,7): incoming support

nine_seven_past_fifth_support uses the exact edge3 growth update, edge4/5 nongrowth updates, 和 old high-cut valuesB4=0,B5=1. Growth high contribution8+b3 和 guardB4=0 force y4∈{8,9}. Thus y5∈{9,17,18}. GuardB5=1 forces newc5=1 when y5=9; the next coefficient is0. Inputs17/18 instead yield15,16,17,18. The SAME y6 therefore lies in{0,15,16,17,18}.

## Pair(9,7): outgoing support

nine_seven_future_fifth_support retains guard(y6+c6)/10=b6, growth y7=y6%10+(7+b6)%10, guardB7=0, both following nongrowth equations, 和 terminal y9≤9. All four relevant cuts have explicit binary bounds.

Growth gives y7≥7, while B7=0 gives y7≤9. If y7≤8, the first nongrowth yields15≤y8≤18; the second yields y9≥11, contradicting the terminal bound. Hence y7=9. Ifb6=0 the exact guard puts y6 below10 和 the growth equation gives y6=2. Ifb6=1, a below10 value contradicts the guard; in10..19, the same equation gives y6=11. The future support is therefore{2,11}.

nine_seven_fifth_equations_impossible composes the two preceding lemmas on the identical y6 和 proves False.

## Quotient control 和 mathematical status

The private mod_ten_window helper explicitly proves n/10=1 for10≤n<20 和 uses Nat.mod_add_div n10 to bind the remainder. The proofs use this helper at every critical two-digit modulo expression, together with Nat.mod_eq_of_lt for single-digit expressions. Small literal splits distinguish8/9 or the two binary old-cut alternatives; no large finite search occurs.

The new source does not claim that its equations hold for arbitrary rows. Root95 owns the separate physical width/carry proof 和 the exact same-history composition. Physical membership, original196 membership, full firsthit, 和 P196 resolution are not established here.
