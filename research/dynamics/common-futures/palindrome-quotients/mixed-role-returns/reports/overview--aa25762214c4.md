# Corrected mixed palindrome-quotient role cycle: two actual returns

A palindrome-quotient representative is the nonpalindromic integer (10P) where (P) is a literal palindrome. Its ordinary reflected raw sums integrate uniquely into a palindrome half by (p_i=q_i-p_{i-1}), with (p_{-1}=0) and (0\le p_i\le9); if the original width is odd the true central raw sum must be (2p_{m-1}). In even original width the reconstructed palindrome (P) has odd length, with the last integrated digit at its center. Equal full folded raw words have equal next original integers.

## Corrected head role

A Pal4 FFG→Pal7 transition forces the Pal4 second palindrome digit0: the first two F heads must be8 then16, requiring zero inward carry at both. At the original first pair after the head, raw sum(4+b) has first F emission (2(4+b)+h_2\le9), hence (b=0). The Pal7 second digit lies in7..9. Thus a subsequent Pal7 FG has head6, not5. For Pal6 FG to return Pal4 with second digit0, the necessary Pal7 second digit is7 or9 and the Pal6 second digit is8 or4.

The actual seven-step calendar FFG FG FG admits real centered rows, not just exterior profiles. A temporal column state stores at each clock the exact low/high carry and pending high digit, the previous integrated palindrome digit at four roles, and high-witness flags for the first two F clocks. For each original source digit, propagate the emitted raw coefficient through the seven clocks, enforcing actual carry and palindrome-role constraints. On each spatial cut, test the true center: normalize the remaining symmetric raw middle with the incoming low carry and required outgoing high carry; for G append the pending high digit to the normalized middle before reflection. This reproduces the exact newborn pair and terminal singleton.

The accompanying checker stops after finding a genuine odd-width terminal at a first BFS hit (3167 states, 3166 generated edges; not a complete graph enumeration). The source palindrome half is 4025. Independent original-integer arithmetic gives:
```
t0   402552040        Pal4 half4025 odd
t1   442807244
t2   885515488
t3   1770031076       Pal7 half77012 even
t4   8471331847
t5   15952663595      Pal6 half68626 odd
t6   75489289546
t7   140087588003     Pal4 half400884 even
t8   440973368044
t9   881836747088
t10  1762584385276    Pal7 half771674 odd
t11  8488419237947
t12  15985748386795   Pal6 half6886739 even
t13  75754133145746
t14  140508266291503  Pal4 half4051826 odd
```
All 15 literal rows are nonpalindromic. Each displayed Pal role means full raw equality with the corresponding (10P), hence equality of the next actual integer. Six true growths occur over the two seven-step returns. This is one seed with two actual finite role returns, not an infinite construction or a bounded-hit proof.

A three-pair projection of the same role calendar allows only Pal4 third palindrome digit0 or2 to complete the seven-step macro under these second-digit branches. The actual final third digit5 is outside that recurrent head class. This is not a proof that the literal seed eventually hits a palindrome.

Run `node check.js`. Immutable checker source `2388432d0619489907822dd856fe618373dd60dc`, independently replayed, including every literal integer and true center.

## Scoped all-width append exclusion

A sufficient regenerative construction would have been a literal palindrome-half map (h\mapsto hX) over two macros, with the three new digits (X) read at a returning complete temporal cut state. The second checker uses all 14 chronological physical carry ports, previous integrated palindrome digits at all seven roles, and four required F high-witness flags. It enforces equality of input and output palindrome digits at every original ordinary column, and tests both true terminal parities, requiring exactly three extra output digits and all actual integrations/center equations. It admits both necessary second-digit branches and recurrent Pal4 third digits0 or2 at all three cycle endpoints. The graph exhausts after **321 states, 320 edges, 40444 recursive column visits, zero terminals**, with no resource cutoff. Hence even a single append of this kind is impossible in this specific two-macro role calendar with recurrent head-three constraints. It does not rule out changing interior payloads, different calendars, or unlisted role branches.

Run `node append14.js`. Immutable source `2f046f9921ca2a00e5ccb8778c8d781adc644cc6`, independently replayed.
