# Conditional fourteenth-column exclusion

The endpoint preserves the entire ThirteenthSupport result. Its new conclusion is restricted to the existing `(U10,Q9,Q10,Qcut10) = (9,5,9,0)` branch: `U13 = 17` implies `U14 ≠ 16`. It does not remove that original four-coordinate tuple.

The thirteenth result supplies the same actual `U/T/R/Q` state and the zero reflected cut of the actual grown row `B` at `(L+1)-14`. Assuming `U14 = 16`, a nonzero reflected U cut at `L-15` forces `T14 = 14`, then `R14 = Q14 = 9`. The growth equation gives `B14 ≥ 11`, contradicting the zero reflected B quotient. Thus the actual U cut at `L-15` is zero.

One accepted Eighteen predecessor witness supplies both growing transitions `A → P → U`. The same incoming recurrences give `P12 = 9`, `P13 = 7`, `A13 ∈ {2,11}`, and `P14 ≤ 12`. The assumed current digit and the actual P reflected quotient then force `P14 = 9`, with zero P cut at `W-15`. The next A coordinate lies in `{7,16}`, so its emission forces `P15 ≥ 6`. The two actual zero reflected quotients together with `U15 = P15 % 10 + 9` force `P15 = 0`, a contradiction.

The required room for A coordinate15 is derived internally from the original terminal-palindrome premise and accepted Foundation bounds. No width premise or additional predecessor witness is introduced. This is an uncompiled source proof; no scalar model or native theorem was evaluated.
