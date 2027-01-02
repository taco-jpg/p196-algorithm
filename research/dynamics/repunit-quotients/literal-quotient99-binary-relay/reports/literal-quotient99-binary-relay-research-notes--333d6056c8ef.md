# Literal quotient99 GG relay and four-clock full-start exclusion

This checkpoint preserves two exact scoped results using the ordinary decimal reverse-and-add operation. Neither gives an infinite seed.

* `relay.json` (dbc2fdca68f042efd1a4c4cf14aaf63e16c98e32) contains the all-parameter arithmetic proof and literal checker for two families of the shape W0=1·0^a·1^b·0^(a−1), N0=99W0. For a=2,b≥3 and a=3,b≥4, two genuine growths produce a binary palindrome quotient and then a binary quotient, with all three actual N nonpalindromes. The exact exits are (10^(b+1)−1)108911−99 and 11·10^5(10^(b+2)−1), respectively. No reset to either source family is known.
* `full-start-prefix.json` (87bb0a251b7ce852b0c90038efd7b24e10311893) contains an exact all-width necessary-prefix graph excluding a literal binary quotient return at clocks 2,3,4, starting from any binary W with N=99W of full product width digits(W)+2. It does **not** exclude short-start relays, longer returns, offsets such as W−1, or any general Lychrel seed.

## Exact quotient formula and finite prefix argument

For a decimal W of width w, normalize the signed lag-two subtraction s_i=w_(i−2)−w_i, padded to w+2 columns, with borrow β_(i+1)=[s_i−β_i<0]. Let V be the reversed borrow integer Σβ_i·10^(w+1−i), i=1..w+1. Padded reversal of 99W is 99(V−R_w(W)). Thus the ordinary next quotient is W−R_w(W)+V when the product width is full, and W+(V−R_w(W))/10 when the top padded product digit is zero. Both formulas use actual decimal normalization; signed carries of the quotient sum lie in {-1,0,1}.

For full binary starts, the complete first six low and high quotient digits determine all relevant local coefficients at the next five outer columns. At the unknown inward cut both possible original borrows and all three signed normalization carries are permitted. Actual full/short width is checked from the top physical product digit and true quotient width; impossible width decreases are discarded. One known column is lost per clock. Therefore every genuine width at least 12 is covered by this necessary prefix graph, with no assumption about the unseen center. The four exact reachable prefix counts are 1046,735,393,129; binary prefix hits 41,0,0,0. This excludes all actual binary returns after 2,3,4 clocks. Widths below 12 are separately exhaustive (1359 initial full products; hits 259,0,0,0). Literal original arithmetic checked all 1365 full width-12 input quotients across four transitions, 5460 checks with zero missing prefix path.

`node verify.mjs` reruns both packet sources and exact literal receipts. Root independently rehashed and reran both packets.

## Renewal gap

The two valid GG relays do not contradict the full-start exclusion: they start with a short product. Their binary endpoint is full, and a subsequent binary return must take a different, genuinely longer route. The finite relay and the separate four-clock obstruction do not imply a Lychrel number.
