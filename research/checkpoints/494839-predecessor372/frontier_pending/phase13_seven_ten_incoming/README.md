# Original low13 fifth7/sixth10: incoming source and width8

Status: SOURCE_ONLY_UNINVOKED. Root owns first native.
Logical root: frontier_pending/phase13_seven_ten_incoming.

## Exact original caller

```lean
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=10)
```

There is no added width or carry premise. This pair uses accepted918e directly and is independent of the pending SevenTenFuture pair.

## New same-row consequences

1. Actual Q12 seventh = 6 + 9 * actual H12cut6.
2. The source12 physical tail at width7 would be 6 or15. The unchanged scalar12 values at bases0/80/160 are8/14/2, so width>=8.
3. The actual12→13 eight-to-seven crop gives 5<=Q13seventh<=16.

The complete profile retains source12 sixth4/13, its exact seven/eight-cell prefixes, source12 seventh/eighth, actual source13 seventh, and separate actual12cut6/cut7/cut8.

The scalar inverse splits only p12=4/13 and actual12cut6=0/1. The reflected source12 digit is between5 and7; the other contribution is a decimal remainder between0 and9. No numerical diagnostic or old finite classifier was evaluated.

## Public interface

Namespace W20ScalarT240.Terminal13SevenTenIncoming.
- caps_low11_phase13_seven_ten_source_seven
- caps_low11_phase13_seven_ten_incoming_profile
- caps_low11_phase13_seven_ten_width_eight
- caps_low11_phase13_seven_ten_incoming_seventh
- caps_low11_phase13_seven_ten_seventh_bounds

All five original endpoints have the identical caller above.

## Exact sources and verification

PURE ae8b97e059948773407062c937c4b08d2d669169, 2348 B, SHA256 d5fcab28c4b1794a372a9384d6ac011946eb37f701d783f8cc29bfcdec0467bd; four audits.
ACTUAL c460ae2b479f53bd6ae4fa63084ad85cc4feec54, 12133 B, SHA256 284271782af5d92c92f4db5739405a078e72fb4de54b8104af7e8154d64ddec5; five audits.

Complete API 3a0d8e4c7a42f0e6a4bac8e263ff63bae8b4cd34.
Static review ddfa5149eb189a6dbd93955734fd12da267821ea:112 checks,0 findings.
Scope a38200825bff3b6bd1be51269ee8e5b65d274b15:2 new /224 accepted /226 total /9 ordered audits.

These records certify exact source custody and static checks only. Both subjects remain uninvoked. No whole original-sixth10 exclusion is claimed.
