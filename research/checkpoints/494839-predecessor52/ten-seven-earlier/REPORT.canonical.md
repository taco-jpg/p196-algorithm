# Original43 ten-seven earlier history

Status: PENDING CANONICAL VERIFICATION.

The single endpoint in module `P196.W20ScalarT240.Terminal43TenSevenEarlier` starts from the original `capsB width rows=true` and the actual row prefix `(rows[b+43]).take5=[11,10,7,3,10]`, independently for `b=0,80,160`. It proves the following necessary history on those same original rows:

| Actual row | Required prefix or carry |
| --- | --- |
| `b+41` | `take5=[2,7,10,10,13]` and actual `highCarry(b+41,row,5)=1` |
| `b+42` | `take5=[4,15,1,2,8]` |
| `b+40` | `take6=[2,0,7,p,q,f]`, with `p∈{3,12}`, `q∈{7,16}`, `f∈{6,15}` |

The argument uses the accepted width-six result and original head, digit-bound and partial-edge projections. The actual moving40 edge is observed at depths3 through6, so each target prefix is cropped by one cell. The stationary41 and42 observations retain their prefix widths. Every inlet is the normalization suffix carry of the same full source row; changing observation depth does not introduce an independently chosen bit.

The initial42 inverse gives source second6 or15 and third1 or10. The original40 second becomes0. The separate `Terminal40ZeroThird` bound then restricts its third coefficient to at most7. The resulting alternatives are eliminated or retained using the shared fourth and fifth equations. One discarded branch forces the same41 fifth coefficient both at most8 and at least9. Another forces it both at least14 and at most13. The third15 branch at41 forces a fourth coefficient0 or5 although the moving40 edge makes it at least7. In the surviving branch, the fourth and fifth equations fix the displayed41 and42 prefixes and the depth-five carry, while bounding the next40 coefficients.

The registered endpoint is `W20ScalarT240.Terminal43TenSevenEarlier.caps_phase43_ten_seven_earlier_history`. Its scope is a necessary-history implication. The three displayed two-element source domains do not assert that every combination is realizable. The result does not exclude the entire D family or decide P196. The detailed argument and exact source-dependency identities are retained with the excluded `ten-seven-earlier` checkpoint packet. The proof composes original physical edges and symbolic arithmetic; it introduces no new global prefix enumeration or mask assumption.
