# Eliminate the entire fourth17 arm

Status: complete source; independent review pending; uncompiled; unreplayed.

The conditional cut keeps all required original-row premises: actual31.take4=[8,10,12,17], actual H31(4)=0, actual33.take4=[10,7,12,7], under the original cap predicate with independent offset b0/80/160. The residual36 wrapper obtains precisely these premises from the reviewed fourth-history theorem.

## SAME32 constrains SAME31 fifth from above

The actual stationary31 depth4 edge computes SAME32.take4=[18,1,6,15]. Write v for SAME32 fifth, c for its actual depth5 inlet. The moving32 depth5 edge targets the given actual33 prefix, so its fourth output gives

`(v+1)%10+(15+(v+c)/10)%10=7.`

The actual quotient is0 or1; the two branches force v=1 or10. No H32(4) value is asserted.

Write y for SAME31 fifth, d for its actual depth5 inlet. The accepted original carry recurrence at index4 gives

`H31(4)=(y+d)/10=0.`

The stationary31 depth5 edge gives `(y+1)%10+(y+d)%10=v`. The y=9,d=0 wrap emits9, which is neither retained v value. Otherwise both sums are below10, yielding 2y+d+1=v. Hence y≤4.

## SAME30 forces the same fifth from below

The exact public third12 history theorem supplies SAME30.take3=[15,4,8] from the SAME31 first three cells. Write r,v30 for SAME30 fourth/fifth, d30 for its actual depth5 inlet, k=(v30+d30)/10. The actual source bounds imply k≤1.

The fourth output of stationary30 is17, so

`r%10+(8+(r+k)/10)%10=17.`

Splitting the actual (r+k)/10 bit gives either r=9,k=0 or r=18. Its next output is the same y above:

`(v30+r/10)%10+(r+k)%10=y.`

For r=9,k=0 the high digit is9. For r=18 it is8 or9. The low digit is nonnegative, so y≥8. This contradicts y≤4.

## Residual36 result

Under original36.take5=[13,17,3,1,15], the preceding theorem had three paired original31/32 branches. The new wrapper removes exactly the fourth17/H31(4)=0 branch. It retains:

| SAME31.take4 | H31(4) | SAME32.take4 | SAME33.take4 | H33(4) |
|---|---:|---|---|---:|
| [8,10,10,9] | 1 | [18,1,2,0] | [10,3,2,3] | 0 |
| [8,10,10,9] | 1 | [18,1,2,0] | [10,3,2,7] | 1 |
| [8,10,12,12] | 1 | [18,1,6,6] | [10,7,12,7] | 0 |

The original cap width theorem supplies width≥6, sufficient for every depth5 edge. No extra width premise, fixed H32(4), fixed H26(3), or full-family exclusion is introduced. All research dependencies remain canonical-pending.
