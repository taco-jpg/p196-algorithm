# Compensated nonuniform contact birth and exact forced exit

Companion: 3dcab92c35c47399161c16b1f886db5952e8b89e. Analytical draft and original integer replay, not Lean compiled, not an existence result.

Let A=[6,6,12,12], C=[6,6,4,6,12,14,12,12]. Both are anti-complement pulses (q reversed and complemented 18 gives q). Conditional on independent opposite carry ports throughout and sufficient neutral gaps, the exact 12-clock word M=GFGFFFGGFFFF sends A to B=[8,8,16,16,2,2,10,10] and C to D=[3,13,8,10,5,15]. C's output starts three columns later than its original start (three q9 trimmed at each end on the ninth clock F); A starts at its original column. Before each of 12 clocks, both first strict signs are exactly 011001101101 (0 below9, 1 above9). Therefore their intervening neutral gap remains compatible; four G shrink it by four, C's trim restores three, so net gap drift -1. The combined nonneutral-containing pulse widths change 4+8 -> 8+6, net +2, exactly the true folded-width growth from four G, before accounting for gap redistribution or outer caps. This resolves the elementary simultaneous-birth width deficit for one macro but not recurrence.

Physical witness (150-digit source, original reverse/add):
999909025299499999999669999999966999999996646999999999966999999996699993697090006710000000033000000003353000000000033000000003300000000330590000201405

Source q[31:35]=A and q[41:49]=C, shared gap length 6. Actual macro M (width 150→154), every row including source nonpalindromic; final q[31:39]=B, q[39:44]=9^5, q[44:50]=D. Both outer auxiliary pulse endpoints are affected by real caps, so this is a real two-pulse body transition, not cap closure.

## Exact obstruction to continuing independent Opp9 evolution

For an isolated strict first pulse value x with opposite external port, G creates first value x+10 if x<9 and x-10 if x>9; these are strict for the values here. F creates first value 2x+1+h for low x (h is its incoming high carry bit), or 2x-20+h for high x. For B and D under consecutive G, the first values toggle respectively 8↔18 and 3↔13. Hence every F after any such G run sends the first B value into {16,17,18}, the first D value into {6,7,8}, regardless of their internal columns. The anti-complement property gives opposite last values. Thus the common gap switches from opposite to matched ports at the first F. No independent Opp9 continuation can remain valid forever.

The actual head allows at most three consecutive G. Indeed if q0≥10, the new q0=q0−9; if q0=9 and G, new q0=10, because the low digit is9 and new high digit1. q0≤8 forces F; a possible run 18→9→10→1 has at most three G. Consequently with the actual final shared gap5, at most three G reduce it to >=2 before F is forced, so there is no direct contact to bypass the mismatch. That F leaves the existing q9 gap neutral but creates same-category neighboring strict endpoints; the NEXT F sends the matched q9 gap to q0 (both port bits1) or q18 (both0). The NEXT G sends the interior gap columns to q0 or q18 likewise. This is a forced exit into a thicker nonneutral stock sector, not a contradiction to all possible orbits.

The prospective next lane is an exact matched-gap release and re-pairing of B/D after this forced mismatch, not an externally selected repeated M.

Reproduce physical witness:
```python
n=int("999909025299499999999669999999966999999996646999999999966999999996699993697090006710000000033000000003353000000000033000000003300000000330590000201405")
def fold(n):
    s=str(n)
    return [int(s[i])+int(s[-1-i]) for i in range((len(s)+1)//2)]
assert len(str(n))==150
assert fold(n)[31:49]==[6,6,12,12]+[9]*6+[6,6,4,6,12,14,12,12]
w=""
assert str(n)!=str(n)[::-1]
for _ in range(12):
    m=n+int(str(n)[::-1]);w+="G" if len(str(m))>len(str(n)) else "F";n=m
    assert str(n)!=str(n)[::-1]
assert w=="GFGFFFGGFFFF" and len(str(n))==154
assert fold(n)[31:50]==[8,8,16,16,2,2,10,10]+[9]*5+[3,13,8,10,5,15]
print("compensated physical birth PASS")
```

No altered definitions, new branches, PRs, paid usage or claimed Lean evidence. The local anti-complement carry recurrence gives the conditional general macro; the actual integer proves one physical instance only.
