# Complete correlated Q13 successor support

Status: authored Lean source only. Compilation and independent review remain pending.

Let T = nextColumns U L, R = nextColumns T L, Q = nextColumns R L, j = i + 1, and k = j + 1. The theorem preserves the full original seventeen-input result. Under its conclusion guard Q(i) = 13, the original matched base is2, and the same next row falls into one of these already proved branches:

| U(j) | Same matched base at j | Existing supplier | Q(j) |
| --- | --- | --- | --- |
|7|5|ThirteenSevenContraction, reflected-R1|0 through5|
|8|6|ThirteenEightSuccessor|9 through13|
|9|7|FiveThirteenNineSuccessor, Q13 conclusion|17 or18|

All three full branch conclusions are retained, including actual reflected carry bits and room. The disjoint bands give the new common decoder U(j)=7+Q(j)/8 and Matched P W j (5+Q(j)/8). Hence following Q values6,7,8,14,15,16 are excluded. This is support restriction, not an existence claim for every remaining value.

At k, the theorem keeps the full low011 physical row and k<W. Matched cases retain the exact existing choice predicates. Lower cases are Q(j)=0 or1 with U(k)=4, Q(j)=9 with U(k)=5, or Q(j)=17 with U(k)=6. Upper cases are Q(j)=5 with U(k)=15 or Q(j)=13 with U(k)=16. In particular Q(j)=0 forces LowerMismatch P W k and U(k)=4; Q(j)=17 forces either Matched P W k0 with U(k)=7 or LowerMismatch P W k with U(k)=6.

The theorem neither changes the original tuple nor adds width, future, canonical-frame or ancestor premises. Source232 is not used at the reflected-R1 U7 inlet. Scalar arithmetic is isolated from the full phase context. The full literal audit expands all26 proposition definitions and preserves all17 inputs and the entire parent conclusion.
