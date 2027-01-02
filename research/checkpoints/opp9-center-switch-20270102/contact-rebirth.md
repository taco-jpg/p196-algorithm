# Actual contact, one-cell rebirth and forced recontact

2027-01-02. Exact contact adapter and one physical finite family for the targeted balanced center switch e679554db7f4297cef29fba9e735433f6fd3fbab. The earlier paired zero-guard budget applies until contact, not across rebirth. This note tests the first structurally selected simultaneous flat contact, not a search over contact times or cap lengths. It proves a real positive separator rebirth, but not an indefinitely replenishing one.

## Exact signed contact transfer

Use the original folded carry notation: the raw coefficient at index i is q_i, ascending input l_i and descending input h_(i+1), ascending output l_(i+1) and descending output h_i. The emitted digits are A_i=(q_i+l_i)%10 and C_i=(q_i+h_(i+1))%10. Flat output is A_i+C_i and growing output is A_i+C_(i-1), with the actual leading1 at the outer boundary. All selected contact indices are ordinary positions away from the true center.

Suppose a removed zero guard brings a strictly positive left edge x and right edge y into contact. Let α be the actual ascending bit entering x from the exterior and β descending bit entering y from the interior. The outgoing bits into the former gap are c=(x+α)/10 and d=(y+β)/10. They become incoming bits on the other packet. These bits are exactly the old edge bits of the separated calculation: their determining inputs come from their own packet. Compared to the separated calculation with zero incoming from the gap, the contact adds ascending bit c to the right packet and descending bit d to the left.

A 0→1 incoming-bit discrepancy at any raw column q changes the emitted digit by −9 and preserves the carry discrepancy iff q=9. Otherwise it changes the digit by +1 and synchronizes the outgoing carries. Therefore each new cross bit of1 gives a **signed packet** of −9 at the consecutive raw-nine sites encountered in its direction, then +1 at the first strict reset, if any. This is the exact whole-block signed transfer, not an uncorrelated choice of port at each position. If there is no strict reset before a physical boundary, the discrepancy must be handled at that actual boundary; this note does not assume otherwise. On G the reflected emitted stream shifts one index, so its signed packet must shift with it.

Write w(q,b)=1 if q=9 and b=1, zero otherwise. Since (q+b)%10=q%10+b−10w(q,b) for raw q∈[0,18], flat contact changes the two old boundary outputs by d−10w(x,d) and c−10w(y,c), respectively, with the above whole-block continuation. At G the two boundary emissions that would have been at separate indices of the surviving guard are merged:

    growing contact coefficient
      = (y+c)%10+(x+d)%10
      = [c+x%10]+[y%10+d]−10w(x,d)−10w(y,c).

This coefficient is zero iff one of (x,y)=(9,10) with α=0; (10,9) with β=0; or (9,9) with α=β=1. Proof: both nonnegative emitted digits must vanish, so x+d=y+c=10 (positive raw edges and binary bits); substituting actual c,d gives exactly those three cases. The zero is a new local site, not an automatic renewal of a whole guard.

## Necessary inverse for a long regenerated zero block

An ordinary F zero coefficient requires both emitted digits zero at its one old column. Since the raw range is [0,18] and both incoming carries are binary, the column is either raw0, both incoming/outgoing0; raw9, both incoming/outgoing1; or raw10, both incoming0 and both outgoing1. For *two adjacent* such columns, the ascending output bit on the first is the ascending input bit on the second, and the descending output bit on the second is the descending input bit on the first. This rules out both mixed types and every adjacent raw10 case. Thus an F zero block of length K≥2 must arise from an old zero block of that same length (matched00) or old nine block of that same length (matched11). A G zero block of length K≥3 forces both emitted digits zero at its K−1 internal old columns, hence those K−1 columns obey the same homogeneous classification. One-column births can use other boundary cases; do not generalize the long-block conclusion to them.

In particular, to create a long new separator where the old one was already gone, a single F needs a comparably long matched11 nine run, and G needs either a comparably long old zero interval or matched11 nine run. An opposite-port9 run is not such a source. This is only a one-clock inverse condition; later genuine port changes or newly created long runs are not ruled out.

## Selected simultaneous contact in the actual source

Use exactly the published H and T of e679554d..., with its actual initial center8438. Set L=7 instead of the guarded L≥64; keep M≥64. This choice is determined by the first simultaneous edge-carry loss at t10 in the long source, not by a scan: the earlier guard losses total5, so the original guard length7 makes its remaining length2 at t10. Both edge carries are1 under the known F, producing two adjacent nonzero emitted edge coefficients at t11. Before t10 the shortened guard remains nonempty; the separated zero-front word law proves equality with the long source after deleting57 zero coefficients, for every preceding clock. The final F commuting deletion is also exact: the two shortened edge zeros are distinct and their emitted carries are both1, so it is precisely a deletion to adjacency, not an overlapping negative-width zero gap.

The short physical folded row at t11 is therefore the long L64 row with57 zero coefficients removed. Its contact adjacent pair is (1,1) at absolute external indices46,47. The actual carry bits into the opposite packet are both0. The t11 actual G merges the two long reference boundary emissions1,1 to a single2; the following actual F doubles the merge to4. Continuing the original already published head prefix only, the exact distinct short-word map is below. Each row cancels an identical maximal common prefix and then a common suffix of the long and short physical folded ordinary pairwords (true centers equal through this prefix). The long row's residual zero run is the original tracked interval; the short row has no inherited zero stock.

| t | long residual | short residual |
|---|---|---|
| 11 | 0^57 | empty |
| 12 | 1,0^56,1 | 2 |
| 13 | 2,0^56,2 | 4 |
| 14 | 5,2,0^55,2,4 | 7,6 |
| 15 | 11,4,0^55,4,9 | 15,13 |
| 16 | 2,9,0^55,9,9,9,7 | 11,8,0,8 |

This is a *positive* contact-to-rebirth: at t15 the short actual interval has adjacent raw coefficients [13,9,13] at indices48..50. The original left and right strict-high 13s impose both incoming carries1 at the intervening9. Actual F therefore outputs0 there, and its two neighboring raw13s with both incoming1 emit8 each. At t16 there is a new genuine one-cell zero interval [8,0,8] at indices48..50, displaced inward from the old contact. The physical full width has increased by two since contact t11. This zero did not come from a surviving portion of the old guard. Meanwhile the separate opposite-port9 gap near the true center persists, proving safety of each positive output; the original source is nonpalindromic from its odd outer raw coefficient15.

This finite map holds for every M≥64, by homogeneous-nine insertion at a surviving through-cut. The literal replay verifies the actual 18-clock path for two sizes and tracks the longest opposite-port9 gap: for M64 through t16/17/18 its cuts are [67,130), [67,130), [68,130), with ports01,10,01; the same positions with its inner edge increased by M−64 hold in the enlarged protected family. The selected contact and edge arithmetic are to the exterior of that gap. The exact insertion argument uses only the finite trace and two-bit carry transfer, not a calendar prescribed for an arbitrary head.

## Why this one-cell birth does not regenerate the guard

The new separator has one cell. The previous *exact* separated zero budget implies it cannot grow while it remains the same separated interval, whatever the intervening actual flags: every G costs one cell and every F costs its nonnegative edge carries. Here the next two clocks are structurally forced, with no search beyond this recontact.

The actual head at t16 is8, hence F. The patch at indices46..53 is

    [4,11,8,0,8,0,7,18].

For the new gap's left8, incoming ascending1 is forced by the preceding11; for the right8 descending input0 is forced by the following0. Both edge bits into the new zero gap are thus0. F retains exactly one separating zero and changes the edges to17 and16. Actual head at t17 must lie in {16,17}, hence G. The new edges' bits into the gap are both1; G emits 1+17%10=8 on its last left boundary and 16%10+1=7 on the first right boundary, consuming the only zero. Therefore the new guard is already gone by t18. This holds independent of the detailed remaining exterior, provided that the displayed actual local word and head8 are retained. As audited for the specified family:

    t16 head8  [4,11,8,0,8,0,7,18]
    t17 head17 [9,2,17,0,16,0,15,16]
    t18 head8  [7,12,10,8,7,7,6,13]

The t18 former gap cells now have adjacent positive coefficients8,7. True width gain since first contact is3. The actual source remains nonpalindromic at t18, but the larger guard/complete control is not regenerated. A future long guard would require another conversion meeting the inverse condition or a multi-clock contact path; no such recurrent source-linked map has been demonstrated. No chronology after t18 is needed or claimed.

## Verification and scope

ContactRebirth.lean states the signed transfer, exact G merge/zero condition, two-column inverse, and the arithmetic of the selected recontact; the full physical integer adapters above are separate paper proofs. Local strict/kernel replay pending. The checker independently runs the literal original decimal map on M64 and M71 (38 safe short rows,36 exact short clocks), with the long L64 reference only through its existing t16. It checks the true centers and width, homogeneous interval insertion, actual head flags, exact signed word comparison and forced terminal recontact. It does not scan arbitrary head/center/stock choices. No all-time Lychrel certificate or general contact impossibility follows.
