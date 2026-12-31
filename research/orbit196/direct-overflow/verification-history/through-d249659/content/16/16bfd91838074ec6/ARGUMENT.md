# Exact coupled fifths of the low16840 actual history

Status: SOURCE_ONLY_UNCOMPILED. Full source6248280 and its two pending parents have not entered Lean. This is an all-width restriction, not a whole16840 exclusion or an occurrence claim.

Retain the SAME actual rows D=[16,8,4,0], C=[8,4,2,0], B=[4,2,1,0], A=[2,1,0,10], U=[1,0,10,4], V=[10,9,0,4], W=[9,9,10,3+9b]. The existing shared-fifth parent retains every full map and gives5<=V4<=9, U4=(V4 mod10)+4+f, f=floor((V4+g)/10), W4=V4−3+9h and W low5=h. Both b,h are binary and retained.

The outgoing NG cut4 values are U:(low0,far1), A:(low1,far0), B:(low0,far0), C:(low0,far0). Apply the already accepted ng_cell theorem at column4 to U→A, A→B and B→C. C far4=0 gives C4<=9 by the same reflected carry recurrence.

For U4=9 the first cell forces A4=9, the second B4=9, and the third C4=18, a contradiction. For U4>=11, the surviving first/second cell branches either already violate the next far0 carry or force C4>=10. Together with5<=V4<=9 and the V reverse quotient, the three exact cells therefore force V4=6,U4=10,f=0. The scalar Lean lemma proves these equations directly with omega; the independent-width issue is handled only by the actual consumer.

The actual consumer unpacks the original four NG links from the entire retained parent. Its U witness and the shared-fifth U witness are canonical representations of the SAME orbit196(t−4), at the SAME width. Accepted SevenColumnKernel.PalindromeBridge.canonical_unique supplies equality of the two digits forming column4; no independently chosen local profile is identified by assumption.

The full conclusion keeps LowBranchFifthsAt unchanged and keeps its entire three-row existential body, with the exact values and prefixes appended:
U prefix5=[1,0,10,4,10];
V prefix5=[10,9,0,4,6];
W prefix5=[9,9,10,3+9b,3+9h].
Both b/h arms remain. No claim is made about older predecessor existence beyond the retained actual history.

The finite scalar program checks all four local NG fifth equations and retains30 profiles, all with V4=6,U4=10,f=0. That sanity check is not a physical lift, actual orbit certificate or Lean acceptance. The small scalar-only draft b918fff6 in Root133 remains preserved; this successor supplies the previously absent actual attachment and full two-theorem/predicate audit.
