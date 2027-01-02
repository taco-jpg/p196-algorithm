# Arbitrarily deep flat nine-shell repair with physical FG replenishment

2027-01-02 Pacific. Paper theorem, literal integer regression, uncompiled local Lean draft. Not an all-time existence proof. Read opp9-stack-head-budget-20261231/README.md and recovery.py, subsequent Opp9 commits, the GFFG and multilayer signed-defect results. This is a distinct algebraic shell construction, not generic cap enumeration or native local stack learning.

## Four-layer carry cycle for a flat repair

Use actual folded raw coefficients in exterior-to-center order. Consider one reflected layer (a,b) of a suffix, with a the left endpoint and b the right. From the inner side the incoming bits are (h0,l0) (descending at a, ascending at b); required inward output bits are (lo,ho) (ascending at a, descending at b). For outer incoming bits (l,h), exact normalization requires
    floor((a+l)/10)=lo, floor((b+h)/10)=ho.
The next outward state is (floor((a+h0)/10),floor((b+l0)/10),l,h). A flat emits reflected coefficients
    a'=(a+l)%10+(a+h0)%10,
    b'=(b+l0)%10+(b+h)%10.
These are the original folded transducer's flat emissions, merely grouped by reflected layer.

The following exact inner-to-outer cycle has nonzero defects at EVERY layer, yet emits (9,9) at every layer:

    inner state   (a,b)   outer incoming (l,h)   outer state
    (0,1,1,0)     (9,4)   (1,0)                 (0,0,1,0)
    (0,0,1,0)     (9,4)   (1,1)                 (0,0,1,1)
    (0,0,1,1)     (9,14)  (1,1)                 (0,1,1,1)
    (0,1,1,1)     (9,14)  (1,0)                 (0,1,1,0)

Direct substitution proves each row. The states match exactly, so any number of complete four-layer cycles can be composed. The first one or two rows can then close against the actual exterior and center. In particular the earlier restriction excluding immediate F repair for strict endpoints does NOT extend to endpoints equal to nine. The defects -5,-5,+5,+5 are erased without changing the suffix cut.

## Physical family with arbitrarily many defect layers and one added protected column

Let W be ANY finite anti-reflected word (possibly empty), each coefficient 0..18. Choose integers k>=0 and m in {1,2}; put j=4k+m. Define an odd-width source folded word and true raw center by
    P=[8,13]
    U=9^j ++ [2] ++ W ++ [16] ++ [4,4,14,14]^k ++ 4^m
    c=6 if m=1, 16 if m=2.
Realize the word with high digit min(9,q), low digit q-high, followed by true middle digit c/2 and the reversed low digits. This is a positive finite nonpalindrome (first digit 8, last digit 0). The j reflected shell layers are read inner-to-outer in the exact order of the cycle above.

At the inner core [2] W [16], ascending inlet is 1 and descending inlet is 0. Since reflected raw sums are 18, complementary input bits normalize to complementary output digits and complementary outgoing bits: for x+y=18 and alpha+beta=1, (x+alpha)+(y+beta)=19. The strict endpoints reset the outward bits to (0,1). Thus the core emits another anti-reflected word V, beginning with 5 or 6 and ending with 13 or 12. It provides the cycle's initial state (0,1,1,0). Induction over k cycles then the m terminal rows gives exactly the displayed carries throughout the shell. The final right coefficient 4 resets the ascending center inlet to 0. The true center c emits 6 in both cases and supplies descending bit 0 for m=1, 1 for m=2, precisely the required outer input h. The exterior coefficient 13 supplies l=1, and the first 9 in the shell supplies descending output 0. Hence exterior head 8 has no overflow, emits outer digits 8 and 9, and the true physical clock is F. Its complete output is
    P'=[17,6], U'=9^j ++ V ++ 9^j, c'=12.
This repairs all j defects at once with unchanged protected width.

For the following genuine G, ascending carry through [17,6] into U' is 0. The first strict core coefficient 5 or 6 forces the left run of nines to transmit descending bit 0; the last strict core coefficient 12 or 13 forces the right run to transmit ascending bit 1. True raw center 12 therefore emits D=3 with descending carry 1. The descending digit p of exterior coefficient 6 is 6. The anti-reflected U' has complementary normalization ports, so writing A_i and B_i for ascending and descending emitted digits yields A_i+B_(w-1-i)=9 for every i, where w=|U'|.

Head 17 forces overflow, hence G. With no change in the exterior cut, the odd-to-even output suffix is
    [p+A_0, A_1+B_0, ..., A_(w-1)+B_(w-2), D+B_(w-1)].
All interior reflected pairs sum to 18 by the complementary digit identity. The outermost pair sums to p+D+A_0+B_(w-1)=6+3+9=18. In fact first and last are 15 and 3. The actual new exterior is [8,14], the width is even, and protected suffix length is w+1, one GREATER than in the defective source. Growth output is nonpalindromic because least-significant digit 7 differs from new leading digit 1. The preceding F output was also nonpalindromic as shown above.

Thus an arbitrary number 4k+1 or 4k+2 of genuinely nonzero defect layers admit an exact autonomous FG repair/replenishment, with no finite buffer assumption, arbitrary anti payload, original decimal reversal, actual center, and every displayed clock safe. This is a constructive family identity, not an autonomous recurring shell source. It differs from the previous multilayer G repair, which consumes one column, and from GFFG, which only conserves width.

## Verification and blockers

Executed direct decimal regression for 38,960 instances: all anti half-words of lengths 0..3 with optional central 9 and both m values at k=0, plus 5,000 deterministic longer random half-words with both m values and k chosen from 1..30. 77,920 literal transitions and 116,880 safe rows passed, full folded word and true center agree. Example k=1,m=1,W empty:
    89999992944994305500700000040
    -> 93999993645544655445630000038
    -> 176999997300000300000269999977
Lean/lake absent in this runtime; FlatShell.lean is an uncompiled local arithmetic draft, not an original-orbit theorem. Serotine AGENT_LIMIT. No Work/Codex. The actual output has head 8, exterior [8,14], even width and strict suffix ends (15,3), not the odd input with defects. A recurring nonlinear injector that regenerates the four-layer shell with genuine head and center remains missing. No all-time nonpalindromicity or existence result.
