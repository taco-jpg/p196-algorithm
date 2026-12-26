# Actual [11,14,1]: three exact nongrowing predecessors

Status: SOURCE_ONLY_NATIVE_PENDING. Pair abc384d5dc7a2051b1069f44ef29a090791cc343. This is not a proof of the decimal196 conjecture.

For a supplied canonical orbit196(k) row d of width W, assume k>=3, W>=4 and its first three folded column sums are [11,14,1]. Width4 would reflect the second and third columns, forcing14=1. Thus W>=5.

The proof uses the same canonical predecessor at every step and transports every output column through representation_next. It does not substitute a numerically matching but unrelated row.

| Supplied row | Its same predecessor | Predecessor low cuts0..3 | Predecessor reflected cuts0..3 |
| --- | --- | --- | --- |
| [11,14,1] at k | [5,17,0] at k-1 | [0,0,1,0] | [0,1,0,0] |
| [5,17,0] at k-1 | [2,18,9] at k-2 | [0,0,1,1] | [0,1,1,1] |
| [2,18,9] at k-2 | [1,9,4] at k-3 | [0,0,0,0] | [0,0,0,1] |

All three steps are nongrowing. The first excludes a growing origin using both the exact outer equation and low carry1=p0/10; the outer output cannot be11. For an outer output y in1..9, the retained growing-head equations give p0=y+9. The reflected first carry is still an arbitrary bit. Therefore the second output is at most y+9, yielding14 for y=5 and11 for y=2. These bounds exclude17 and18 without assigning that reflected bit zero.

Each nongrowing cell uses x<=18, a<=1, b<=1, a=floor((x+lo)/10), hi=floor((x+b)/10), and y+10(a+hi)=2x+lo+b. The exact scalar consequences are explicit private Lean lemmas. The first two nongrowing width identities carry W>=5 to the next predecessor extraction. k>=3 supplies the three strictly positive iteration indices; the final Global invocation is allowed at k-3=0 and needs no positive-index premise.

The accepted Global theorem on the final SAME canonical row, whose outer coefficient is1, supplies 9<=4+2. This contradiction proves only the displayed full nine-caller conditional exclusion.

Nine structural/scalar utilities are copied literally from accepted source3990 and credited in REUSE.json. The first two new-chain scalar heads reuse the source-only [11,14,0] work5eddea. The finite diagnostic evaluated608 assignments, with eight antecedent hits and no violation:456 assignments belong to six newly used cells;152 rechecked the two already source-checked heads. These two repeated checks are disclosed, carry no new mathematical credit, and will not be repeated by the peer review. The diagnostic is not Lean verification.

The potential TwoFour selector consequence z<=h additionally needs the older canonical row index>=3 and v<=1, alongside the separate [11,14,0] obstruction. This module does not export that combined selector and does not assert an occurrence, return cycle, periodic invariant, or global nonpalindromicity.
