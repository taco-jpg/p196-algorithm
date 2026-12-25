# Four earlier A fifth histories

Status: complete Lean source; independent review pending; no compiler or kernel replay has run.

Assumptions are original capsB width rows=true, independent b=0/80/160, actual31.take5=[8,10,10,9,13], actual27.take5=[14,13,6,4,6]. Original widths, actual physical rows/carries 和239-to-0 remain intact.

Existing EarlyFifthHistory selects the A actual28 prefix [9,7,13,8,12]. Accepted ThirdProfile then gives precisely (a25(2),H25(3),a26(2))=(10,0,1) or(14,1,10). Accepted second coefficients are12/5.

Actual26->27 depth4 forces a26(3)=3 or12; depth5 forces a26(4)=3 or12. These are domains, with no asserted independent pair selection.

Actual25->26 depth4 plus H25(3)=0 gives (a26(3),a25(3),H25(4))=(3,1,0) or(12,5,1). The high-third case H25(3)=1 gives(3,11,0) or(12,15,1); the existing generic third14/fourth15 gate forces H25(4)=0, excluding the last alternative.

For a25(3)=1 or5, its low carry into the next coefficient is0; for a25(3)=11 it is1. KEEP THESE FORMULAS DISTINCT. Actual H25(4) equals(a25(4)+H25(5))/10. The scalar inversion gives six intermediate candidates. Generic original25[8,12,10,5] fifth<=14 excludes fifth16; generic original25[8,12,14,11] fifth>=5 excludes fifth1. Both generic bounds come from Terminal25AFifthBounds, with no phase31 premise.

The four surviving tuples(recording actual25.take5,H25(3),H25(4),H25(5),actual26.take5,H26(3),H26(4)) are:
1.([8,12,10,1,1],0,0,1,[17,5,1,3,3],0,0)
2.([8,12,10,1,6],0,0,0,[17,5,1,3,12],0,1)
3.([8,12,10,5,11],0,1,1,[17,5,1,12,3],1,0)
4.([8,12,14,11,5],1,0,1,[17,5,10,3,12],0,1)

Both actual26 carries follow from the SAME-row high-carry recurrence with the actual next carry bounded by1. The public theorem records the correlated tuples as membership in a four-element list.

Seven complete private helpers are copied byte-for-byte from0ec41c/e935. Five new scalar lemmas use symbolic modulo/carry splitting 和omega. No finite relaxed-row census, chosen inlet, six-coordinate conclusion, whole-A exclusion, ordinary196 entry, or P196 verdict is asserted.

Earlier scalar-stageabbc891a7cb2d617bb0b357e8014628ff0519754 和 six-candidate working argument72efb64ff6df9d2a40a7f9c9ca628cfbd6e7d08c remain preserved at checkpoint60. This adapter completes that saved work.
