# Actual two-eight high-third incoming

Status: complete Lean source draft, uncompiled; distinct review pending.

For an actual196 canonical row with first four columns [2,8,15+2a,1+5a+2b], bit parameters a,b and W>=5, the proposed theorem retains the same two earlier canonical rows and forces W>=8.

The immediate predecessor cannot grow. A growing predecessor would start11,6+9u. Its third-column equation forces a=0, third9+9v, low carryv, and u<=v,w<=v. At v=0 the reflected fourth contribution is9; at v=1 it is8+w. Both contradict the required fourth output1+2b<=3. The nongrowing predecessor is therefore [1,4,7+a,10+3a+b], with low carries[0,0,0,0,1] and reflected[0,0,0,1,1-a]. At width8 the overlapping fourth carry forcesa=0.

That same head1 row must have a growing predecessor, using the already accepted Foundation no-overflow outer>=2 lemma. Its complete prefix is [10,3+9u,4+a+9v,6+2a+b+9w], low carries[0,1,u,v,w] and reflected[1,u,v,w,t]. Symmetry excludes widths4,5,6, so its widthL>=7 and L+1=W. At L7, center parity givesb=w and the shared carry gives t=v; at L8, t=w. When a=b=1 and w=0, the exact low/high quotient constraints forcev=t=0.

No local word is promoted to an actual orbit witness: both predecessors are obtained from the current canonical actual196 row, and the public result retains both exact clocks and full pointwise next-column joins.

## Failed draft preserved

The initial growing-third draft incorrectly used8 where15-6 gives9. Its first new finite diagnostic found five counterexamples. The initial Lean text, diagnostic program and complete result are retained under failed/. The consequent head11 branch and its further speculative chain are retired; they are not claims of the current source. Only the two changed scalar assertions were rerun, with456 assignments and zero counterexamples. Three separately new one-four scalar assertions had988 assignments and zero counterexamples. These diagnostics are not Lean or kernel acceptance.

## Existing work boundary

The source is the standalone continuation of the exact NG exit supplied by f7cee212190ab759f1cacf4411a7ac938607b20b. V1's held Task47 instead concerns [2,8,10+2a,6+5a+2b] and cannot supply this family. Issue505's current tail was checked after normal API quota recovery; no matching new claim appeared. All12 common helpers are literal from the previously accepted Task42 source; no accepted proof or old scalar suite is rerun. The only direct import is the accepted Foundation. The whole original low history still needs a separate same-witness attachment.
