# Task47: actual [2,8,10+2a,6+5a+2b] incoming alternatives

Status: SOURCE_ONLY_UNCOMPILED. Independent whole-module review and native Lean compilation remain pending. The source contains one complete public theorem and no admitted obligations.

## Actual-history scope
For canonical digits d of orbit196(k), W≥5, and a,b≤1, the target exterior [2,8,10+2a,6+5a+2b] admits the following necessary alternatives for one SAME canonical predecessor p at k−1. The source retains admissibility, exact nextWidth, every column join, and the strict clock decrease. It asserts no orbit occurrence.

| Width branch | Predecessor exterior | Low carries 0..4 | High carries L..L−4 | Width conditions |
| --- | --- | --- | --- | --- |
| Nongrowing | [1,4,5+a,3+2a+b] | [0,0,0,0,0] | [0,0,0,0,a] | L=W≥7; L=7 implies a=0,b=1 |
| Growing | [11,6+9u,4+2a+9v,2+3a+2b+9w] | [0,1,u,v,w] | [1,u,v,w,t] | L+1=W; L≥6; L=6 implies a=0,b=1,v=w,t=u; L=7 implies w=a,t=v |

All u,v,w,t are bounded bits. Both alternatives remain in the full public statement. Neither is claimed sufficient for actual occurrence.

## New proof content
The nongrowing branch applies the existing zero/zero paired-cell lemma to the first three cells and resolves the fourth bounded cell. Width four fails reflected equality; width five fails central parity; width six fails a carry overlap. At width seven, the same carry at index L−4=3 forces a=0 and central parity forces b=1.

The growing branch derives head11 and low carry1, then derives the three successive cells with their reflected quotient equations. Writing D=2+3a+2b, the fourth cell has D between2 and7. Its remainder is D+v−w, between1 and8, so the possible x=9 quotient wrap cannot occur. Both quotients equal w and x=D+9w. No terminal t bit is discarded.

For growing source widths four and five, reflected equalities contradict the exterior equations. At width six, reflection gives a=0,b=1,v=w, while L−4=2 gives t=u. At width seven, central parity gives w=a and L−4=3 gives t=v.

## Reuse and coordination
The twelve utility declarations are literal donor034e blocks. Only Foundation and PrefixObstruction are Lean imports; both are retained accepted providers. Task46 is the preceding research interface and supplies this target on its SAME canonical predecessor. This module has no Task46 import and does not silently attach its theorem to a reconstructed local row.

Current named code/issue searches found no dedicated TwoEightTenTwelveIncoming API in their inspected scope; Issue505 comment8131026108 records ownership. Native117 owns Task46's independent review and provided only a bounded algebra consultation for the new fourth scalar here. No previous scalar diagnostic, native stage, original object, or accepted proof was replayed.

## Remaining obligations
Actual compilation and independent source/API review are pending. There are no known Lean diagnostics because no Lean execution was performed. Both mathematical branches remain open beyond this necessary one-step classification; no global P196 claim or return contradiction is asserted.
