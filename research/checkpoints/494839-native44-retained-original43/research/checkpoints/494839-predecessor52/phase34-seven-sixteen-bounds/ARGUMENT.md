# Same32/33 proof of the two actual34 bounds

The complete source is the sibling `Terminal34SevenSixteenBounds.lean.txt`. One module, one project 和 two endpoints; independent source review passed; canonical verification pending. Current31 和 frozen43 remain unchanged.

Every projected inlet is the high carry of the SAME original source row. Accepted WidthSix supplies the depth5 moving32 projection 和 depth4 stationary33 projection. Original rows 和 scalar inlets remain independent at b=0/80/160.

## Prefix [1,7,13]

The clock0 original33 head10 has lower inlet1. Its head output1 forces the next high quotient0; second7 then forces source second3 和 high carry at depth2 equal0. Third13 forces source third6 和 actual H33(3)=1.

On the SAME moving32 edge, target33 prefix[10,3,6] forces source32 second1/10, third2/11 和 fourth4/13. The next output, actual33 fourth v, is a low digit at most9 plus the high digit of fourth32 at most5. Thus v<=14.

The SAME33 depth4 edge has actual quotient (v+c)/10=1, with c=H33(4). If v=9, then c=1 和 fourth34=9. Otherwise v>=10, 和 fourth34=(v-10)+(v+c-10)<=9. The initially proposed upper11 is therefore strengthened to9.

## Prefix [1,16,4]

The same head equation fixes the source33 high quotient0. Second16 then forces source second7 和 high carry at depth2 equal1. Third4 forces source third12 和 actual H33(3)=0; the coefficient9/inlet1 wrap outputs9, so it cannot supply this third4.

On the SAME moving32 edge, target33 prefix[10,7,12] forces source32 second1/10, third6/15 和 fourth6/15. Their high digit contribution to actual33 fourth v is at least5, so v>=5.

The SAME33 depth4 edge has (v+c)/10=0, hence v+c<10. If v=9, then c=0 和 fourth34=9. Otherwise v<=8, 和 fourth34=(v+1)+(v+c)>=11. Thus the coefficient9 wrap remains explicitly retained; fourth10 is excluded.

## Scope 和 provenance

The first bound removes fourth15/17 under[1,7,13]. The second removes fourth6/8 under[1,16,4]. Neither claims a whole remaining D/B/C exclusion. Seven structural helpers are exact attributed copies from8c206 和8cea; those pending sources are not imported. New proofs use bounded actual quotient bits 和 explicit modulo identities, without enumeration, solver, constructor, compiler, replay, cache, ledger or ref operations.
