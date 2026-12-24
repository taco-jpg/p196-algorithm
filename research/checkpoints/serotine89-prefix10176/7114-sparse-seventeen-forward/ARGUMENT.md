# Same-history Q3=17 fifth-column bridge

Status: SOURCE_ONLY_UNCOMPILED. No accepted endpoint, no original196 exclusion.

The only direct import is accepted FourthChain7114, original producing commit6c8806568da1a5ccd47e4f3f9e254bdfab9dbc73/run51678482564, preserved at173a2ac325fefae5c90e3fba01ecb29dd22607ec. Its accepted proof is reused, not recompiled. Pending FifthChain7114 is not a dependency.

## Exact argument

The original physical C/D/E/F/Q rows have widths W,W,W,W+1,W+1 and clock0010, W>=5, with the specified original three-column heads. Explicit Q3=17 selects the accepted C3=D3=E3=18,F3=8 arm and forces carryF(W-3)=0. The accepted low cuts are carryE3=0,carryF3=1,carryQ3=0. Thus carryE4=1,carryF4=0,carryQ4=1.

Let Z=E4,U=F4,V=Q4,e=carryE(W-4),c=carryE(W-5),d=carryF(W-4). All cuts are actual original row cuts. Physical high/shifted/nongrowth equations give e=(Z+c)/10, U=(Z+1)%10+(18+e)%10, 0=(U+d)/10, V=U%10+(U+d)%10. The bounded binary cases e=0/1 force (Z,e,U)=(0,0,9),(9,0,8),(9,1,9). Therefore (U,V,d) is exactly one of (8,16,0),(8,17,1),(9,18,0). The original Q high equation at column4 yields carryQ(W-3)=1 because V is16,17,18 and carryQ(W-4)<=1.

The theorem returns the Q4 set, Q low/high cuts and all three linked F4/Q4/cut cases. Width W>=5 explicitly guards the column4 calls; no earlier row or independent high-cut witness is introduced. Overlapping low/high cuts remain the original carry functions.

## Related forward obligation

For peer18's separate genuine growth Q->S, Q widthL=W+1 and Q3=17, the high inlet at column3 is carryQ(L-4)=carryQ(W-3)=1. If its existing forward theorem provides S3=14, the same growth column4 equation gives S4=Q4-1 in15,16,17. Peer18 event4750 reports that accepted Compatible14 admits15/16 and excludes17. Its separate forward Q4!=18 producer is source-only. This module also returns a conditional refinement: if Q4!=18, then F4=8, E4=9, carryE(W-4)=0. Original D highout1 forces D4=14 and carryD(W-5)=0; original C highout1 forces C4=16 and carryC(W-5)=1. The original E equation forces carryE(W-5)=0. These are linked cuts of the same history. No future exclusion is assumed unconditionally, and this module does not reprove peer18's forward theorem.

## Remaining verification

Independent source/contract review, original dependency binding, actual strict compile, same-object official replay and imported full expected-type/axiom audit remain pending. The current frozen FifthChain gate is not expanded. No native invocation has been made for this source. SparseSeventeenAncestry remains a separately preserved uncompiled necessary-condition checkpoint.
