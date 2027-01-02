# Scoped literal two-digit append / same-next obstruction

This note treats only edges n -> m=100n+c, 0<=c<100, with f^t(n)=f(m), t=3 or 4, where f is original reverse-add. Arbitrary same-width same-next aliases may also be inserted. No claim for larger t, other insertion grammars or Lychrel existence.

For leading digit h and units d of n, set q=h+d. The true outside digit update for an inward high carry b is g=[q+b>=10], h'=g?1:q+b, d'=q mod10. The width increases by g. An append retains h and replaces d by the units e of c. Consequently the necessary head graph is obtained by enumerating h=1..9,d,e=0..9,t in {3,4}, all t inward bits, and the one target inward bit b: require equal final (h,d) and total source growth minus target growth=2. This is only a necessary projection, and all its cases are included.

The projected q edges are 4->1,7->1,9->1,9->2,9->10,9->3,13->10,17->8,18->10,18->9,18->11. No directed cycle. The sole undirected width-potential conflict is 18->9->10 versus 18->10.

The apparent 18->9 edge with calendar GFGF is physically impossible: after initial G the second raw sum is (q1+1) mod10+8+h1. The following F requires this sum <=9, hence it is 8 or9. That F produces second sum16,17 or18, then the next G has second sum16,17 or18 again (the old first sum18 and its inward carry1). Thus the fourth clock must G. In width >=4 the argument uses ordinary second folded raw pair; smaller widths cannot form unbounded component in any case. The allowed 18->9 calendar GFGG has target first clock G, whereas 9->10 calendar FGGG has source first clock F.

For complete width ledger, refine vertex to (q,g), where g is its actual next clock. Removing the impossible GFGF path gives edges:
4/F->1/F, 7/F->1/F, 9/G->1/F, 9/G->2/F, 9/F->10/G, 9/G->3/F, 13/G->10/G, 17/G->8/F, 18/G->10/G, 18/G->11/G, 18/G->9/G.
Every edge increases a potential by1: take potential -1 at 18/G,9/F,13/G; 0 at 9/G,10/G,11/G,4/F,7/F,17/G; 1 at 1/F,2/F,3/F,8/F. Each literal append increases actual width by2. Equal-width same-next alias preserves q and g, since output units=q mod10 and output width determines g (for F q<=9; for G q>=9). Therefore even arbitrary such aliases and reverse-oriented edges have width spread <=4 in this restricted graph. There is no unbounded component of this architecture confined to widths>=4. Any smaller widths are finitely many vertices and cannot attach infinitely many bounded-width components through finitely many fixed-size append/alias edges.

The literal append-only graph is also a forest (each longer numeral has unique deappend parent floor(m/100)), so its empty directed live set already excludes unbounded components without aliases.
