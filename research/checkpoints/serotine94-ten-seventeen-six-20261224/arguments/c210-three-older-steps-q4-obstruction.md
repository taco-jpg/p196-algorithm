# Three older physical steps obstruct the guarded oldest-five targets

Status: complete Lean source with full6/full7/full17 audits; independent source review and native verification remain pending.

The target u has head5 and one of [5,12,10,14], [5,17,0,9], [5,17,0,14]. Assume supplied admissible words c,b,a and three SAME physical maps c -> b -> a -> u, with the original widths LC,LB,LA,LU and 5 <= LA. No array is replaced by an unrelated prefix witness.

1. The earlier fourth-column cover forces nongrowth of a -> u and a's prefix [2,16,4] or [2,18,9].
2. A source p emitting head2 has nongrowing head1 or growing head11. In the growing case its second output is a decimal residue plus (11+H1)%10, hence at most11. It cannot emit second16 or18. In the nongrowing case the exact second and third equations force respectively p prefix [1,8,2], with low1/low2/low3 and reflected1/reflected2/reflected3 all0, or [1,9,4], with only reflected3 equal1. The complete correlated port disjunction is retained.
3. No admissible source p of width at least3 emits head1, second at least8, and third at most4. Nongrowth cannot emit head1 because p0 is positive and the outer carry quotient is exact. Growth forces p0=10 and low1=1. The second emission is (p1+1)%10+H1. If H1=0, second>=8 forces p1>=7 and p1+H2<10. If H1=1, it forces p1>=16 and p1+H2<20. Consequently the SAME delayed residue (p1+H2)%10 is at least6 in both cases. The third emission includes that residue as a nonnegative summand, contradicting third<=4.
4. The supplied physical widths give LA<=LB+1 and LB<=LC+1. Thus 5<=LA supplies LB>=4 and LC>=3, so every used target index0,1,2 is valid. Transport the exact a prefix along b->a, then the exact b bounds along c->b, and apply the head1 obstruction.

This rules out these targets only with the three supplied older edges and their admissibility. The previously accepted four-edge witness u->v->w->q->r remains a valid local physical history. The theorem does not falsely exclude that witness or assert actual orbit membership. The actual196 application must construct all three older edges from canonical orbit data; that separate full6 composition is under construction.

Existing-source check: the accepted OneEightTenElevenIncoming full7 theorem requires emitted third10 or11, so it does not supply the small-third exclusion used here. Its complete source was read. FiveTwelveActualHistory concerns a different retained late history and does not have the present caller. No finite invariant, census, or accepted proof was recomputed.
