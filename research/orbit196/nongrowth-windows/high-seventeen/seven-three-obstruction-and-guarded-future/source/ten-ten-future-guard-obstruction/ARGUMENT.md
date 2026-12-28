# Two tens contradict the current guard

Status: SOURCE_ONLY_UNCOMPILED. Author checks do not establish native Lean acceptance.

The Foundation-only module TenTenFutureGuardObstruction has one full32 endpoint, ten_ten_current_guard_impossible. The complete public guard is the literal DoubleLowGuard formula at s i, with arbitrary Nat inlets x and y. No Double module, following S guard, or admissibility of S is needed.

The domain contains admissible D/U/R/Q of the SAME width L, strict 0<i and i+1<L, three nongrowing clocks and a growing Q clock. Four current maps and the next D->U and U->R maps are explicit. Current lower carries are0011, current reflected D/U/R carries100, both D_i and D_(i+1) equal10, and Q_(i-1)=17 with previous reflected carry1.

D_i=10 forces next lowD1. D_(i+1)=10 and its actual reflected equation force reflectedD_(i+1)=1. The current D map therefore gives U_i=1. The following D map retains the free actual reflected-after D bit and gives U_(i+1)=1+backD_(i+2)<=2. Its small value forces reflectedU_(i+1)=0, so the current U map gives R_i=2.

The next U map gives R_(i+1)<=5. Its reflected equation forces reflectedR_(i+1)=0, so the current R map gives Q_i=5. The actual Q low and reflected equations give next lowQ0/current backQ0. The growing Q equation with previous17/back1 now gives S_i+10=23 and S_i=13. Since13%5=3, none of the four current guard residue branches can hold, independently of x and y.

Every following after-bit remains an actual carry term. No future Q/S map, next S guard, or extra after-bit value is assumed. The single explicit index equality i+1+1=i+2 normalizes all following constraints before scalar applications; there is no broad public omega step beyond the two elementary index facts.

Four physical helpers are literal copies from baebf67fd1ffeb4af679109341523654e4fd6817. Seven new scalar contracts are checked over complete source-derived domains. All finite upper bounds have exact nonnegative linear-combination certificates over the source premises, including integer rounding. The guard certificate is an all-inlet residue contradiction. The checker validates28 full calls,20 projections, complete full32 source/audit types and source1/audit1 queries. No old graph, census, producer, native run or actual24 edit occurred.

All code and full inputs were genuinely created before the two respective construction/checker executions. New Git GET readbacks remain explicitly pending under the shared403 limit; every dependency body was previously whole-read.
