# Q1 departure: exact SAME-row transition

Status: SOURCE_ONLY_UNCOMPILED.

## Selected result

The generic theorem keeps all 24 original arguments; the supplied-history theorem keeps all 17 original arguments. Each returns the whole uniform parent first. The added refinement is universal over the supplied departure count, so it applies to the original minimal count 和 exit without choosing replacements.

Let d=i+2*count. The last supplied middle is at d-1. Its original bits are m,n; M=carry u(W-d), N=carry v(W-d) name the actual reflected inlets. Previous Q8 gives M=(m+n)%2,N=n. Previous Q17 gives M=m,N+n=1. The complete original middle 和 both correlations are retained.

## Current Q1 cell

The preceding Q8 mode gives Q ordinary/reflected-outer inlets0/0; preceding Q17 gives1/1. Current q=1 forces ordinary Q outlet0 和 reflected current0. Its shifted equation gives h=9 in either mode. The SAME H→P 和 P→G nongrowing cells have inlets0/1, hence p=g=9 和 H/P outgoing pairs0/1.

The U/V true inputs are (0,M) 和 (1,N). The V equation is:
1+10*(alphaV+N)=2*v+1+betaV_next.
Parity 和 betaV_next≤1 give betaV_next=0. The two quotient equations force alphaV=N 和 v=10*N. The U equation is:
10*N+10*(alphaU+M)=2*u+betaU_next.
Parity gives betaU_next=0; its identical quotient equations force alphaU=M, hence u=10*M+5*N.

Both reflected U/V next cuts are zero. TenCarryPhaseAt requires reflected V next cut1, so Q1 cannot be substituted into the Q10 invariant.

## Following cell

The SAME shifted growing cell at d+1 has previous coefficient1 和 ordinary/reflected-outer inlets0/0. Literal reused growth_after_one gives h≤11. Literal reused hp_small_high, with the true H/P inlets0/1, forces h=p=g=9. The growing equation gives q=8 with Q ports0/0, or q=17 with Q ports1/1.

U/V inputs are now (M,0) 和 (N,0). A V ordinary outlet1 would force v=9,N=1,reflected-next0, hence q=9, contradicting q∈{8,17}. Thus V ordinary outlet0 和 v≤8. A U ordinary outlet1 would force u=9,M=1,reflected-next0, hence v≥9. Therefore both ordinary U/V outlets are0.

The remaining exact equations yield:
- q=8: v+N=4; u+(M+N+1)/2=2; reflected U next=(M+N)%2; reflected V next=N.
- q=17: v=8; u+M=4; reflected U next=M; reflected V next+N=1.

All letters denote SAME physical entries/cuts. The true Q outgoing carries remain correlated with these alternatives. No independent bits or new words are selected.

## Full guard, room 和 SAME exit

Before column d, d≤j<W supplies d<W. The full SourceGuard 和 preceding NineBandAt give NineBandAt or NineLowExit through existing nine_band_step. Derived g(d)=9 excludes its low arm. Existing nine_coupled_at 和 growing_nine_at then attach the complete H/P/Q data.

The SAME supplied exit gives g(j)≤4. Current g(d)=9 forces d<j, hence d+1<W before any following map. At d+1, the same full-guard argument gives actual NineBandAt, FlatNineAt 和 GrowingCoupledNineAt. Its g(d+1)=9 excludes j=d+1, hence d+2≤j.

The supplied-history endpoint derives j<W from retained j≤W/2 和 original8<L,W=L+1. No new width, age, canonical, history or endpoint premise enters. All earlier before states 和 older rows in the literal EightSeventeenOlderData/uniform parent contract remain intact. This raw17-input contract has no FirstGReturn or PostReturn argument; any ambient Original9 PostReturn record lies outside this raw theorem.

## Remaining boundary

This is a two-position SAME-departure restriction, not a whole-arm exclusion. The following state is not the old middle: its V ordinary outlet is0 rather than1 和 its U/V values satisfy the lower relation above. A further transition needs these true ports. No later return, realization, extra ancestor or Q9 result is claimed.

## Verification limits

Eight private declarations are copied literally with matching Cell/GCell definitions. The three new scalar helpers use quotient equations, actual bit bounds 和 symbolic linear arithmetic. No finite enumeration, classifier generation, host or Lean invocation occurred. Full public/imported audits await real Lean gates. Cloud checks establish text/API/body/input joins 和 whole-read custody only.
