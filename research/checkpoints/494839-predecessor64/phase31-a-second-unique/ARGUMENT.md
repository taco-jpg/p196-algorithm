# A2 unique earlier seventh-prefix history

Status: complete Lean source; independent full-source review, compilation, canonical replay 和 endpoint axiom audit pending.

## Original hypotheses 和 exact result

Keep original capsB width rows=true, independent b in {0,80,160}, actual31 prefix [8,10,10,9,13], actual27 prefix [14,13,6,4,6], 和 actual25 prefix [8,12,10,1,6]. No added width, inlet, guessed carry, or new periodicity premise.

The endpoint yields actual23.take7=[16,11,8,10,9,12,9], H23(6)=H23(7)=1; actual24.take7=[14,3,18,1,0,6,0]; actual25 sixth6/H25(6)=1; actual26 sixth13/H26(5)=1; actual27 sixth7/H27(6)=1; actual28 sixth15 和 actual29 fifth9. H26(6) remains unspecified.

The reviewed ALowSixth endpoint supplies width>=7 和 two paired forward histories with actual25 sixth5 or6. This module resolves that disjunction using the earlier original22–24 rows.

## Actual22 argument

Terminal25TenOneEarlier supplies either the low earlier header
actual23[16,11,8,10,9], H23(5)=1, actual24[14,3,18,1,0], sixth24=6/15;
or the high header
actual23[16,11,8,15,9], H23(5)=0, actual24[14,3,18,10,9], sixth24=15.

In the low header, actual22 third/fourth/fifth lie in q=6/15, r=4/13, s=5/14. All four q/r products remain. The next high summand is at most6, so actual23 sixth<=15. Original23 then gives either sixth23=12/H23(6)=1 with sixth24=6, or sixth23=17/H23(6)=0 with sixth24=15. The latter violates the bound.

For the high header, the original22 depth5 projection retains:
(q=6,r=9,s=0), or (r=18 and (s=0 or (s=9,H22(5)=1))).
The global q=6/15 domain remains. In the r9 arm only H22(4)=(s+H22(5))/10 is forced0; H22(5) remains0/1. An informal check initially named the wrong carry index. The author 和 reviewer corrected it before source completion; no full-source verdict had been issued.

Original23 forces sixth23=7/H23(6)=0. The actual22 depth6 equation, with the SAME recurrence H22(5)=(sixth22+H22(6))/10, forces sixth22=7/16. The next actual22 equation forces seventh23>=6. Actual H23(6)=0 和 the original23 next equation imply seventh24>=12. But original24, its sixth15, 和 sixth25=5/6 force seventh24=0/9. This excludes the high header.

## Surviving original rows

With sixth24=6, the original moving depth7 edge forces sixth25=6 和 seventh24=0. The SAME original23 edge, with sixth23=12/H23(6)=1, forces seventh23=9/H23(7)=1. The reviewed forward disjunction then selects its sixth25=6 arm.

No stationary-nine theorem is applied at odd phase23. All recurrences use the same original rows. No external carry or inlet is selected. The source has eight exact structural helper copies, twelve new scalar lemmas, three new original-row adapters, 和 one public endpoint. Seven direct imports comprise five accepted foundations plus two independently reviewed but uncompiled sources.

Earlier argument9a78 和 scalar stage7f089 remain historical. This source replaces the incomplete adapter stage. No compiler, official checker, solver, census, archive acquisition, live-cache mutation, or live-ledger mutation was performed for this packet. P196 remains undecided; ordinary196 entry remains unproved.
