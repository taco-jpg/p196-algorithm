# Third B arm: width is at least nine

Status: independent full source/math/API/metadata review PASS; compilation, official replay and endpoint axiom audit pending.

## Public statement

Assume original capsB width rows=true, independent b=0/80/160, Q31.take5=[8,10,10,9,13], Q27.take5=[14,13,6,8,11], and Q25.take5=[8,12,10,7,12], where Qs=rows[b+s]. The sole endpoint concludes9<=width.

The existing source-reviewed e436 width8 theorem is reused without reproof. Thus it suffices to rule out width8. The proof does not introduce a width premise, choose H26(6), or exclude the whole B arm.

## Same-row boundary identities

Under width8, accepted scalar-tail and full physical edge data give, for every relevant original row,
Qs[7]=scalar(b+s),
Hs(8)=scalarCarry(b+s),
Hs(7)=(scalar(b+s)+scalarCarry(b+s))/10.

The last identity is the actual high-carry recurrence at index7. The original caps width is preserved; only the returned scalar-tail and boundary equalities are rewritten by width=8.

The existing sixth-history theorem supplies H25(6)=0. Existing 2fb original history supplies H29(5)=0, so its actual recurrence gives Q29[5]<=9 without selecting H29(6) or using the row29 scalar tail.

The new ba007 paired seventh-history theorem supplies actual Q23 seventh10 and pairs Q24 seventh1/H23(7)=0 with Q25 sixth7, or Q24 seventh2/H23(7)=1 with Q25 sixth8. That direct dependency now has full independent review184013 and final descriptor d3789c34b6fa868cf39325bf7d420a1fe4c9fdda; the original pending descriptor is preserved.

## Offset0

The original23 tail4 and boundary0 force H23(7)=0, selecting Q24.take7=[14,3,18,1,6,6,1]. Original24 tail8 and boundary0 give Q24.take8=[14,3,18,1,6,6,1,8]. Its same moving depth8 crop emits Q25[6]=9.

Original25 tail16 and boundary1 give H25(7)=1. The actual source25 recurrence now gives H25(6)=(9+1)/10=1, contradicting the previously derived actual H25(6)=0.

## Offsets80 and160

The original23 tails16/10 and corresponding boundary1 force H23(7)=1. The seventh-history theorem selects Q25 sixth8 and Q24 seventh2. The same previously derived sixth profile then fixes
Q25.take6=[8,12,10,7,12,8],
Q26.take6=[17,5,1,16,4,17],
Q27.take6=[14,13,6,8,11,12],
Q28.take6=[9,7,13,17,3,6].

Let vs=Qs[6]. Applying actual24 depth8 and the original scalar tails gives these two paired scalar histories:

| Original offset | Q24[7] | H24(8) | v25 | H25(7) | H26(7) | H27(7) |
|---|---:|---:|---:|---:|---:|---:|
|80|14|1|7|1|0|0|
|160|2|0|4|0|0|1|

Every carry in this table comes from its own original row boundary identity. The proof does not assert a value of H26(6).

The same actual source25/26/27 depth7 edges and moving28 depth7 crop satisfy
v26=v25%10+(v25+H25(7))%10,
v27=(v26+1)%10+(17+(v26+H26(7))/10)%10,
v28=(v27+1)%10+(v27+H27(7))%10,
Q29[5]=v28%10+(6+(v28+H28(7))/10)%10.

For offset80 these give v26=15,v27=14,v28=9, hence Q29[5]=15 or16. For offset160 they give v26=8,v27=16,v28=14, hence Q29[5]=11. The actual H28(7) remains arbitrary within its original bound0/1; no row28 tail selection is needed. Both outcomes contradict Q29[5]<=9 from actual H29(5)=0.

All three independent offsets are therefore inconsistent with width8. Together with the existing width8 lower bound, this proves width>=9.

## Provenance and exact scope

Seven complete structural helpers are copied byte-identically from ba007 and identified in HELPER_IDENTITY.json. One new bounded scalar lemma handles the two high-offset seventh chains. The new public adapter preserves the original same-row boundaries and the width8 proof pattern credited to e436.

The eight direct imports are exactly pinned in MANIFEST.json. Four physical/scalar foundations are accepted. All four direct research prerequisites have independent source review. The newly bound ba007 review is184013; none of these dependencies gains native acceptance through this metadata update. None is promoted to canonical acceptance by this source package.

All source and supporting files are immutable Git blobs with byte/SHA256 readbacks. No native compiler, proof evaluator, solver, census, replay, endpoint audit, archive, cache, ledger or ref operation is performed. No ordinary196 entry or P196 decision is claimed.
