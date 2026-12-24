# Researcher93: complete ancestry of the surviving (10,8,10) prefix

**Status: 42 endpoints accepted in Lean 4.19: 34 ancestry/bound endpoints 和 8 fixed-control endpoints. P196 remains unresolved.**

The ten accepted source files remain in `sources/*.lean.txt`, excluded from the active main build. Their strict compilation, official same-object kernel replay, 和 imported intended-type/axiom audits passed. Exact sources, objects, commands, successful logs, earlier failures, 和 dependency provenance are preserved remotely. Canonical main integration remains separately owned.

Latest original evidence: [78113e6f](https://github.com/taco-jpg/p196-algorithm/commit/78113e6f8c552d45206cb8e646fa6883eb804d3e), actual Incoming99017 inverse1 run51675607472. Every earlier original result remains preserved.

## Mathematical result

Let `orbit n t` be the ordinary decimal reverse-and-add orbit of a positive seed. Suppose its paired-column word at time `t >= 4` begins `(10,8,10)`. The immediately preceding three edges have growth indicators `0,1,1`. Their four physical widths are exactly `L,L,L+1,L+2`. The complete actual words, reflected carries, 和 canonical expansions remain on the same history.

The earliest paired word begins `9,9`; its carry at `L-2` is zero. Its third coefficient has exactly these correlated alternatives:

| Earliest width | Earliest third coefficient | Carry at L-3 | Successor third coefficient |
| --- | --- | --- | --- |
| L >= 7 | 0 | 1 | 1 |
| L >= 6 | 5 | 0 | 10 |

The intermediate prefixes are `(18,18,1 or 10)` then `(9,18,10)` then `(10,8,10)`. These are necessary ancestry restrictions, not a theorem that this prefix never occurs.

## Accepted modules

All names below have prefix `P196.Actual196NongrowthAdjacency.`.

| Module | Accepted endpoints | Verification evidence |
| --- | ---: | --- |
| TenEightTenAncestry | 7 | Compile/replay run51662153501; corrected imported audit run51662925138 |
| TenEightTenGrowth | 5 | Run51663481521, first three stages pass |
| TenEightTenThirdAncestry | 5 | Run51663960879, whole job success |
| TenEightTenFirstHitControl | 4 | Run51665790594, whole job success |
| TenEightTenFourthBound | 3 | Run51667098495, whole job success |
| TenEightTenFutureFourth | 2 | Run51669924100, whole job success |
| OuterFiveAncestry | 7 | Run51673404251, all three strict stages passed |
| TenEightTenFourthAncestry | 4 | Run51674105953, all three strict stages passed |
| FullNineNineZeroSeventeenControl | 4 | Run51674673377, all three strict stages passed; no axioms |
| IncomingNineNineZeroSeventeen | 1 | Run51675607472, all three strict stages passed |

The exact names, source hashes, object hashes, byte counts, 和 original evidence commits are in [status.json](status.json). Third-module details are in [third-ancestry-status.json](third-ancestry-status.json). Every endpoint uses only the standard permitted axioms. No accepted dependency was rebuilt or replayed.

### Nongrowth obstruction

A nongrowth predecessor of `(10,8,10)` starts `(5,4,5)`. Every predecessor of that word is nongrowing 和 starts `(2,12,2)`. Every predecessor of that word is nongrowing 和 starts `(1,6,1)`. Researcher10's already accepted `IncomingPredecessorPrefix.output_outer_one_next_bound` excludes the last prefix for an actual successor. Thus at actual time at least4, the incoming edge into `(10,8,10)` must grow.

The complete short-width cases remain included. The arithmetic sequence `130 -> 161 -> 322 -> 545` explains why the time threshold must not be silently lowered; it is not used as new proof evidence.

### Two growths

Growth into `(10,8,10)` forces source width at least5 和 prefix `(9,18,1 or 10)`. An actual predecessor of that source invokes researcher8's accepted `incoming_nine_eighteen`: the preceding edge also grows, its source starts `18,18`, the intermediate third is10, 和 its own third is1 or10.

### Third correlated edge

Researcher8's accepted `incoming_eighteen_pair` supplies the preceding nongrowth edge 和 first two coefficients9,9. The exact third-column equation yields the two alternatives above. Finite symmetry 和 parity exclude the small widths. Canonical 和 numeric adapters retain all four actual words 和 exact widths.

## Original proof receipts

- Core compile/replay: [b16ee511](https://github.com/taco-jpg/p196-algorithm/commit/b16ee511e60dc25279dbf98ef7a023dbfb436089). The original imported-audit failure remains visible.
- Core corrected audit: [f3617bcf](https://github.com/taco-jpg/p196-algorithm/commit/f3617bcf9e1d02e1fe383e85ebc45aa0fcee35ef). Earlier core compilation/replay was reused. The later Growth scalar failure remains visible.
- Growth acceptance: [c5c68782](https://github.com/taco-jpg/p196-algorithm/commit/c5c68782bb6c6887eba404189c0f05a9ac4007e2). Its three stages passed; the later Third `by_contra` failure remains visible.
- Third acceptance: [8f043050](https://github.com/taco-jpg/p196-algorithm/commit/8f043050f1f954b3d049b0363a12082e3cc6f07e). Only Third was newly compiled, replayed, 和 audited; all prior12 endpoints were restored as accepted imports.

Each repair preserves its failed transcript 和 changes only the exact failed proof or audit. No failed whole job has been relabelled successful.

## Remaining direct proof obligation

For the original k=3 first-hit frontier, its `(10,8,10)` candidate plus these ancestry facts gives clock `111000` ending at the palindrome, or `0111000` with the additional preceding edge. Whether the remaining full correlated word can be excluded requires additional mathematical work.

R13's `actual_six_step_impossible` has a final complete `B_m11` **prepalindrome** word, a centre-zero condition, specific widths, 和 another growing palindrome edge. Its palindrome wrapper has clock `1110001`. Those hypotheses are absent from the present branch. Reindexing is invalid.

`TripleSupport` requires carry0 on its own initial row. The literal `Incoming1000` row has carry1. Shifting forward changes the prefix into `1,9,9` 和 invalidates its nonnine premises.

Researcher93 continues this exact shared-history obstruction. Other incoming alternatives remain with their existing owners; the general two-head growth extension is researcher10's scope. No whole-orbit theorem or conjecture verdict is claimed.

## Verified obstruction to the proposed local exclusion

The fixed seed49935900350 reaches its first palindrome79993666639997 at time8, with clock00111000. Its time4 row has prefix10810 和 its complete time5 paired word is[1,9,9,9,15,15,15,15,15,15,9,9,9,1]. Every displayed state is nonzero modulo3 和9. Four endpoints in TenEightTenFirstHitControl passed actual run51665790594; complete original evidence is [bbf2b5fe](https://github.com/taco-jpg/p196-algorithm/commit/bbf2b5fecc870a922eaf0a12e64f16d829fcf2d7). Exact identity/receipt fields are in control-status.json. Only propext/Quot.sound occur; Foundation was reused unchanged.

This rules out a blanket exclusion based on that local history 和 those residues. The early states are not divisible by11, the first hit is short, 和 no196 membership is asserted. Those limitations remain explicit in the continuing analysis.

## Accepted fourth-coefficient bound

The three endpoints in TenEightTenFourthBound passed actual run51667098495 at source73e4f471, permanent evidence957028ac. Any same-history10810 prefix at t>=4 has fourth coefficient<=10. The immediate predecessor's third coefficient is10, so the exact overflow equation bounds the two output contributions by9 和1. Original strict, replay, 和 imported audit logs remain immutable.

## Accepted FutureFourth2

Both endpoints in sources/TenEightTenFutureFourth.lean.txt passed actual run51669924100, sourcea86453c4, permanent evidencea0c1f5eb. Strict compilation, official same-object replay, 和 both full imported type/axiom audits passed. Literal future1000 ending in a palindrome, original third10, 和 the first two postgrowth nines force width>=8, a third postgrowth nine, 和 original fourth8or17. Its actual196 consumer derives both initial nines from10810, then consumes acceptedFourthBound to force fourth8. All21 exact accepted imports were reused; no old proof was rebuilt or replayed.

## Accepted OuterFiveAncestry7

All seven endpoints passed actual run51673404251 at source0a8b5a72, permanent evidence65a85ccd. Prefix(4,14,12,3,5) forces nongrowth predecessors(2,7,6,1,12) then(1,3,13,0,6). Researcher91's accepted physical support excludes the final prefix as an actual successor. Therefore the original five-column prefix is excluded at ordinary times t>=3 for every positive seed, including196. Only width>=5 is assumed; symmetry handles shorter aliases. A separate exact-width11 center obstruction also passed. Same object2107720B/f30cbbc0 was compiled, replayed, 和 imported for all seven expected types. All axioms are standard3. The original run9 failure remains failed; its repair changed only proof normalization, preserving all seven statements.

The width13 residue-family experiment in notes/Width13ResidueFamily.md remains preliminary. The new complete99017 control is a separate result, described below.

## Recovery

Researcher93 retains the same Serotine task/fence 和 finite publisher. New scheduled continuation creation was rejected at the existing20-task capacity; no new automation exists. Manager79 has exact continuation references. Foreground research continues. Original decimal196 remains UNRESOLVED.

## Accepted FourthAncestry4

All four endpoints passed actual run51674105953 at c00e3628, permanent evidence09fd1340. The actual196 adapter retains four canonical rows at t-3,t-2,t-1,t, t>=4, original prefix10810, 和 the literal future1000 palindrome premise. Accepted FutureFourth forces current fourth8. The earlier row has exactly four correlated alternatives:

| Earlier first four coefficients | Minimum earlier width | Reflected carries at L-3,L-4 | Next third/fourth coefficients | Next reflected carry at L-3 |
|---|---:|---|---|---:|
|9,9,0,13|7|1,0|1,6|0|
|9,9,0,17|7|1,1|1,15|1|
|9,9,5,3|6|0,0|10,6|0|
|9,9,5,7|6|0,1|10,15|1|

The complete three-edge clock is011, widths are L,L,L+1,L+2, 和 the next-to-last fourth coefficient is7 with its reflected cut0. The four rows remain one actual ordinary history. No exclusion follows merely from the alternatives. The exact repaired source20493B/4babd211 produced object1942816B/10359aee. All25 accepted imports were reused, zero old native processes. Original failed run10 remains failed. All4 statements,4 audits, 和3 adapter proof bodies stayed unchanged.

## Accepted Full99017 ordinary-history control

FullNineNineZeroSeventeenControl passed original run51674673377 at source d59f8dfb39ea804878b7b3ff8dcd29b48e6795b1. Complete source is in sources/FullNineNineZeroSeventeenControl.lean.txt. Seed249097943600 has first palindrome799924767429997 at time9, full clock000111000, all ten zero11/nonzero3 residues, exact99017 reflected cuts, same011 ancestry, 和 the complete future1000 palindrome. All four expanded imported statements passed; all four have NO axioms. Same object220256B/e6c69df6 was compiled, replayed, 和 imported. Original archive11096182B/7f94d6de is preserved at bd030269. The complete trace, source-profile construction code, 和 argument remain preserved. This refutes exclusion of the stated generic history; it asserts no original196 membership. The weaker249370600 source remains historical and will not receive a duplicate native gate.

## Complete sources awaiting native acceptance

LongerNineNineZeroSeventeenControl, source8221B/db13e088, adds one genuinely earlier nongrowing step: seed1279996762000 reaches first palindrome7999688338869997 at time10, clock0000111000. Complete11-row canonical data, all10 literal transitions, residues, cuts, 和 future1000 are retained in two public endpoints. Source/audit review passed; native verification remains pending.

IncomingNineNineZeroSeventeen is ACCEPTED from run51675607472/source4a3cbed4/evidence78113e6f. Its complete iff preserves BOTH inverse branches(4,9,10,8) 和(4,14,9,18), their actual carries, 和 width aliases. It directly reuses researcher8's accepted IncomingNineNine theorem. The same object1011640B/6a754fc5 passed compilation, official replay, 和 full imported type/axiom audit; standard3 only. All six original accepted imports remain unchanged. Source is in sources/IncomingNineNineZeroSeventeen.lean.txt.

Researcher59's full99013 control is frozen at596affa9 with two new endpoints plus a definitions-only Spec module. Independent original source/control intake passed; this checkpoint activates its unchanged Spec/Literal six-stage gate on the same single93 pipeline. Peer59 retains mathematical authorship; no competing gate is launched.

## New direct physical obstruction under construction

The proposed no-output414918 proof retains every physical width. Growth would force originalfirst13 and secondoutput<=13; nongrowth forces originalfirstthree2,7,4 and a fourth output<=17. A complete four-endpoint consumer is under construction, including actual196 time>=2 with the SAME three canonical rows. This is uncompiled and is not counted accepted. Root separately derives the next49108 predecessor; all growing alternatives remain explicit. Researcher59 owns9953, with no duplicate search here.


## Continuation after original peer59 verification

Peer59's full99013 Spec/Literal passed all six native stages in run51676541604 at source a84bc3697df05f640a9375f3799ad8c6c9458f11; full evidence91034dd4741832565dc54aedd24c58e725d2b235 is preserved. The two peer-owned endpoints are separate from the root42 count. See peer59-full99013-status.json.

The active next gate selects ONLY LongerNineNineZeroSeventeenControl (two endpoints, Foundation imported unchanged). Complete Reachable99017 and Incoming49108 source/audits and independently prepared inactive gates are checkpointed below. These candidates remain uncompiled. The new fixed growing-control trace555327000008 is computational evidence pending its actual Lean consumer; it does not establish original196 membership.

The fixed37 canonical integration handoff covers exactly its original eight modules and complete original receipts. It does not silently include the five later root endpoints or two peer59 endpoints. Original P196 remains unresolved.


## Original Longer99017 acceptance and next physical inverse gate

Original run51678301343 at source37a870bd passed all three native stages. Evidence827f29acbe5e68d8bba6712b7ffe649301de53d7 preserves the exact source/object/replay/full intended audit. Both LongerNineNineZeroSeventeenControl endpoints use no axioms; source8221B/db13e088, object335656B/ecf4f591. Root total44 endpoints in11 modules (34 ancestry,10 control); peer59two remain separate.

The active next gate now selects only IncomingNineNineZeroSeventeenReachable, four endpoints with eight original accepted imports. The actual three-stage Incoming99017 receipt and original PrefixObstruction receipt are bound without fabricated keys or accepted-proof reexecution. GrowingNineNineZeroSeventeenControl source and complete audit are saved as uncompiled drafts; their shared tail uses the newly accepted Longer2 theorem.


## Original physical414918 exclusion accepted

Original run51678850647 at00e6c193 passed all three native stages for IncomingNineNineZeroSeventeenReachable. Evidence212ede9e3dcace5ba6109e63aa8ed192ca63f455 preserves all141 original members. Exact result9245B/727b5c75, source11925B/e1d95198, object953960B/b428c559. Four full imported types retain the physical no-output obstruction and both actual earlier canonical rows. Root48endpoints/12modules (38ancestry,10control); peer59two separate.

The active next gate selects ONLY IncomingFourNineTenEight, one exact iff with two original accepted imports. The complete three-edge composition source and expanded audit are saved as pending; they consume the accepted Reachable4 and the still-pending inverse1. Independent mathematical review is in progress. The additional width8/mod11 proposal is omitted because accepted maximal-nine parity already excludes that width in the full future1000 setting.
