# Earlier100 physical and actual196 restrictions

## Checked result

`P196.Direct196Nongrowth.Earlier100SecondColumn.physical100_second_profiles` passed Lean4.19.0 compilation, official same-object kernel replay, and a full imported statement/axiom audit. Compile05:10.842926844s; replay06:4.063697553s; audit05:0.750655287s, all exit0. Its four public endpoints use only propext, Classical.choice, and Quot.sound. The accepted Foundation provider was not recompiled or replayed.

Let U be admissible at width L>=2 with U0=11. Set V=nextColumns(U,L), R=nextColumns(V,L+1), G=nextColumns(R,L+1). Assume actual terminal carries1,0,0 and G0 in{10,11}. The theorem retains the complete words and actual carries, proves V0=2,R0=5, and derives exactly sixteen necessary second-column rows. Set a=U1,b=V1,c=R1,g=G0,z=G1,h=carry(U,L-1),k=carry(V,L-1),j=carry(R,L-1).

| a,h | b | c,k | g,z,j |
|---|---:|---|---|
| 7,0 or16,1 | 9 | 9,1 | 10,18,0 or11,9,1 |
| 8,0 or17,1 | 10 | 0,0 | 10,j,j, j=0 or1 |
| 8,0 or17,1 | 10 | 1,1 | 10,2+j,j, j=0 or1 |
| 18,1 | 11 | 2,0 | 10,4+j,j, j=0 or1 |
| 18,1 | 11 | 3,1 | 10,6+j,j, j=0 or1 |

Thus G0=11 forces G1=9,U1 in{7,16},V1=R1=9. G0=10 forces G1<=7 orG1=18. The existing25-head cover would remove G1=2 and7, leaving thirteen rows. `ten_profile_after_head_exclusions` keeps those exclusions explicit and imports no source-only head cover.

## Derivation

With s=carry(U,L-2), the exact equations are h=(a+s)/10; b+10*((a+1)/10+1)=a+12+h; 1=(b+k)/10; c+10*(b/10+1)=2*b+k; g=10+(c+j)/10; z+10*(c/10+(c+j)/10)=2*c+j. Bounds a<=18 ands,k,j<=1 restrict (a,b,h) to(7,9,0),(8,10,0),(16,9,1),(17,10,1),(18,11,1). The remaining equations determine c,g,z for binary k,j. No independent predecessor or carry is substituted for an actual one.

## New checked two-step ancestry pruning

`Earlier100AgePruning.numeric_after_two_head_eleven_second_le_fifteen` proves a universal numeric restriction: for any positive starting integer, actual age t>=2, canonical width L>=3, and outer coefficient11, the second coefficient is at most15. No first-hit assumption is needed.

The proof follows the actual predecessor, whose outer coefficient is5 and whose step is nongrowing. Any positive-age outer5 output has second at most17: in the nongrowing mode the odd outer coefficient forces reflected carry1, giving y+10*(x/10+1)=2*x+b with x<=18,b<=1; in the growing mode the delayed outer digit is at most5, so the second output is at most14. At the next step the same equation with x<=17 yields y<=15. Canonical predecessor widths and every active output coefficient are derived through the accepted representation and uniqueness APIs.

The full14-input `actual196100_source_second_seven_or_eight` keeps both actual196 representatives, all100 flags, W=L+1, the full iterPairs-to-supplied-G map, and the entire correlated profile. With T>=8 and L>=3 it additionally proves U1=7 or8. Thus ten of the sixteen raw rows are excluded by actual two-step ancestry; the six remaining rows are:

| U1 | V1 | R1 | G0 | G1 | U reflected | V reflected | R reflected |
|---:|---:|---:|---:|---:|---:|---:|---:|
|7|9|9|10|18|0|1|0|
|7|9|9|11|9|0|1|1|
|8|10|0|10|0|0|0|0|
|8|10|0|10|1|0|0|1|
|8|10|1|10|2|0|1|0|
|8|10|1|10|3|0|1|1|

The reflected indices are the same L-1 indices defined above. An additional explicit G1!=2 head exclusion removes the fifth row; that exclusion is not silently assumed in the numeric theorem. This still leaves genuine unresolved first-hit obligations and proves no whole100 exclusion.

The three public endpoints in `Earlier100AgePruning.lean` passed compile age02 in3.279247207s, same-object replay age_replay02 in2.560897942s, and full5/9/14-input imported audit age_audit02 in0.986494749s. All exit0; only standard axioms. Source SHA2560403052e31bbccdaa566b74fe6c8369b900e1e8cae6166f01c06a05b5c810c21, object SHA25680c6d26e1c8ef7ac814b0995d7bd6ec2a6040eb7d8bd75779f65e0ebedb36f84. Failed age01 is retained: its growing-head calculation lacked the outer reflected-carry equation; the final proof supplies it explicitly, with the required binary bound. Local-let normalization and redundant tactic errors were also fixed. This module reuses both already checked100 modules unchanged.

## Scope and literal196 attachment

Researcher533 completed `p196-original-k3-notnine-earlier100-second-column-complete-cover` against result15035 using fence2 after the original fence1 lease expired. The positive-age task completed at fence1 against result15135. The current third-column task is `p196-earlier100-u1-seven-ghead-eleven-third-column/f1`, announced in event15238. Root179/370 confirmed their selected Original24 scopes are distinct; manager365 checked its current365/390/392 registry and graph and found no overlap (14972). Root529 separately treats101.

These are necessary rows, not realizability claims. No whole100 first-hit exclusion, universal Original24 seed supplier, or196 verdict is proved. Existing `EarlierHistory` is source blob e6f7778cfade2cd59558e5dbd9930fb26b0751e7; the original common frame is4749801f652b40fedc027afc362357cec565e5c9. Their source-only status is unchanged.

The separate checked theorem `Earlier100Actual196.actual196100_second_profiles` now attaches this full cover to the SAME supplied canonical p at orbit196(T-6) and g at orbit196(T-3). Its fourteen inputs retain T>=6, both canonical representatives, L>=2, U0=11, actual100 carries, and G0 in{10,11}. It derives W=L+1 and the complete bounded map from iterPairs U L3 to the supplied G, rather than assuming that map. The proof uses accepted iterPairs representation and canonical uniqueness, without a selected seed or source-only head-cover import. Compile actual02:1.393525256s; replay actual_replay02:1.160042199s; full14-input audit actual_audit02:0.420161265s, all exit0 and standard axioms only. Accepted source SHA256:261cd550c4b9af7c3feed16e1b07588569be2ba667aa7eb24fe7c5648a44a7ea; object SHA256:c37a8d7d0ba6ac33f85c416f7b85070596ccb4a0899d3e3077bf7a21de5eb176. Reviewer531 independently approved its full statement. Actual01's single let-expansion error and original source are retained.

## Verification and failures

Accepted source SHA256:61ac74e1b84f497fcd636738928c86bdd28971f499628c75ec5bd798d80bf418. Object SHA256:0bb7c71674c5dba445c2631e43dfbbf89ee8ea03612cf916bfbb98388af2da90. Full audit checks all9 inputs of the physical endpoint and10/10/12 inputs of the corollaries. Reviewer531 independently checked the sixteen cases, SAME-history scope, and accepted repair delta without duplicate execution.

Failed source variants and logs are retained. Compile01 was manually interrupted. Compile02 aborted with stack overflow after114.208284437s, exit-6,512692KiB maximum RSS. Compile03 was interrupted to simplify the scalar proof. Compile04 hit200000 heartbeats after62.224209865s: invoking omega after a five-way disjunction caused unnecessary context expansion; local-let and redundant-tactic errors also appeared. Compile05 fixed these with isolated bit/linear-sum lemmas, solved closed scalar branches, and explicit carry normalization. Exact CPU of manually interrupted runs is unknown. Replay05 failed before checking because the first P196 search-path root shadowed the new module; replay06 used a cohesive local tree and the same object.

The accepted Foundation source SHA256 isca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57; object SHA256 isa36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4. Both were copied unchanged from manager529's accepted runtime. Reproduction needs these under P196/Foundations. `run_stage.py` and per-stage JSON preserve exact commands, bounds, sources, objects, and outcomes.

The literal196 attachment additionally reuses `P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction`, source SHA25616c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da and object SHA256d9d0de75de2312341174a403f67b2deedf7396f688b79fc5636dae7a69484e92. These match the retained accepted input key `direct-compile-kernel-audit:7bbdf87ad28a1040ac59b71a319a946d139d7ad0` in root370-K-to-L-native-v111/INPUT.json. Reviewer531 located and checked the exact reuse provenance; neither provider was recompiled or replayed.

A proposed numerical first-hit witness9702 was rejected: its orbit reaches59895 at time3, already a palindrome. It cannot witness first hit at time7 despite subsequently reaching639936. No checked result relied on that failed proposal. Every future branch exclusion must retain the no-earlier-palindrome hypothesis.

## New third-column restriction in the surviving G-head-eleven arm

The new physical endpoint `Earlier100ThirdColumn.physical100_eleven_third_restrictions` retains the same full U→V→R→G trajectory and actual100 clock. With L>=3,U0=11,U1=7,G0=11, the accepted second profile gives V1=R1=G1=9. The new result proves V2<=17,R2<=15,G2<=11 and U2 in{2,7,8,9,11,16,17,18}, while retaining every reflected carry entering the third-column equations.

Write x=U2,y=V2,z=R2,w=G2 and a=carry(U,L-2),b=carry(V,L-2),c=carry(R,L-2),d=carry(U,L-3). The formal `ThirdRelations` is exactly:

```
x <= 18; a,b,c,d <= 1
a = (x+d)/10
y + 10*(x/10) = x + 7 + a
1 = (y+b)/10
z + 10*(y/10+1) = 2*y+b
1 = (z+c)/10
w + 10*(z/10+1) = 2*z+c
```

All divisions are natural-number quotients. The source second seven forces carry(U,L-1)=0 and the source low carry at index2 to zero. Each following second nine has low carry zero at index2 and reflected carry one at L-1. The genuine growing shifted emission supplies the first equation for y; the two nongrowing emissions supply those for z and w. Splitting only at the decimal quotient thresholds gives y<=17,z<=15,w<=11. The second reflected equation additionally forces y=9 or y>=14, yielding the eight stated source choices. These are necessary choices, not assertions of complete-word realizability.

`Earlier100ThirdActual196.actual196100_eleven_third_restrictions` attaches this to the SAME supplied p at orbit196(T-6) and g at orbit196(T-3). Its fourteen inputs are the previous age-pruned endpoint's inputs with G0=11. It derives U1=7 from the accepted age restriction (7 or8) and the eleven-headed second profile (7 or16). The conclusion retains W=L+1, the full active map, the complete correlated second profile, and the new exact equations using the supplied G2. No caller-supplied map, selected Original24 seed, global head cover or first-hit assumption is added.

Physical compile third_compile02, official replay third_replay02 and full-ten-input audit third_audit02 passed in7.391281393s,3.042299328s,0.591997319s. Physical source SHA2568f2034c3170167f931256e9b83bd7a9b1e2f851fa8eaa1fa673d2129b8786a21; object SHA256e799d9a2b580d1298401aed3d107f6112eaec4755fab568df5a337d7c913c819. Actual source SHA2561bff31875feaec1385dcbb118a14dfb6215e4c56fb5f5355422767601d6800a5; object SHA25667d978889bd28d114fc7c33867ed2cbc7d064773e40fca2cd72d14274ca506bc. Actual compile02 and replay02 passed in0.885577359s and0.521668330s; its complete audit receipt is saved with the sources. All axiom reports use only the standard three. Every earlier provider is reused unchanged.

Both failed first source variants are retained in attempts with exact logs. The physical first attempt lacked explicit quotient threshold cases for omega and normalized local names for two zero-column hypotheses; the mathematical equations were unchanged. The actual first attempt lacked the explicit local-u normalization of the already established map. These were elaboration failures, not accepted proofs.

This restriction does not exclude the entire G-head-eleven arm, determine which surviving full words can occur, or prove P196. The next mathematical obligation is to compose these exact third-column equations with the genuine terminal G→E→Q→D carry chain and the first-hit obstruction. Existing accepted results must be used without reruns, and other agents' active third-column and terminal-ray work must remain disjoint.
