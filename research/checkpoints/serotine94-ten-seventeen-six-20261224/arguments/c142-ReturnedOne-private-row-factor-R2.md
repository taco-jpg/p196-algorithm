# ReturnedOne R2: private row proof factorization

## Observed failure and unchanged public scope

The original closed12 run 51974212591, job 160695770191, attempted AZeroJ4P1EightReturnedOne first. The source commit was 7865c8bac618cda66ec34baa94c2dc89bbab1309; published evidence is 914da8477f4446fea94f1071f4ea33f4b0f2e991, tree 693943f2748dfe7528b45e32acf2909d2733050a. The exact original compiler log is f3fbde5a7694759c79f74fcf93411589d9451a72, 1533 bytes, SHA256 2e42cc924bdae03af64d213dfa81d6daf9ffe16088ab3ee184da127d4f0aafb7.

The log reports deterministic maxHeartbeats 200000 exhaustion at lines 168:10 (weak-head normalization), 170:8, 132:2, and 194:2 (tactic execution). All four positions lie inside the same private upper_values declaration. These diagnostics do not establish a mathematical counterexample. Root reports zero fresh acceptances and eleven unstarted later targets; original intake and any retry remain root-owned.

The failed source is c2db748fdd24d749a24be347915f43034315ff0c, 14007 bytes, SHA256 e8a1c0b43ec5f44c688d2576fd37f2766341e429f19004985ce1819455db9d2e. The selected R2 source is 312ffb7d2a72ee8e1f30b75da9dcc2bf478948cb, 16934 bytes, SHA256 88b235f281bcdf6745bd68d49f3ce260dfb4b1f014db11276bab284592c84ba9. The imported full7 audit remains exactly 353b0f63404047170444431c0647cbf5d1265224, 682 bytes, SHA256 219bd8e31fa66b03a02b06969961f744f1d54774c4b6d082e43ed86587f8f72b.

## Two bounded source edits

The first unique edit inserts twelve private numeric row lemmas and one private constructor immediately before upper_values. The second replaces only the case-dispatch tail of upper_values. The original four nongrowing_equations applications and four target overflow equalities remain literal.

All thirteen original declaration headers remain unchanged. Twelve original complete declarations remain byte-identical; upper_values is the only original declaration whose proof body changes. In particular, every public predicate, the complete public theorem statement and proof, the P0 edge definition and proof, both existing private imported delegates, all imports, and the complete full7 audit are literal.

No heartbeat, memory, timeout, linter, checker, or runtime setting is added or changed. The module still has exactly the original autoImplicit false and Elab.async false option statements. R2 does not raise the default heartbeat allowance.

## Reduced arithmetic contexts

The old upper_values proof had 77 omega calls, repeatedly solving numeric facts in a context containing state-indexed row equations and a large six-arm disjunction. Its replacement has no omega call. Each new numeric lemma contains one omega call over four natural-number variables x, b, c, y, one complete fixed-cut row-equation packet, and one fixed-output equality. The constructor assembles the retained exact port equalities directly.

For a current nongrowing 01 cut, the packet is:

```text
x <= 18, b <= 1, (x+b)/10 = 1, c = x/10,
2*x+b = y+10*(c+1).
```

For a current nongrowing 10 cut, it is:

```text
x <= 18, b <= 1, (x+b)/10 = 0, c = (x+1)/10,
2*x+1+b = y+10*c.
```

These are definitionally the existing nongrowing_equations results after substituting the fixed current cuts. Additions of zero reduce definitionally. The accepted transition and emission laws are still used through the same four literal original delegate calls; R2 does not reprove those laws.

The complete tuple convention below is (input x, next low c, next high b).

| Private row lemma | Current cut | Output y | Complete tuples |
| --- | --- | ---: | --- |
| row01_nine | 01 | 9 | (9,0,1), (14,1,1) |
| row01_eleven | 01 | 11 | (15,1,1) |
| row01_fourteen | 01 | 14 | (17,1,0) |
| row01_fifteen | 01 | 15 | (17,1,1) |
| row01_sixteen | 01 | 16 | (18,1,0) |
| row01_not_eighteen | 01 | 18 | none |
| row10_four | 10 | 4 | (1,0,1) |
| row10_six | 10 | 6 | (2,0,1) |
| row10_eight | 10 | 8 | (3,0,1) |
| row10_nine | 10 | 9 | (4,0,0), (9,1,0) |
| row10_fourteen | 10 | 14 | (6,0,1) |
| row10_seventeen | 10 | 17 | (8,0,0) |

## Same complete case tree

At H input 9, the I row gives input 9 or 14. For I input 9, the J row gives input 9 or 14. For J input 9, the K row gives input 4 or 9; these give L input 1, or L input 4 or 9, respectively. J input 14 gives K input 6 and L input 2. I input 14 gives J input 17, K input 8, and L input 3.

At H input 11, the chain is I input 15, J input 17, K input 8, L input 3. At H input 16, the I row forces input 18; the J 01 row cannot emit 18. No H branch is omitted.

Consequently the same six old upper vectors, in the same disjunction order, are assembled:

| H input | L, K, J, I inputs | Next L, K, J, I cuts |
| ---: | --- | --- |
| 9 | 1, 4, 9, 9 | 01, 00, 01, 01 |
| 9 | 4, 9, 9, 9 | 00, 10, 01, 01 |
| 9 | 9, 9, 9, 9 | 10, 10, 01, 01 |
| 9 | 2, 6, 14, 9 | 01, 01, 11, 01 |
| 9 | 3, 8, 17, 14 | 01, 00, 10, 11 |
| 11 | 3, 8, 17, 15 | 01, 00, 11, 11 |

The downstream public proof is unchanged. Its existing exact P-balance handling, including the coherent P0 input9 edge and all current/next P carry restrictions, remains the same source text.

## Preservation and review boundary

Both unique source replacements reproduce the selected source exactly and reverse to the failed source exactly. Deleting the two complete old spans from the baseline and the corresponding complete new spans from R2, once each in recorded order, leaves the same 11652-byte text with SHA256 1c82eccb248d0db84458b219994a48d170baf3f937bc5762f447dd309b5935c9. This hash uses no placeholders or whitespace normalization.

Forty-two bounded author checks cover original diagnostics, source and audit identities, exact forward/inverse edits, all original declarations, public full7 and audit application/query preservation, the unchanged imported delegates and options, all twelve scalar projections, the complete six-case dispatch, and literal text outside the two edits. A finite arithmetic enumeration of x from 0 through 18 and b from 0 through 1 corroborates the small row tables; it is supplementary diagnostic evidence and is not a Lean proof input.

The repaired source is uncompiled. Static factorization and exact source preservation do not establish that a future native run will finish within the default limit. No Lean execution, accepted-proof replay, runtime change, active control mutation, ref update, or native launch was performed for this repair. Independent source review and the root-owned native gate remain required.
