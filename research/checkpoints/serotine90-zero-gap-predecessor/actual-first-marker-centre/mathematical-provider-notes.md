# Actual first-marker centre transport — fixed source scope

Claim: p196-r90-actual-first-marker-strict-centre-mod11/fence1; Serotine5995.
Root narrowed the scope to the existing accepted theorem's actual-history consumer.
Source/API reviewed; native/compiler/replay/ref mutations: 0 in this child task.
P196 remains unresolved.

## Frozen new source

Module: P196.Actual196NongrowthAdjacency.ZeroGapActualMarkerCentre
Source Git blob: 746b718dba9a73715e5326a3553eb672b43f3b26
Sole import: P196.Actual196NongrowthAdjacency.ZeroGapMarkerCentre
One public endpoint/audit:
P196.Actual196NongrowthAdjacency.ZeroGapActualMarkerCentre.actual_first_marker_strict_centre

Independent source/API review:
88114fc63e717211ee1e571a41a882b3375a82c1, PASS, native/ref0.
The source is an excluded draft pending its own canonical acceptance.
The optional general-centre strengthening is dropped; no second endpoint is proposed.

## Exact new statement

For any n > 0, t >= 5, Canonical (orbit n t) d L, 和 finite equality
columnSum d L i = q i for every i < L, suppose 4 <= j < L,
q i = (if i = 2 then 10 else 9) for all i < j, 和 q j <= 8.
Then 2*j+2 <= L.

The SAME canonical ordinary iterate, finite paired word, marker j 和 width L
occur in every premise 和 in the proof. No actual196 membership, future
marker existence, selected K4 branch, or all-time closure is asserted.

## Accepted theorem reused directly

Original source Git blob:
098c0489bfa9c7c5b1a9d36127313806b0f762fb

Original module:
P196.Actual196NongrowthAdjacency.ZeroGapMarkerCentre

Exact public endpoint:
P196.Actual196NongrowthAdjacency.ZeroGapMarkerCentre.first_low_marker_before_centre

Its premises are Admissible L q, 4 <= j, j < L-4,
q 0 = 9, q 1 = 9, q 2 = 10, q 3 = 9, q j <= 8,
q i = 9 on [4,j), 和 11 divides value q L.
Its conclusion is 2*j+2 <= L.

Both the active source 和 its excluded source checkpoint were read at
7687cf77870081f19d63a256ffb59c6eda6dd9e3 and have exactly that Git blob:
lean/P196/Actual196NongrowthAdjacency/ZeroGapMarkerCentre.lean
research/checkpoints/serotine90-zero-gap-predecessor/centre/ZeroGapMarkerCentre.lean.txt

## New composition, with no old proof repeated

1. canonical_admissible followed by admissible_congr gives Admissible L q.
2. The complete left prefix 和 actual symmetry force 2*j+1 <= L. Otherwise
   r = L-1-j < j, so q j = q r is 9 or 10, contradicting q j <= 8.
3. Since j >= 4, the resulting left geometry implies j < L-4, exactly the
   accepted theorem's existing width premise.
4. step_eq_word_value identifies value q L with step (orbit n t), hence
   with orbit n (t+1). This is the NEXT ordinary iterate.
5. AstraModular.orbit_mod11_eq_zero_of_six_le applies at t+1 >= 6.
   Thus the genuine new actual-time threshold is source time t >= 5.
6. Nat.dvd_of_mod_eq_zero supplies the accepted theorem's complete-value
   divisibility premise. Its existing polynomial/mod11 proof is reused.

No absorption proof, old polynomial identity, graph table, finite census,
or ordinary orbit experiment was reproved or repeated.

## Original accepted authority

Accepted source commit:
9f44c3a5e2b587656f4a1b31dff9fb97575efda9

Actual original run: 51672507087, attempt 1
Actual original job: 159728077428
Run URL:
https://github.com/taco-jpg/p196-algorithm/actions/runs/51672507087
Job URL:
https://github.com/taco-jpg/p196-algorithm/actions/runs/51672507087/job/159728077428

Original accepted module key:
6c94422d0b4621a5e2f13e3e67d501d22498fc35f63ec8ac690c9b619f17fd71

Original Foundation accepted key:
24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7

Original acceptance-from-actual-stdout.json:
Git blob b254e3a432a143b6874ba9cc9d8b8c874b469bc7
Original ACCEPTED.md:
Git blob e6c1583cd3e7589c496b258b2c8244965ac55bce
Original actual-job.log:
Git blob 963cfe9950e446627331de266a7e55f511873405
All are retained under:
research/checkpoints/serotine90-zero-gap-predecessor/centre/accepted/51672507087/

The accepted receipt records one new module, one first official SAME-object
replay, one imported endpoint audit, no unexpected dependency builds,
和 unchanged Foundation identity. Its observed axioms are only
propext, Classical.choice, Quot.sound.

## Existing original object/archive provider

Original Actions artifact: 17803291554
Name: serotine90-centre-evidence-51672507087-1
ZIP size: 6495931 bytes
ZIP SHA256:
0e6e9960842d32f93349ec297cd5036e3a9e91fcf8566bdb7f0218ea3afab249
Fresh metadata lookup reports expired=false.
The accepted note records 47 members, 46 bindings, missing=[].

Original collector Git blob:
542f408cfc98877da9f7f54b5da00f3395f25db1

It preserves both original module sources, all seven products for each
module, the original accepted replay ledger, original canonical report,
intake, acceptance, verification log, controls 和 nested original receipts.
The 14 product paths use:
lean/.lake/build/lib/lean/<module path>.olean
lean/.lake/build/lib/lean/<module path>.olean.hash
lean/.lake/build/lib/lean/<module path>.ilean
lean/.lake/build/lib/lean/<module path>.ilean.hash
lean/.lake/build/lib/lean/<module path>.trace
lean/.lake/build/ir/<module path>.c
lean/.lake/build/ir/<module path>.c.hash

Relevant original root members:
artifact-bindings.json
lean/.lake/kernel-replay-ok.json
serotine90-centre-verification.json
serotine90-centre-verification.log
serotine90-centre-intake.json
serotine90-centre-acceptance.json
original/second-growth-verification.json
original/second-growth-acceptance.json
original/second-growth-artifact-bindings.json
original/second-growth-kernel-replay-ok.json
original/92af-active-verification.json

This bounded lookup located the existing original binary archive.
No archive download, re-export, object reconstruction, old compilation,
or old official replay was performed. Per-file object/trace hashes were
not invented; a future copy-only intake can read the existing original
binding table 和 canonical report directly.

Earlier geometry-only partial:
a8bfae2bb1b05701f508ede5f88477f1606620bc
Earlier reuse-discovery notes:
44b00a993acccbc120eb994fa265756e078af5ff
This note supersedes their undecided scope language.
