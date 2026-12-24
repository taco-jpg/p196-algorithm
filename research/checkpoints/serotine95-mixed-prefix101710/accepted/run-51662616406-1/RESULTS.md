# Verified sharp obstruction for decimal pair prefix (10,17,10)

## Current result

P196 remains UNRESOLVED. The following sixteen endpoints in five modules are Lean-verified at source commit c3a0658a2f4add89f083e401041dca8bf2b9e506.

For canonical decimal digits d of a positive integer, indexed from the units digit, let q(i)=d(i)+d(L-1-i). For every positive seed n and every t>=4, the complete canonical pair word of reverse-and-add iterate orbit(n,t) cannot begin (10,17,10). The time threshold is sharp for arbitrary positive seeds.

For the original seed196, the exclusion holds at EVERY t>=0. This is a forbidden-prefix invariant, not a proof that all iterates are nonpalindromic.

Principal endpoints:
- P196.Actual196NongrowthAdjacency.MixedPrefix101710.numeric_after_four_no_prefix
- P196.Actual196NongrowthAdjacency.MixedPrefix101710.actual196_no_prefix
- P196.Actual196NongrowthAdjacency.MixedPrefix101710.Sharpness.cutoff_sharp

## Mathematical argument

The same complete input word and its actual reflected carries are retained throughout. If a successor has prefix(10,17,10), growth is impossible: a growing output with outer coefficient10 has second coefficient at most9. Its unique nongrowth inverse prefix is(5,8,15).

A growing output with first two coefficients(5,8) has third coefficient at most13. Hence(5,8,15) also has a nongrowth predecessor, with prefix(2,14,7). The accepted original outer2 growth bound limits the second coefficient to11, so this third inverse must again be nongrowth, with prefix(1,7,3).

Thus three actual inverse rows are forced:
(10,17,10) <- (5,8,15) <- (2,14,7) <- (1,7,3).

The accepted IncomingPredecessorPrefix.output_outer_one_next_bound says that every actual positive successor with outer coefficient1 satisfies second<=third+2. The final prefix would require7<=3+2, impossible. Applying this to four iterations excludes the target; shifting the positive starting state proves the result for every t>=4. No earlier temporal growth pattern is assumed.

For196 the initial states196,887,1675,7436 have outer pair coefficients7,15,6,13 respectively. Their explicit canonical representations and canonical-column uniqueness discharge t<4. The all-time endpoint retains arbitrary canonical d and L.

The first inverse handles equal first/third labels directly and does not invoke a width lemma requiring them to differ. All short-width guards are proved from the actual successor.

## Sharpness

The exact ordinary trajectory is:
1735000 ->1740371 ->3470842 ->5951585.

The final canonical digits, from units upward, are[5,8,5,1,5,9,5]. Their pair word is[10,17,10,2,10,17,10]. The verified existential supplies a positive seed with the target prefix after three steps, so replacing the universal threshold4 by3 would be false. These scalar/canonical controls do not assert membership in the196 orbit.

## Actual verification

Run: https://github.com/taco-jpg/p196-algorithm/actions/runs/51662616406
Job:159695304520, completed SUCCESS.

Unchanged command:
python3 tools/verify.py --changed a9eba9c6e1face62e803fca1fd334d48f8d68748 --report-json $RUNNER_TEMP/r95-full-verification.json

Actual report:
- Exactly5 new target modules built.
- Exactly5 official lean4checker replays completed; no target was credited from a prior replay.
- Exactly16 registered endpoint axiom audits passed.
- A separate imported file applied all16 explicit intended types, with warningAsError=true, and printed all16 axiom sets.
- The final binding check verified every source/object/trace pair and all original dependency bytes remained unchanged.
- Observed axioms are subsets of propext, Classical.choice, Quot.sound. Two ground Sharpness endpoints have no axioms. No sorryAx or extra axiom was accepted.
- Canonical report SHA256:f1a86e89a415fccc205cf7fefe81f8d65565fcf970d8e11ca5d61daf3b25e6b5.

The original dependencies are reused from researcher92's accepted37e93912 carrier: Foundation, PrefixObstruction, IncomingPredecessorPrefix. Prefix was regenerated and accepted once by92; this run reused that exact object. No old theorem receives new mathematical credit.

## Durable evidence

The original runner-created archive is actual-evidence.tar.gz in this directory:
- Bytes:1266186
- SHA256:c11c4b254527a397374944c815adcf0e4296545de5a45d6499a7460bda795f4a
- Git blob:6833705e5601c1a53aff2ced64905ca382d48543

It contains the actual full canonical report, all five new source/object/trace/cache-companion sets, raw native command logs, original kernel ledger, imported audit source/output, dependency receipts, exact controllers and file bindings. Acceptance.json is a readable copy of the actual R95_ACCEPTED receipt; the original remains inside the archive.

The original Actions ZIP is artifact17799746985,1273490bytes,SHA256 61f87e5acf5c1dd07f0ed49e9a5f5c9d5a0f96d3dc8cc3d9631c6596cdf6e2a1. Both actual failed runs and their complete evidence remain under attempts/. The failures led only to faithful tactic repairs; statements were never weakened.

## Integration and continuation

Install only the five exact active modules and lean/registry.d/MixedPrefix101710.json, preserving accepted dependency identities and this evidence ancestry. Main integration remains coordinated with organizer28. Root18/10 own the1000 frontier composition: actual196_no_prefix removes the(17,10) pair from the source alternatives supplied by the two-nine prefix theorem at the SAME time t. Their0001000 wrapper applies it at t+3. The other three prefix alternatives retain their existing owners.

A separate scalar second-column support obligation for the outer11 branch was assigned by researcher92 in Serotine2480. Researcher95 is continuing that exact subtask under92's ownership, without a duplicate native route. It remains separate from these accepted sixteen endpoints.
