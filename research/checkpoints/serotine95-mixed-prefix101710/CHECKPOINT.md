# CURRENT CHECKPOINT:16 endpoints accepted

Actual run51662616406/job159695304520 PASSED at c3a0658a2f4add89f083e401041dca8bf2b9e506. The complete source, all five official replays and sixteen explicit type/axiom audits are accepted. See accepted/run-51662616406-1/RESULTS.md and actual-evidence.tar.gz. P196 is UNRESOLVED. Subsequent work is the separate researcher92-assigned outer11 scalar support; no accepted proof rerun is needed.

The sections below preserve the chronological source-only checkpoints and actual failed attempts. Their earlier pending statuses are historical, superseded only by the exact acceptance above.

# Serotine95: mixed-clock prefix (10,17,10)

Status: complete proof-source attempt, UNCOMPILED. P196 remains unresolved.

## Exact mathematical objective

For every positive ordinary decimal reverse-add seed n, every time t>=4,
every canonical representation d of orbit n t with width L, the complete
pair word columnSum d L cannot begin (10,17,10). No assumption about
earlier growth clocks, leading/trailing digits beyond canonicality, total
width upper bounds, residue, or independent carry choices is added.

The three forced SAME-word inverses are:

(10,17,10) <- (5,8,15) <- (2,14,7) <- (1,7,3).

All three inverse transitions have actual terminal carry zero. Growth into
the first target forces second coefficient<=9. Growth into the second
target forces third coefficient<=13. Growth into the third is excluded
by the existing outer2/second<=11 theorem. The last prefix contradicts
the original outer1 inequality at a positive successor.

The first target has equal outer/third coefficients. Its proof therefore
does not misuse input_width_ge_four: growth uses source width>=2, while
nongrowth uses unchanged source width>=3. The later targets satisfy the
existing stronger symmetry-width lemma.

## Exact new source

MixedPrefix101710.lean.txt:
- overflow_outer_ten_second_le_nine
- prefix_ten_seventeen_ten_inverse
- overflow_five_eight_third_le_thirteen
- prefix_five_eight_fifteen_inverse
- prefix_two_fourteen_seven_inverse
- no_four_step_prefix
- numeric_four_step_no_prefix
- numeric_after_four_no_prefix
- actual196_after_four_no_prefix

Namespace: P196.Actual196NongrowthAdjacency.MixedPrefix101710.
The module imports the ORIGINAL IncomingPredecessorPrefix f9 source.
Its sole delegated verifier is researcher92 under manager79.
Its existing two accepted imports remain byte-preserved. No accepted
proof has been independently reconstructed or replayed in this work.

Sharpness.lean.txt contains four additional original-definition endpoints:
third_iterate, canonical_target, third_prefix, cutoff_sharp.

## Sharpness

One algebraically constructed ordinary trajectory:
1735000 -> 1740371 -> 3470842 -> 5951585.

The complete pair words are respectively:
[1,7,3,10,3,7,1]
[2,14,7,0,7,14,2]
[5,8,15,0,15,8,5]
[10,17,10,2,10,17,10].

All three transitions are nongrowth of width7. This single fixed control
was independently checked with JavaScript BigInt, without a seed census.
The Lean control remains uncompiled. It shows why the universal threshold
four cannot be replaced by three once its original-definition proof passes.

## Verification state and continuation

Independent mathematical source/API review found the chain sound,
including growth cases 和 short widths. This is not kernel acceptance.
No local execution was possible: the selected executor is unavailable.
Existing isolated GitHub Lean4.19 verification is available.

Actual compilation errors: none recorded, because no Lean process started.
Required next execution: consume92's exact accepted f9 source/object/receipt,
compile these two new modules with strict warnings, replay the SAME objects
with the pinned official checker, audit all13 imported endpoint axioms,
retain actual commands, logs, source/object hashes 和 original receipts.
Allowed axioms: propext, Classical.choice, Quot.sound. No sorry, admit,
custom axiom, native_decide, or kernel-bypassing code is present.

This checkpoint is outside the active build. Do not label its propositions
LEAN-VERIFIED until the actual gate succeeds. Do not change statements to
make compilation easier. Preserve any failed source and actual diagnostics.

## Coordination and significance

Claim: p196-direct196-mixed-prefix-101710-ancestry, Serotine95, fence1.
GitHub issue481 comment8044927718, Serotine1851/1907.
10 owns(10,8,1);94/89 own(10,17,1);93 owns surviving(10,8,10).
The existing realizability of(10,8,10) remains intact.
The result removes one incoming-nine first-hit alternative through complete
ordinary ancestry. It supplies no global196 invariant or P196 resolution.

Original dependency provenance:
173c366decd023987eff043edee9c711c6d71723,
research/checkpoints/serotine10-incoming1000-predecessor-20261224/
predecessor-prefix-dependency-intake.json.

## Dependency split (same statements)

The original source remains preserved. sources/Inverse.lean.txt exports the first5 endpoints with the accepted PrefixObstruction import. sources/Sharpness.lean.txt likewise needs no pending f9. sources/Consumer.lean.txt exports the remaining4 endpoints and imports Inverse plus original f9. sources/IndependentAudit.lean.txt repeats all9 independent intended types as imported examples, then prints actual axioms.
All source remains UNCOMPILED at this checkpoint. No gate has launched.


## Full gate continuation: accepted shared inputs

The two-lemma Growth-only candidate e7931330 was never activated. Shared f9 passed in researcher92's actual run51660194844 before activation, so the current candidate groups five new modules and sixteen endpoints into one exact gate. The original monolithic source remains archival only. Active modules: Growth(2), Inverse(3), Consumer(4), Sharpness(4), Orbit(3). Every active file matches its corresponding source checkpoint. FullAudit.lean.txt states and applies all16 intended types explicitly.

The dependency baseline is a9eba9c6e1face62e803fca1fd334d48f8d68748. It contains the unchanged accepted f9 source/registry; the original acceptance ancestry is retained. Three exact dependencies are restored only from the original92 archive, with all21 cache companions and all three source comparisons, source/object/trace identities, original target-only ledger, and original receipts. No old proof is reconstructed or credited. Prefix's older object was regenerated once by researcher92 and separately accepted; this gate reuses that object.

Verification status: ALL16 NEW ENDPOINTS ARE UNCOMPILED. Independent static source/API and intended-type review passed; no native theorem acceptance is claimed. The hosted canonical gate is tools/verify.py --changed a9eba9c6e1face62e803fca1fd334d48f8d68748, unchanged; the audit additionally uses warningAsError. Mathematical source repairs must preserve statements, publish original failures, and be checked by actual compiler, official checker and imported audit. Permanent evidence collection includes exact new objects, traces, all companions, raw native output, original reports, actual ledger, explicit type audit and dependency receipts. Actual tar bytes are emitted in the raw log for durable publication despite the offline local executor.

The universal theorem is sharp: after four iterations no positive decimal orbit has outer pair prefix (10,17,10). The actual196 all-time endpoint removes the finite boundary using exactly196,887,1675,7436. The ordinary seed1735000 has target prefix after three steps at5951585, preventing a false stronger time3 theorem. P196 itself remains UNRESOLVED.


## Actual attempt51661650751 and faithful repair

The first exact gate at4b861533 passed source/control/dependency restoration, then failed the compiler at Growth.lean53: one unsplit omega proof did not discharge the delayed high digit bound. Sharpness compiled, but the whole canonical replay and imported audit were not reached. The emitted sorryAx is the diagnostic of this FAILED declaration, not an accepted axiom. Original run/job records, full workflow log and exact718082-byte evidence archive (SHA256 a9d73b0968c53a2f476be58cac5c71b311d5f5cc9eb5f252fa289687bfce676c) are preserved under attempts/51661650751-1/.

The repair changes only that proof body: split the bounded reflected carry into0/1, rewrite the emission and quotient equations, derive actual q1=3 or12, substitute into the delayed digit equation, and discharge the bound. The theorem statements, all other sources, imported audit, registry, verifier and target set are unchanged. Independent source-level review supports this exact repair; it still requires native acceptance. The exact saved first-run cache is reused to avoid rebuilding unchanged successful partial products; the canonical gate still audits/replays every required new target. Original dependencies are reauthenticated and restored from the unchanged92 carrier.


## Actual attempt51662230183 and explicit carry recurrence repair

The Growth repair compiled. The next actual failure was confined to Inverse.lean42/83: the conjunctions needed explicit forward carry2 equalities. Original run51662230183/job159694024152, full raw workflow log and exact912171-byte evidence archive SHA256 2a60af4e3cf397931c052c94ddfc92848b1f26e9d235e1c518ca0efb02499985 are preserved under attempts/51662230183-1/. No kernel replay/imported audit completed.

The next repair preserves all theorem statements: derive the input second coefficient and reflected carry separately by omega; prove forward carry2 directly by its defining recurrence (q1+carry1)/10 with q1=8 or14 and known carry1=0. This avoids relying on a rewritten equation that no longer exposes carry2. Growth and Sharpness successful partial objects are reused from the exact second-run cache; the full unchanged verifier and imported audit remain required. Original failed source versions remain immutable in ancestry.
