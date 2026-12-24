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
