# CP237 — same-word fourth3 contradiction

## Lean-verified result

Let the incoming Run on rows71–73 和 outgoing Run on rows73–76 share the identical phase73 list A. Assume width≥6, incoming row72 fourth coefficient3 or12, A fourth coefficient3, the existing exact FourthProfile, HC75 atcut4=1, 和 row76 fifth in{1,2,3,4,10,11,12,13}. Then False.

The incoming column equations give A fifth≤10. The new outgoing fifth equations give A fifth≥11. The join explicitly passes the same A to both Runs; no independent witnesses are identified. Theorem `Terminal73ElevenThreeClosed.joined_runs_three_impossible`, source e9506d6053e4548a02f495c964dce84c1e4d756f, passed Lean4.19.0 in0.336024s with one clean standard-axiom audit.

The two suppliers are `Terminal73ElevenThreeIncoming.incoming_run_three_fifth_upper` (a562a6cf8ccd05ae15db865e4c161e43f23e918f,1.572691s,two audits) 和 `Terminal73ElevenOneCutFifth.run_three_eight_fifth` (2c1c99950461d2ec75ff23d1c05c2c86df63490f,1.863034s,one audit). The latter reuses the accepted five-case algebra be9a7f946271a8a33d25d92ff3a9ca5832772f4e.

## Actual-cap attachment remains source-only

Source59b3d98eaf5ea2938b047d32d11f5c9e0f36979f derives the exact premises from the SAME capsB rows, width≥6, allowed base, 和 third11. Its theorem `caps_third11_fourth_reduced` leaves fourth4,8,or9. Source6b0297529b2c915998e075c3e489e47a72597f2f retains width≥5 和 strengthens the fourth8 fifth range to[4,8] using the accepted incoming supplier. Both actual wrappers are uninvoked; their dependency cone must compile before they are treated as established. Independent current-source peer review passed907/0, with unchanged subject sources.

## Shared return refinements

The actual source-only early-return composition a43ccaa3 restricts each allowed base to prefix[17,3,1]or[17,3,6]. Source868a2c70 further restricts fourth x in[17,3,6,x] to{0,1,2,10,11}. Source95d4c652 then refines row76prefix[1,2,0,4] fifth to{1,3,4,10,12,13}, excluding the previous candidates2 和11; row77prefix[3,2,4,8] forces H79cut4=0. These are prospective actual consequences with explicit uncompiled status.

The third15 fifth core93b86d5a is Lean-verified. Its actual wrapperabc8a0f4 和 low-return wrapper2dea30ca remain uninvoked; the latter leaves fifth{10,11,12,13,15} 和 nextbase[17,3,6]. Runtime also accepted LatePrefixBoundary, PrefixNextBaseTransport, the repaired late-four algebra, 和 the direct-import-corrected PairPullback, reusing accepted dependencies.

## Original evidence

Original equations7f495094 timed out after1200.195844s, with empty stdout/stderr, zero audits, 和 no object. No declaration location or failure cause is inferred. Replacement2c1c has the identical public theorem, imports, options, 和 audit, with eight private lemmas that isolate arithmetic contexts. Both complete sources 和 both original receipts are retained. The two earlier OOM originals463e879d 和1cfe3a48 are also retained. The450345 observer correction recognizes its fourth empty-axiom audit; it does not recompile the source.

P196, actual196 entry, originalN12, 和 W20 Construction remain UNDECIDED. This checkpoint narrows a conditional carry frontier; it is not a global proof.
