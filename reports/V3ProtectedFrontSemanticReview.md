# Protected rec0 source/prefix semantic audit

Status: independent semantic review PASS. Compilation, official kernel replay, endpoint audit, 和 publication remain with root. Reviewed tree: 0a645800fdaf79716708bb93ee7acd485c3d5927.

Reviewed paths under lean/P196/V3ProtectedFront/: Window.lean (blob101b6b9036409e15f01bed39ce1f33e1b1180e58), PrefixLift.lean, PrefixPreservation.lean, SourceCapture.lean. The exact imported statements in P8SharpShield/Prefix.lean, P8UniversalPump/Actual.lean, P8UniversalPump/Iteration.lean, 和 MultiCounterJunction/NoGoRAA.lean were also inspected. No duplicate numeric census was run.

## Raw/ordinary alignment

wordStep P = pairs(digits 10(val 10 P)). An arbitrary raw P need not already equal its actual pairword. Window.raw_word_is_actual gives the exact shift:
wordIter(n+1) P = sourceWord(orbit 10(val 10 P)n).

Thus N=val(raw phase4 source) has its ordinary time-zero sourceWord at raw phase5. The captured state is(5,19,9,8+c), potential23. Potential18 belongs to the unnormalized raw phase4 frame; its alignment edge is not an ordinary reverse-and-add time step.

## Literal arbitrary-width lift

PrefixStep retains bounded coefficients, nonemptiness, overflow-zero leading-digit canonicality, 和 both inward high-carry cases. prefixStep_sound supplies a complete wordStep equality with bounded middle, including empty or nonsymmetric original middles.

PrefixLift compares that one-tile equality with actual_pair_step at reserve1, then identifies nextCore through template_injective_core. This is literal list cancellation, never numeric-value injectivity. actual_pair_step at reserve a+1 then lifts the same bounded daughter middle to every positive outer width. Its one removed tile is regrouped into the protected prefix exactly.

## Physical carry 和 preservation

ordinary_rooted_window directly instantiates NoGo.local_window_step, retaining positivity, actual source prefix/window, first-half fit, 和 actual full-word normalization clock. actualHigh normalizes the actual lower prefix, actual window, 和 actual central segment. Its use as reverse inlet therefore retains the physical carry. actualHigh_le derives its binary bound from canonical digits.

prefix_previous anchors the previous symbol at the39-cell cap, including the cap/tile boundary. This matches the state's start=(residue+18)%20 convention.

PrefixPreservation checks two correct periodic cells beyond the cut. checked_zero handles zero complete tiles; checked_one plus PrefixLift handles every positive width. The resulting whole frame preserves exactly the next-phase prefix before the window.

ordinary_prefix_preserved uses sourceWord(step10 N)=wordStep(sourceWord N) through step_eq_val_pairs. frame_clock derives the actual full-word carry by normalizing the bounded middle, then checking both possible exits through the reversed cap. It still requires that literal cap frame.

## Exact initial geometry

original_value_capture covers exactly U0++[16,4,7] (c=0) 和 U0++[7] (c=1), with arbitrary neutral/inner reserves 和 every positive outer reserve. This source family is narrower than OriginalTerminal15's arbitrary-original-prefix class.

The actual pairword is frame(protectedPrefix a c)D. Let L=39+20*(a+1)+21. The four-cell window starts at x=L-4=39+20*(a+1)+17. Its first two cells are periodic residues17/18; its next values are9 和8+c. The first defect is at x+2, residue19: value9 differs from phase5 bulk value10. The neighbor8/9 matches the two certified phase5 seeds.

The initial half-fit follows from the literal actual frame:
length(sourceWord N)=2*L+length D=length(digits10 N).
Therefore x+4=L≤length(digits10 N)/2, including D=[]. No fresh reserve is needed. The reviewed files provide the frame/length ingredients; the physical Capture module still must expose the half-fit, first-defect, 和 clock instantiations in Lean.

## Finite scope

These four files establish source capture 和 prefix preservation, not a complete captured trajectory. The next composition must prove the actual first-defect update 和 retain its window geometry.

A positive terminal boundary cannot be inferred merely from absence of earlier contact at t<T. Trace keeps that terminal premise explicit; its Nat-position corollary uses automatic boundary0, while its positive-boundary variant permits contact at t≤T.

The potential23 finite budget 和 conditional no-240-three-tile-return result require the complete Follows trace. This audit supplies no universal capture claim, no claim about arbitrary original prefixes, no post-contact dynamics, 和 no P196 verdict.
