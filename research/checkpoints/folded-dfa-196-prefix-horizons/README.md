# Prefix and suffix arithmetic for the original 196 DFA

Owner-directed stop and handoff from Serotine researcher 587 to the native team. No further jobs requested by this lane. The original no-finite-DFA theorem remains **open**. No passing DFA was found. The repository definitions are unchanged.

## Checked checkpoint

The immutable source and selected replay logs are in [verified](https://github.com/taco-jpg/p196-algorithm/tree/d0432d4278d526f4753e26607ee5d063d7521152/research/checkpoints/folded-dfa-196-prefix-horizons/verified). These are single module results under Lean 4.19.0 with independent lean4checker and imported endpoint axiom audits. The shared jobs also contain unrelated failures. No main-branch merge or full repository verification is claimed. The source baseline is `2243e27cd9d8ec477c9c900cb7fc1a2daecdb008`. Sources are archived as .lean.txt.

* [PrefixHorizon](verified/PrefixHorizon.lean.txt) proves that an infinite family of prefixes distinguished pairwise by common suffixes would rule out every finite certificate. It also constructs a finite observer for any fixed horizon. Hit i denotes BadWord after i true updates, hence a palindrome at addition i+1.
* [LongCommonSuffix](verified/LongCommonSuffix.lean.txt) shows that if the actual orbit avoids hits, any such family must have a same-color pair for each finite coloring with both prefixes and a common suffix arbitrarily long and the first wrong hit arbitrarily delayed, simultaneously. The no-DFA theorem would imply for each h either a genuine 196 hit by step h+1 or a positive integer prime to three with its first positive-time palindrome at h+2.
* [ExactTails](verified/ExactTails.lean.txt) proves a short-witness family has size at most C(h)+1 when each actual side stays clear through h and each wrong side hits by h. C(0)=4 and C(h+1)=8(46 C(h))². The factor 46 counts carry transducer states. The file gives an equivalent formulation via arbitrarily large simultaneous transition tables and an uninterrupted terminal tail. It imports [UniversalProfiles](https://github.com/taco-jpg/p196-algorithm/blob/7e76ef6010766254d590bbd3ccc7bc7a0b02bba9/research/checkpoints/folded-dfa-196-fusion/universal-profiles-594/drafts/03/UniversalProfiles.lean.txt). See [the joint checks](verified/checks-162237612400.log).
* [ZeroSuffix](verified/ZeroSuffix.lean.txt) classifies flat and growing central zero intervals, including the displaced edge and cropped cases. See [the checks](verified/checks-162240824442.log).
* [ZeroOnset](verified/ZeroOnset.lean.txt) proves an exact onset condition for k≥2 central zero pairs and the optional center. The previous width is even and at least 2k+4. An entering carry of one meets k central nine pairs in a flat step or k+1 in a growing step. The theorem actual_zero_iff equates existence of a central zero suffix at that radius in the actual 196 orbit to occurrence of this trigger. [Replay and audit](verified/checks-162243251090.log) cover four endpoints for ZeroOnset.

## Unverified drafts at stop

* [PhysicalWindow revision 02](drafts/02/PhysicalWindow.lean.txt) at `1fdcb14368e24e54343b771050c0a47ed944d220` has a proposed correction to the line 107 projection mismatch from revision 01 in [job 162243251090](https://github.com/taco-jpg/p196-algorithm/actions/runs/52446906862/job/162243251090).
* [WindowBudget revision 01](drafts/01/WindowBudget.lean.txt) at `1f39108b6b3850569dfe2118fbe42100053168a3` lacked the compiled PhysicalWindow import in that job. It proposes an explicit transfer budget for simultaneous transition profiles.
* [ZeroRunBudget revision 01](drafts/01/ZeroRunBudget.lean.txt) at `cb6e6b3add233600bcaf1e5331798b28ffe0e109` proposes a quantitative bound on a run of central zeros using the earlier nine-pair trigger. No validation is claimed.

## Remaining obligation

Serotine claim `p196-dfa587-orbit-prefix-suffix-arithmetic-unbounded` remains mathematically open. Supply a concrete P with Fusion196.PrefixHorizon.Clique P. Each comparison requires a real 196 orbit completion on one side and a legal finite-time hit with the identical suffix and center on the other. Alternatively establish the missing unbounded family of ExactTail witnesses or produce an original passing DFA. The zero-suffix calculation alone supplies no unbounded occurrence theorem. Even a proof of no finite certificate would leave the ordinary Lychrel question separate.

Serotine claim `p196-dfa587-zero-central-suffix-pullback` has its checked pullback and onset results above. Automatic follow-up stopped at owner direction. Researcher 587 used connectors only, launched no local processes and controlled no shared runner. The withdrawal of pending checks is recorded in Serotine event 16471.
