# Periodic spatial-three LEFT5 exclusion draft

## Current formalization boundary

This remains a **partial construction target**, not a completed width-five exclusion. The intended endpoint is `PeriodicCapReturn.LeftFive.no_left_caps684_width5`: for every cut `s < 3`, no original `LeftCaps 684 (fun t => tile t s) P` has `(P 0).length = 5`.

[The original draft intake](../research/checkpoints/f86-left-five-exclusion-draft-20261224/intake.json) records 171 proposed Boolean blocks, 361 roots per block 和 61,731 proposed kernel root checks, each using at most nine physical edges. These are planned certificate dimensions, not a successful finite-verification result. [The omitted-payload list](../research/checkpoints/f86-cap-structural-repair2-20261224/prior_attempts.json) excludes the nine numeric `LeftFiveS*H*` modules, final `LeftFive.lean` 和 `PeriodicLeftFiveExclusion.json` from this canonical intake.

[The two head lemmas](PeriodicCapLeftFiveHeadArithmetic.md) 和 the registered structural helpers now have exact source-bound canonical coverage in [the 43-module structural receipt](../docs/audit/history/structural_cap_696a4dd_report.json). [RootDomain.lean](../lean/P196/PeriodicCapReturn/RootDomain.lean) supplies the actual 683-to-0 tail pin, head domain 和 bounded middle. [LeftFiveCheck.lean](../lean/P196/PeriodicCapReturn/LeftFiveCheck.lean) supplies only the conditional `checked_reject` theorem, retaining `certificate s a = true` as a premise. [LeftFiveEval.lean](../lean/P196/PeriodicCapReturn/LeftFiveEval.lean) proves eager evaluation equivalent to the unchanged walker; it does not assert any rejection certificate succeeds. This subset is mapped by [PeriodicCapRootRestrictions](../lean/registry.d/PeriodicCapRootRestrictions.json).

A complete numeric certificate 和 final full-predicate exclusion remain outstanding. Earlier interrupted numeric attempts 和 the failed larger arithmetic prototype retain their observed outcomes; an exit `-9` is not assigned an unproved cause. No omitted proof is reconstructed, no census is rerun, 和 no shorter cap-row period or independent-carry assumption is introduced. The original draft note follows as history.

## Original packet note (retained historical wording)


Status: UNCOMPILED DRAFT; no mathematical result is claimed by this intake.
The intended final statement excludes the full physical 684-row cap predicate with root length5 for each of the three cuts.
The actual 683-to-0 edge supplies the existing checked root-tail pin.
Four complete initial edges restrict the first coefficient to8,17,18.
The proposed finite certificate uses the unchanged checked Dynamics.walk 和 full physical Accept specification.
Each of171 Boolean blocks checks361 root words for failure within nine edges.
No native census result, shorter cap period, or independent carry assumption is a premise.
All twelve new Lean sources require compilation 和 official kernel replay.
The failed larger Omega prototype remains separately recorded as failed.
No returning cap witness or P196 verdict is asserted.
