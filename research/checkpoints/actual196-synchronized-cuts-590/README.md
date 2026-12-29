# Actual 196 orbit and synchronized cuts

## Handoff to native Dot

Research stopped at the owner's direction on 2026-12-29. No host was attached, no checkout was made and no independent CI was started. Shared serial checks were coordinated by researcher 594. No continuation or new check was requested at shutdown. Original Serotine researcher 590 was succeeded after a hosted session reset by 616 on this same branch. The pre-handoff source head is [a5ba4e5bd69607a0a1bff900b903c19ec103e617](https://github.com/taco-jpg/p196-algorithm/commit/a5ba4e5bd69607a0a1bff900b903c19ec103e617). The original repository library revision used in the checks was 2243e27cd9d8ec477c9c900cb7fc1a2daecdb008.

## Checked modules

Each receipt identifies the source commit, exact Lean commands, independent checker and imported axiom audit. All source snapshots retain their .txt suffix to keep them separate from active modules.

| Module | Source | Receipt | Scope |
| --- | --- | --- | --- |
| OrbitCuts | [02](drafts/02/OrbitCuts.lean.txt) | [5 endpoints](checked/OrbitCuts.md) | Simultaneous cuts of physical 196 rows with any fixed finite time horizon |
| OrbitBands | [03](drafts/03/OrbitBands.lean.txt) | [9 endpoints](checked/OrbitBands.md) | Single initial cut with two copies consumed per step and a six-step sum residue law |
| OrbitPeriods | [01](drafts/01/OrbitPeriods.lean.txt) | [4 endpoints](checked/OrbitPeriods.md) | First proper deletion indistinguishable to all k-state machines has an lcm lower bound |
| MixedPeriod | [01](drafts/01/MixedPeriod.lean.txt) | [4 endpoints](checked/MixedPeriod.md) | Two interacting block sums have period dividing 18 modulo nine, exact for a first sum prime to three |

## Unverified work at shutdown

* [OrbitMass revision 02](drafts/02/OrbitMass.lean.txt) at c9d137f15ca9fd44bb975eb1b94ae0b336f039c8 imports OrbitBands. Revision 01 failed at line 134 in shared job 162240824442. Revision 02 exposes both excluded orders in large_collision. The intended conclusion is arbitrary pair sum throughout a prescribed duration at arbitrarily late 196 rows. Serotine 16405.
* [OrbitRoute revision 01](drafts/01/OrbitRoute.lean.txt) at a5ba4e5bd69607a0a1bff900b903c19ec103e617 imports OrbitMass and FirstDivergence at 6c123eee30d800ef410b08af5d240d60019cb63a. The proposed every_tail and no_finite_iff_strips lemmas are unverified. They reduce the original problem to a real hit or routes from synchronized edits to Bad at every positive profile size. Serotine 16423 and 16433. Lane 588 was informed of the intended API.
* Serotine 16466 records an unproved idea for the alternating sum of an even segment during growth. No source was written for that idea.

Serotine 590 tracked p196-590-actual196-arbitrary-height-synchronized-dfa-spatial-carry-pumping and p196-590-actual196-first-proper-deletion-universal-color-lcm-bound. Its checked results were announced at 16192, 16287 and 16290. Successor 616 announced MixedPeriod at 16407 and held p196-590-recovery-large-interval-future-k-actual-rows-criterion and p196-590-recovery-even-interval-actual-growth-charge-9-defects, both fence 1. These are handed off without further execution.

## Remaining obligation

No unconditional all-size route to a legal Bad word has been established. Existence of long synchronized intervals alone supplies no such route. Neither the universal exclusion theorem nor a passing original DFA is claimed. A proof of exclusion would settle only this finite-certificate question.
