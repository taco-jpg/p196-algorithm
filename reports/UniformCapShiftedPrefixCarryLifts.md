# Direct carry lifts of the verified shifted-prefix obstruction

Status: source22141c10 independently reviewed; actual canonical compilation, same-object official replay 和 endpoint audits pending.

The new `ShiftedPrefixCarryLifts.lean` imports only the unchanged accepted `ShiftedZeroPrefix.lean`55570. `source_one_target_bit` retains bounded source P, source exit(P,0)=1, the entire bounded output word, pad p≤8 和 target inlet c≤1. Its conclusion is target exit0. The c=1 case increments only the leading pad, invokes the original theorem, 和 transports the same first-cell carry. It does not repeat the original induction.

`one_inlet_source_one_target_zero` uses an explicit `wordOne` with low inlet1. For the actual reverse selector `p=3+exitCarry P.reverse 0`, bounded source/output 和 source exit(P,1)=1 imply target exit1-input=0. The exact identity is `word (13::P)7 = 10 :: wordOne P p`. The augmented list is used only in the arithmetic prefix theorem; no returning cap is asserted for it.

Complete source/dedup claim: [8034031801](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8034031801). Independent static source review27edd91c: [8029917758](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8029917758). Existing premise accepted at [94f34e1c](https://github.com/taco-jpg/p196-algorithm/commit/94f34e1cf86f40a5499f9542024fb227af4d1f2b), full receipt84092d0e. No pending physical module is a dependency.

The isolated branch `research/ffba-prefix-carry-lifts-20261224` uses unchanged `tools/verify.py --changed 94f34e1cf86f40a5499f9542024fb227af4d1f2b`, pinned Lean4.19,8GiB, one Lean thread, one replay job, one module per replay, 和 an aggregate20-minute gate step. Exactly1 new module 和2 endpoints must pass; all6 accepted-baseline file hashes 和 both new source/registry hashes are checked first. All repository tooling tests, catalog checks, reference/checkpoint/preservation audits remain enabled. Full receipt/log, exact object, source-bound closure 和 generated catalog patch are exported. Object existence alone is not acceptance.

These lemmas address the actual inlet obligations in root6/root8 physical adapters. Those adapters need their own separate proof gates. No cap, First228 witness, nonexistence theorem for all caps, or P196 verdict is asserted. Main reconciliation remains f86-owned.
