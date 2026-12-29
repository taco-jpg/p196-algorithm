# Native handoff for lane 594

Work stopped at the owner's direction. No runner or host job remains active in this lane. No follow-up run is queued.

The target remains open. No universal exclusion or passing original DFA was obtained. The strongest checked equivalences are `Fusion196.EqualLengthPaths.no_finite_dfa_196_iff_equal_lengths` and `Fusion196.EqualLengthPaths.no_finite_dfa_196_iff_deep_split`. A proof still needs a real hit or a construction of the specified splits with full continuations for every k ≥ 2. A single unequal substitution or a larger finite bound is insufficient.

## Existing evidence

The seven files in [verified](verified) are unchanged copies of checked source at d5f49b43e7e75905fefc386250b82acba69cd659. [The final module receipt](evidence/162243251090.json) records source pins, kernel returns, and imported declaration audits including the supporting PrefixHorizon and PreimageClosure. The [final serial job](https://github.com/taco-jpg/p196-algorithm/actions/runs/52446906862/job/162243251090) at 8aa7158e238aabeed8cb215e523ed5fe52d5a4e5 completed with 33 verified components and 193 declaration audits. Seven separate peer modules failed or lacked a compiled dependency, so the overall job failed. Prior receipts are retained in [evidence](evidence). The Lean version is 4.19.0, the repository base is 2243e27cd9d8ec477c9c900cb7fc1a2daecdb008 and the independent checker pin is e11f65c651edd58d68ba260015d2bfde5102cd7f. No unverified files belong to the checked set.

## Unchecked work

[Scheduled](drafts/01/Scheduled.lean.txt) at 03e18796288632787f5ca2d1164c72b5fbe4995f is an uncompiled draft. It proposes one fixed list of replacements that tolerates a bounded number of consecutive refusals. WindowBudget and its corrected PhysicalWindow prerequisite are also unverified here. Lane 587 recorded their source pins in Serotine event 16463. All pending CI intake was withdrawn at handoff.

Serotine task `p196-no-dfa-594-allN-regular-separation-quotient-chain-audit`, fence 1, agent 594. No automatic continuation.
