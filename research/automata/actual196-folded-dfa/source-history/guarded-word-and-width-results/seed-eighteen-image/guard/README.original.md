# Regular guard and the two seed cuts

**P196 is open.** This standalone extension uses the exact first checkpoint at 860d2cfba1bd5ed048e8dd5cea81adcdd3e9bf31. Its ten-file record is unchanged.

* `Seed18Guard.lean.in` gives a concrete six-state DFA. `seed_pass`, `accepts_image` and `filter_closed` prove acceptance of the seed and of every genuine folded successor, with the original `Closed` contract. The DFA handles centre 18 separately from a further pair 18.
* `Seed18Cuts.lean.in` proves that this DFA accepts `18^r · 7 · 18^s` with centre 18 exactly when r=s=0. For any seeded language satisfying this same restriction, `two_cut_distinct` and `neither_returns` exclude all positive letter-18 returns at the start and immediately after 7. Either inclusion in the guard or a one-parent requirement for every accepted nonseed word suffices.
* `Seed18Grid.lean.in` shows what an injective action of 18 in **any** seeded DFA would imply. For arbitrarily large positive periods p and q, every insertion with counts i·p and j·q is accepted for all i,j. Each lacks any physical parent. A match on the actual 196 orbit requires t=i=j=0. An unrestricted DFA may accept unreachable words, so this result leaves open whether its action of 18 is injective.
* `all_letters_under_guard` combines that distinction with the existing `Fusion196.Loops.forced_collisions` for 0 through 17. The extra hypothesis is `RespectsCuts`, explicitly retained for 18. No positive learner table is claimed.

## Reproduction

Use the first checkpoint instructions, then run in order Seed18Guard, Seed18Cuts, Seed18Grid. Use the same Lean 4.19.0 and official checker e11f65c651edd58d68ba260015d2bfde5102cd7f. Files in this folder are excluded from the active build.

For each module M after copying the .lean.in source and audit to scratch .lean names, run

```sh
lean -j1 -o "$M.olean" "$M.lean"
lean4checker -v "$M"
lean -j1 "${M}Audit.lean"
```

The three new modules compiled, passed default kernel replay on the same objects, and passed all twelve imported theorem audits. Only propext, Classical.choice and Quot.sound appear. Per-module receipt files preserve exact commands, hashes, exit status and output. The first two-cut proof needed definitional state rewrites and explicit false elimination. The five missing main dependencies Fusion, Orbit, Loops, NoReturn and Letters were restored once from exact unchanged sources, without replay. The first Fusion attempt failed on a shadowed import path, corrected by using one complete read-only provider tree. The original restoration logs are in provider-receipts.json.

These proofs are individually checked. Active registration, canonical catalog reconciliation and full repository validation remain separate.
