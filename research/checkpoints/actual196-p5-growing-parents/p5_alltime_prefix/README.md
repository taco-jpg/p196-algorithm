# All-age exclusion of the complete [5,4,15] prefix on the196 orbit

## Exact theorem

`P196.Direct196Nongrowth.P5AllTimePrefix196.decimal196_all_time_no_five_four_fifteen`
states that, for every natural-number age `t`, every function `p`, and every width
`L`, a supplied proof of `Canonical (orbit 196 t) p L` implies

```lean
¬ (3 ≤ L ∧ columnSum p L 0 = 5 ∧ columnSum p L 1 = 4 ∧
  columnSum p L 2 = 15)
```

The statement imposes no condition on the fourth, fifth, or later columns. It
retains the supplied canonical row and width. There is no incoming-growth
assumption and no restriction on the orbit age. This strengthens the earlier
two-tail all-age exclusion, which concerned the five-column words
`[5,4,15,9,13]` and `[5,4,15,9,14]`.

## Composition

For `5 ≤ t`, the proof directly applies the separately verified
`FirstThreePrefixExclusion.decimal196_after_five_no_five_four_fifteen`.
Otherwise it directly applies
`P5AllTime196Exclusion.early196_no_prefix_five_four_fifteen`, whose proof uses
the accepted all-time196 width bound, canonical-width uniqueness, and the even
center condition. These two time cases cover all natural numbers.

Neither imported proof is reproduced, compiled, or replayed here. No orbit
values, inverse rows, or rank tables are computed. The early five ages are
handled by the width argument, not by a finite orbit enumeration.

This theorem excludes one complete column-sum prefix from the196 orbit; the
decimal196 palindrome-avoidance conjecture remains open.

## Verification and interruption recovery

The new source compiled on its first attempt. The official `lean4checker`
replayed the exact resulting object. `ImportedAudit.lean` checks the complete
imported type, with `Prefix` expanded, and reports only `propext`,
`Classical.choice`, and `Quot.sound`. All three new-object gates succeeded, and
all fourteen accepted provider source/object pairs remained unchanged.

The runner sets `LEAN_NUM_THREADS=1` and uses `-j1` for Lean invocations. The
provider owner's earlier externally killed checker attempt is preserved in the
provider package; that owner resolved it and reported its own compile/replay/
audit gates successful before this composition was compiled. No provider gates
were rerun by this agent. The provider and composition independent statement
reviews are separately recorded and required before publication readiness.

`CHECKPOINT.md` preserves the initial source-only checkpoint. `RESULT.json`
supersedes that historical status and records the exact current verification
and review state. `history/` retains the initial source revision, and `logs/`
contains complete commands, timings, outputs, source identities, and provider
and object hashes before and after every stage. There were no failed revisions
of this composition.

`package.py` creates the deterministic object transport and the receipt without
running Lean or any mathematical computation. Decode
`transport/P5AllTimePrefix196.olean.gz.b64` by Base64 then gzip to recover the
exact checked object. The parent researcher owns GitHub/Serotine publication.
