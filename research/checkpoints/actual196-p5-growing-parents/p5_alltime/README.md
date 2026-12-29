# Literal196 all-age exclusion for the two P5 target words

## Exact result

`P196.Direct196Nongrowth.P5AllTime196Exclusion.early196_no_prefix_five_four_fifteen`
excludes the symmetric column-sum prefix `[5,4,15]` from every supplied canonical
decimal representation of `Lychrel196.orbit 196 t` when `t ≤ 4`.

`P196.Direct196Nongrowth.P5AllTime196Exclusion.decimal196_all_time_no_p5`
excludes both `[5,4,15,9,13]` and `[5,4,15,9,14]` at every natural-number age of
the literal196 orbit. The statement retains the caller's canonical row `p` and
its width `L`; it assumes `5 ≤ L`, so each tested column is inside that row.

These are column-sum pattern exclusions. Neither theorem states that the196
orbit avoids every palindrome.

## Proof and dependency reuse

The early-age argument directly applies the already accepted
`DecimalWidthGrowth.numeric196_width_bounds t`. Its canonical width `W` satisfies
`2 * W ≤ t + 7`. Canonical-width uniqueness identifies `W` with the supplied
width `L`, so `t ≤ 4` gives `L ≤ 5`. The existing
`DecimalPrefixObstruction.prefix_width_ge_five` gives `5 ≤ L` under the proposed
prefix. Thus `L = 5`. The middle column, at index2, is15, contradicting the even
middle-column condition in the actual canonical row's admissibility theorem.

The all-age theorem splits on `5 ≤ t`. Its later-age branch directly invokes the
accepted `P5AfterFiveExclusion.decimal196_after_five_no_p5`; its earlier-age
branch uses the new width argument. No orbit values are computed or enumerated.
The general first-three after-five theorem is separately assigned to another
agent and is not reproved here.

## Verification and custody

The new source compiled on its first attempt with Lean4.19.0, one job,
`autoImplicit=false`, `warningAsError=true`, and `Elab.async=false`. The official
`lean4checker -v P5AllTime196Exclusion` replayed that exact object. An independent
imported audit assigns both public theorems to their full expected types, with
the prefix predicate expanded, and prints their transitive axiom dependencies.
The early theorem uses only `propext` and `Quot.sound`; the all-age theorem also
uses `Classical.choice`. There are no proof holes or custom axioms.

All accepted provider source/object identities are recorded before and after
each stage. No accepted provider is compiled or replayed. There is no new
inverse enumeration, rank propagation, or finite orbit replay. The object is
unchanged through replay and audit. The initial source snapshot, complete
commands, durations, stdout/stderr, and before/after hashes are under `history/`
and `logs/`. There were no failed source revisions.

`ImportedAudit.lean` contains the full public contracts. `run_stage.py` records
each new gate run and refuses to overwrite an existing tagged source snapshot.
`package.py` assembles a deterministic compressed object transport and
`RESULT.json`; it does not execute Lean or any mathematical computation.
`transport/P5AllTime196Exclusion.olean.gz.b64` decodes to the verified object.
The parent researcher owns GitHub/Serotine publication and the remote checkpoint.

Independent read-only statement review is recorded in `STATEMENT_REVIEW.md` and
`STATEMENT_REVIEW.json` when available. Those review files are bound to the
exact source revision in `RESULT.json`.
