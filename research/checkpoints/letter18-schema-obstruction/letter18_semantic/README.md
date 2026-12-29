# Semantic finite-horizon obstruction for letter18 insertion

**Lean4.19.0 checked; both new modules replayed by lean4checker.** Decimal196
P196 remains unresolved. The new adapter reuses the established run-persistence
theorem in `P196.Agent1Pr104Repair.DecimalSafeRuns`; no new persistence proof
is claimed.

## Exact statement

Retain any fixed folded prefix `pre`, complete suffix `suf`, center `c`.
The new definition is

```lean
inserted pre suf c m = ⟨pre ++ List.replicate m 18 ++ suf, c⟩
```

Every ordinary decimal integer canonically realizing this exact folded word
has the following properties:

1. If `1+2*R ≤ m`, its positive iterates1 through`R+1` are nonpalindromic.
2. A palindrome at time`t+1` requires `m ≤ 2*t`.
3. There is no fixed bound`R` that produces a palindrome at some time1
 through`R+1` for every sufficiently long insertion at this same cut.

The third result quantifies over arbitrary canonical realizations for each
insertion length. It does not assume a particular transducer-loop certificate,
search implementation, or proof format. The first two results retain the
entire word and both the exact canonical-width and full-column representation
hypotheses.

For an actual196 folded input, split its paired half at the desired cut to
obtain `pre,suf`; retain its actual center. The result applies to every
canonical realization of each resulting substituted word. It does not put
those substitutes on the original196 orbit. No all-time safety result,
transition18 noninjectivity, or positive DFA certificate follows.

## New Lean endpoints

Namespace: `Fusion196.Inserted18`.

| Endpoint | Role |
|---|---|
|`inserted_width_bound`|The inserted block fits inside the full physical width.|
|`inserted_columns_eighteen`|Every coefficient in that block equals18.|
|`inserted_hasRun18`|Exact adapter into the existing run predicate.|
|`realization_safe_prefix`|Safety of every represented integer through the specified positive horizon.|
|`palindrome_requires_short_run`|Quantitative lower bound on any terminating path.|
|`no_uniform_bounded_termination`|Exclusion of every uniform bounded-time insertion family.|

`Inserted18Columns.lean` imports the established folded-word core.
`Inserted18FiniteHorizon.lean` imports that new adapter plus the exact existing
`DecimalSafeRuns` module. `Audit.lean` checks all six complete public types
and prints all six axiom sets. They contain only `propext`, `Classical.choice`,
`Quot.sound`.

## Actual verification

The new source compilation exited0. The independent command

```sh
lean4checker -v Inserted18Columns Inserted18FiniteHorizon
```

replayed both new modules and exited0. The imported type/axiom audit also
exited0. Actual commands, elapsed times, source hashes, object hashes, logs
are preserved in `compile.json`, `verification.json`, their corresponding
stdout/stderr files.

`DecimalSafeRuns.olean` was absent from the available caches. The unchanged
established source, SHA256
`0224db0f66a10461a5333b2fdddcd810fb4351331b51254123a01fd1213465a6`,
was compiled once successfully into an isolated cache, using the existing
Foundation object. This was dependency restoration, not a new mathematical
result. The exact record is `dependency-restore.json`. Its initial invocation
failed before compilation because the isolated module root did not yet link
the existing Foundation object; that failure is preserved. The first checker
launch could not find `lean` on PATH; its original failure is also preserved.
The successful launch used the pinned Lean4.19.0 binary directory.

The source development also corrected a reserved identifier `prefix` to
`pre` and replaced unavailable tactic `by_contra` with an explicit case split.
There are no remaining Lean errors. No full-repository gate or main-branch
integration is claimed by this standalone checkpoint.
