# Private bind decomposition of the fourth-column classifier

## Preserved statement

The only public endpoint remains `OuterElevenNineFourthColumnClassifier.candidate_support`. For the original `x : Fin 19`, `code : Fin 512`, `u : Nat`, 和 `candidate x.val code.val = some u`, it concludes:
`x.val ∈ {2,4,6,8,9}` 和 `u ∈ {4,5,6,7,9}`, expressed by the same literal disjunctions.

The original five public definitions/declarations `Quad`, `cut`, `step`, `withPrefix`, 和 `candidate` are byte-identical. The complete public binder/conclusion text is213UTF-8bytes after its leading indentation is removed; the unchanged639-byte imported audit contains exactly those bytes. No hypothesis, terminal guard, clock, result, bound, import, option or axiom query changed.

## Actual failure and the scope of this repair

Root's original run51755770285/job159999056372/head d0b9d359 compiled the17052-byte source6a31. Its sole stage was interrupted at1199.395782328seconds. Returncode was-9, `interrupted=true`, `timed_out=false`; the recorded failure includes signal15 and an integrity assertion. The stage log was empty. All four new object hashes were null, and the three downstream modules never started. The saved full original evidence was read back with exact file/log hashes; no original job log or artifact was fetched again.

The empty stage log cannot locate the declaration which consumed the budget. This repair therefore makes no measured bottleneck claim. The source contains a whole-candidate decidability/classification path and a long proof which repeatedly destructures a nested Option continuation. Those are the structural expansion sites changed here. Actual performance remains a native-verification obligation under the unchanged limits.

## Original computation, named continuations

The nine new private `runAfterZero` through `runAfterEight` definitions name suffixes of the existing candidate program. Each definition contains one original transition. The first six retain the corresponding full prefix guard. The last definition retains all four original terminal inequalities.

`runAfterSix` passes the actual `q6.d` to later continuations. It does not replace this return value with an independently selected coefficient. The private equality `candidate_run` is proved by `rfl`: expanding the named definitions gives the original candidate program with the same bind order, rows, cuts 和 captured return value.

## Extract one checked transition per proof

`checked_bind_scalar` reuses the unchanged `checked_bind_some` helper. That helper supplies the actual successful intermediate Quad, its three exact prefix equalities 和 its continuation equation. Constructor elimination replaces that same Quad by `⟨a,b,c,d⟩`; no arbitrary inverse row is introduced.

Each new `runAfter..._rows` theorem exposes one bind, applies that existing bind rule, 和 calls the already established suffix theorem. There is no arithmetic search in these proofs. The nine private `RowsFrom...` predicates preserve every original `step` equation with the same `cut code k`.

At row8, the original successful terminal check supplies all four inequalities. The proof retains only its third/fourth inequalities, exactly as the former proof did; the candidate hypothesis still checks all four. The final equality is `x6 = u`.

Consequently `candidate_rows` produces the same six scalar rows, the same last three Quads, the same nine edge equations, the same two used terminal bounds 和 the same return equality. The main proof now opens these named existential relations rather than repeatedly unfolding the entire Option suffix.

## Reuse all arithmetic

All29 existing private arithmetic/transport helper blocks remain byte-identical. In particular, the six prefix emission lemmas, `tail_support`, the actual carry-bit bound, 和 all modulo/window lemmas are unchanged.

The exact existing36-argument application of accepted `six_recurrence_support` is unchanged. Its input rows and six cuts come from the extracted original candidate. It supplies the initial support and `x6 ≤ 9`. The unchanged `tail_support` then applies to the same q7/q8/q9 and restricts x6 to4/5/6/7/9. The original return equality transports that conclusion to u.

The original private `Classified`, its unused decidability instance, 和 `classified_all` are removed. The public proof directly applies the scalar theorem, obtaining `x.val ≤ 18` from `Nat.le_of_lt_succ x.isLt`. It contains no arithmetic tactic.

## Evidence and remaining obligations

`SOURCE_DELTA.json` records all five exact positional replacements, whole forward/inverse reconstruction 和 hashes of unchanged helper blocks. `AUTHOR_VALIDATION.json` records34 executed byte/type/evidence checks. `verify_source_delta.mjs` reproduces the textual reconstruction checks without invoking Lean.

`PROVIDER_BINDINGS.json` binds the genuinely accepted57eeb SixRecurrenceSupport source, original1737784-byte object and original standalone receipt intake9da522. The old review's historical959 source reference is retained only as provenance; it is not an accepted dependency. No accepted proof is recompiled here.

The new22097-byte source and unchanged639-byte audit are source-only. Independent review, strict Lean compilation, official same-object replay, expanded-type checking 和 actual axiom output are still required. No new native workflow, provider build, payload download, limit change or table enumeration was performed. P196 remains unresolved.
