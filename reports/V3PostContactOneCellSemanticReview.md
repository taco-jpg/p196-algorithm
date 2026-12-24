# V3 post-contact one-cell semantic review

Status: semantic/API review PASS; compilation and kernel replay of this module remain pending.

Reviewed exact Git blob `50e5d697f55b0df9a8e144c76c5b02f7a466aca3` for `lean/P196/V3ProtectedFront/PostContactOneCell.lean`. Its five generic endpoints are byte-identical to `c6edac86b84cd4f50d8fda4e15d1994726d57870`; the sixth endpoint is the original-source specialization. The imported prefix cycle is the unchanged `PostContactClockAbstract` blob `5c644140b6790bb0102df4321edeee383cfd94cc`, compiled and officially replayed in gate26 at `05fc4a27765577a4c18ae25fcbf790d73f02df1e`.

## Finite certificate and indexing

The rank table has 24 rows of 19 entries: 456 states, maximum rank13, and phase-zero maximum3. `PhaseCheck` quantifies over both new-cut inlet bits, giving 912 labelled branches. It checks readiness, output length38, the actual normalization exit, and strict rank decrease whenever the first37 output coefficients match the prescribed next cycle row. The target rank uses coefficient37 of that same output. No coefficient-period24 premise is imposed, and the old prescribed 37-cut inlet list is not used to filter new-cut inlets.

## Physical one-step correspondence

`source_extension` extracts coefficient37 from the actual symmetric `sourceWord N`. The explicit width premise76 supplies two nonoverlapping 38-cell exterior blocks. `pal_split` then produces the complete mirrored frame, preserving the full centre; the extra coefficient is bounded through the actual source-word bound.

`ordinary_rank_descent` invokes `branch_factorization` on that actual complete frame. The resulting new-cut inlet is the one selected by normalization of its full bounded centre. `word_iter_actual N 1` connects the full raw daughter to `sourceWord (step 10 N)` without a time shift. The next prefix hypothesis identifies the first37 output cells, while `gv_append_left` identifies actual coefficient37 with coefficient37 of the same output. Thus the finite target rank is the actual successor rank, not an independently reassigned boundary value.

## Horizon and original-source specialization

`source_fit_orbit` propagates width76 by the existing actual digit-length step law. The rank induction retains every intermediate actual prefix and yields T<=13, or T<=3 at the named cycle entry. The contradiction endpoints therefore give a failed prescribed prefix at some ordinary transition1..14, or1..4 at entry. These bounds concern edges; the initial prefix is included separately.

`original_cycle_fails` starts from the existing exact canonical source capture. `protectedPrefix_length` supplies a captured prefix of at least80 cells, so the initial width is more than sufficient for the required76. Width monotonicity supplies the same fit at arbitrary `start`; positivity is retained. `orbit_add` then preserves the exact original ordinary time `start+t`. The premise is only a later actual visit to one displayed row; the theorem does not assert that any such visit occurs.

## Scope

This excludes sustained following of this particular 24-row prefix cycle with one coherent actual boundary coefficient. It does not prove global clock failure, source-family nonpalindromicity for all time, or P196. The previously found 37-cell prescribed-inlet cycle remains a correct relaxed witness; this extension explains why that witness has no sufficiently wide ordinary realization lasting the stated number of edges.

Review performed by `/root/runtime_audit` from exact source, existing APIs, and finite table/index shape checks. No new graph census, build, verification run, or ref mutation was performed for this review.
