# Prior119 FirstHit1: exact source/API review

**PASS for the source/API boundary; native verification remains pending.** This review covers only complete119_first_hit_prior_classification from immutable6a917a6c490a4d2b7d25eab24fd90975665f0124. It found no concrete statement, premise-preservation, field-projection, or classifier-call gap requiring a source change.

Source: OuterElevenNinePriorFirstHit.lean.txt,3049B, SHA25610a2cd9b5d17fdd25b9a952be025416634390938d6ebbbe32e8e7570c15a35ec. Imported harness: FirstHitImportedAudit.lean.txt,2920B, SHA25681d855baa0f1e24bc5ec7b045d0635d0340c24992a80f9a17c056aa382c704ad.

[Immutable FirstHit1 source](https://github.com/taco-jpg/p196-algorithm/blob/6a917a6c490a4d2b7d25eab24fd90975665f0124/research/checkpoints/serotine95-outer11-nine-prior-clocks/sources/OuterElevenNinePriorFirstHit.lean.txt). The original source identities 和 exact types are retained in [firsthit_review.json](firsthit_review.json). No source was changed.

## All13 exported fields

The result contains twelve unchanged supplied premises 和 one new conditional refinement. The original StrongEntryProfiledRun remains an entire field; retaining it preserves all its nested fields, including every sibling condition.

| Field | Supplied premise / role |
|---|---|
|1. original|hold; StrongEntryProfiledRun t L k W d e g|
|2. late|ht; 110 ≤ t|
|3. canonical_final|hcan; Canonical (orbit 196 t) d L|
|4. no_earlier_palindrome|hfirst; ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)|
|5. final_palindrome|hpal; Palindrome (orbit 196 (t + 1))|
|6. final_carry|hz; carry (columnSum d L) L = 0|
|7. final_low|hlow; ∀ i, i < L → columnSum d L i ≤ 9|
|8. k_positive|hk; 1 ≤ k|
|9. k_bounded|hk4; k ≤ 4|
|10. incoming|hg; Canonical (orbit 196 (t - k)) g W|
|11. incoming_carry|hov; carry (columnSum g W) W = 1|
|12. subsequent_carries|hlater; ∀ s, t - k < s → s ≤ t → ∀ (a : Nat → Nat) (A : Nat), Canonical (orbit 196 s) a A → carry (columnSum a A) A = 0|
|13. prior119|new classifier call; k = 3 → columnSum g W 0 = 11 → columnSum g W 1 = 9 → Earlier119Clock t W g|

The imported typed example exports those same13 fields in order. It expands Earlier119Clock 和 CanonicalClockCases fully; it does not discard hidden profile or first-hit assumptions.

## Exact time 和 width binding

| Row | Digits / width | Actual196 time when k=3 |
|---|---|---|
| U | u,A |t−6|
| T | v,B |t−5|
| R | r,C |t−4|
| Incoming Q | g,W |t−3|
| Postgrowth S | e,L |t−2|
| Final source | d,L |t|
| First palindrome | ordinary orbit |t+1|

The classifier premise is columnSum g W 0=11 和 columnSum g W 1=9. It does not replace this with a condition on columnSum e L. The original.entry.incoming_width field retains W+1=L; original.entry.incoming_columns retains equality of every physical output column with the same e,L.

Under k=3, incoming_carry supplies the1 at t−3. subsequent_carries retains zeros for every canonical source at t−2,t−1,t. The same literal history is also retained through original.entry.full.profiled.run.zero. Thus the full future1000, hfirst through t, 和 hpal at t+1 remain in the complete tuple. Earlier119Clock by itself is only the prior restriction; no future information is silently inferred from that narrower definition.

## Existing nested profile information

The complete retained path is original.entry.full.profiled.run, with positive/start/width/actual/zero/final_columns. The earlier_high, final_low, two, 和 three fields remain at original.entry.full.profiled; terminal_guard remains at original.entry.full. The original incoming width/columns, two_source, four_outer, four_gap, 和 StrongEntryProfiledRun.four are retained verbatim.

The correct EntryFrontier dependency is the short-bundle-002 file SHA694f6f5b290ecf8ce69bc2e14895f0ee09c52c6e857306e667258732e40f75b2, retaining NonfullB's2*m+9≤L. The older top-level source was not substituted.

## New implication 和 proof call

The new field activates only when k=3 和 incoming Q begins(11,9). It yields a necessary disjunction000/010/100 on the SAME U/T/R rows, with common bounds3≤A,4≤W. The heads are respectively(1,2,5),(7,14,5),(11,2,5); widths are respectively(B,C,W)=(A,A,A),(A,A+1,A+1),(A+1,A+1,A+1).

The proof fills fields1–12 directly from their supplied premises. It then introduces hk3,h0,h1, substitutes k, 和 calls actual196_three_preceding_clock_classifier t W g (by omega) hg h0 h1. After substitution, hg exactly matches canonical time t−3;110≤t supplies the required6≤t. No new predecessor or alternative orbit is selected.

The conclusion is necessary only. It asserts no realization, converse, iff, global branch deletion, or P196 verdict. The original global frontier definitions remain unchanged.

## Evidence 和 verification boundary

Five original provider files were recovered byte-for-byte from dd7e4c724003270a568657e489eaad1923d8496b into ../accepted_sources/. SOURCE_IDENTITIES.json records full paths, SHA256, Git blobs, 和 immutable URLs. These source/API reads do not rerun their accepted proofs.

FirstHit1, Canonical2, 和 the preceding core2 still require their owner-managed native acceptance. This review made zero native calls, zero solver calls, zero source edits, 和 zero remote writes.
