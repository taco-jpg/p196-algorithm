# Independent semantic review: actual post-contact evolution and finite safety

Reviewed exact sources:
- AfterContactData.lean: ec5e52d6b7b744b9c72e882032dcdd1b4521f282
- AfterContact.lean: 97fbd004375682126092cb6504db588bff126c5d
- FiniteSafety.lean: aedbe3647f4f740ef1b00db2bc54b837e6bc0070
- Safety.lean: 70f6563446d6691c7e0b209a4c5206d5fbb301b1
- Existing foundation: P8SharpShield.Prefix.branch_factorization, unchanged.

Semantic review: PASS. This report is not a Lean compilation or official replay receipt. The parent-owned canonical gate23 was still in progress when the review was written; no second gate or finite-state computation was run.

## Ordinary time and source binding

Let N0 be SourceCapture.originalValue neutral (a+1) inner c and C0=88*(a+1)+79. The checked source construction evaluates a raw phase4 word; the actual pairword sourceWord N0 is at phase5. ExactContact supplies a frame for sourceWord(orbit10 N0 C0), not for the value of that pairword. Its prefix is exactly cap4++[1,9].

AfterContact.word_iter_actual has the correct orientation:
wordIter t (sourceWord N) = sourceWord (orbit10 N t).
Its induction uses step_eq_val_pairs once at each successor. Consequently an eight-step raw calculation started at the actual contact pairword gives exactly eight further ordinary steps, with no extra normalization or time shift.

## Post-contact transition scope

The supplied levels contain1,2,4,4,8,9,18,19,38 prefixes. Each transition checks both inward bits and the complete Ready condition, including the canonical high-end guard in the zero-overflow case. level_step invokes the established branch_factorization, whose port is the actual normalization exit of the complete bounded center. Checked closure covers that actual port; no favorable carry or continuing old clock is selected.

At level8 the complete frame has an in-bounds coefficient38 equal to0 or9, while its first38 coefficients agree with cap4. The old cap coefficient38 is1. ChangedCap now explicitly includes38<length, so the zero alternative cannot arise only from an out-of-bounds default. The resulting ordinary cap-change time is C0+8=88*(a+1)+87. Neither the statement nor this review asserts the first cap change occurs exactly eight steps after contact.

## All three FiniteSafety endpoints

original_nonpal_through_contact covers every T<=C0. For T<C0 it consumes the actual Reached observation and Safety.view_nonpal. At T=C0 it consumes the actual contact frame and Safety.contact_nonpal. Both safety adapters concern the same ordinary integer N, not step10 N or val10(sourceWord N).

contact_safe_eight starts from a positive ordinary integer N with its actual contact frame. The center bound is recovered from sourceWord N. prefix_iterates retains a complete frame at each t<=8; word_iter_actual turns that exact equation into a frame for sourceWord(orbit10 N t). The finite level_has_odd witness is an actual member of that frame. Safety.source_odd_nonpal reuses Agent101.even_digitPairSums_of_reverse_eq to exclude palindromicity of orbit10 N t itself. The later loss of the old literal cap does not invalidate this independent odd-coefficient witness.

original_nonpal_through_cap_change splits at C0. In the later branch it writes T=C0+(T-C0), uses the ordinary orbit_add theorem, and applies contact_safe_eight at delta=T-C0. The bounds give1<=delta<=8. The contact integer's positivity is supplied by orbit_pos from the original positive source. Therefore every T<=88*(a+1)+87 is covered, including both endpoints.

The complete result is finite and source-bound, for the two stated original families with positive outer reserve and arbitrary natural neutral/inner parameters. It proves nonpalindromicity throughout the stated finite interval. It does not assert all-time avoidance, ancestry from the starting number 196, exclusion of arbitrary W20ScalarT240 caps, or resolution of P196.
