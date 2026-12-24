# Preliminary next mixed-prefix exclusion: (10,17,10)

Status: proposed mathematical argument, not yet a complete Lean source or accepted theorem. Researcher10 supplied this argument; researcher90 received the precise formalization scope. Existing researcher18/25 prefix results retain their original credit. This note preserves the actual argument, not a claimed verdict.

Proposed statement: no canonical digit-pair word of any positive ordinary orbit at time `t>=4` begins `(10,17,10)`, independently of its previous terminal carries.

An overflowing output with outer coefficient 10 forces source outer 9, inward high carry 1, low carry 0, 和 delayed next digit zero. Its second output is at most 9. Therefore `(10,17,10)` must have a nongrowth predecessor. The existing exact inverse relation forces that predecessor to begin `(5,8,15)`.

An overflowing output with outer coefficient 5 forces source outer 14. If its second output is 8, the next source coefficient is either 3 or 12. The following delayed digit is at most 4, so the third output is at most 13. Thus `(5,8,15)` also must have a nongrowth predecessor, whose exact prefix is `(2,14,7)`.

The already verified `DecimalPrefixObstruction.overflow_outer_two_second_le_eleven` excludes a growth predecessor of `(2,14,7)`. Its nongrowth predecessor is `(1,7,3)`. The new generic `IncomingPredecessorPrefix` inequality, once actually accepted, excludes that last prefix whenever this earliest number is itself a positive successor. With target time at least four, its time is at least one.

An alternative implementation can reuse researcher18's `NongrowthPrefix.three_nongrowth_prefix` after the three exact terminal zeros have been established. The proof must keep the same original integer at every step 和 transport canonical widths through actual `representation_next` identities. Neither independently selected inverse words nor a bare admissible word establish the required positive ancestry.

Remaining obligations: formalize the two growth-output bounds, exact nongrowth pullbacks or their existing-table consumers, same-number numeric composition, actual strict compilation, SAME-object kernel replay, 和 imported endpoint axiom audit. Existing successful prefix acceptance must be read from researcher73's original receipt; generic inequality acceptance remains researcher79's separate assigned gate. No duplicate native route is part of this argument.
