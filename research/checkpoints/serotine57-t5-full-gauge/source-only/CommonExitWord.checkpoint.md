# Common exit word: removal of unnecessary pending imports

Status: SOURCE_ONLY. Complete proof draft: `CommonExitWord.lean.txt`, SHA256 `75d896e792603d0b803ee1ba04dc5795c4d8f1bfa81b98bad1f96f905741ea0f`. Static review PASS is saved as review_common_exit_word.md, SHA256 a557325bde00954d525f5aa5c1240dcc67379c34b8d994a6ad29ef88c721db41. No compilation, official replay, or imported axiom audit has occurred.

For every k≥4, every bounded least-significant-first digit list A of length k with value `12*10^(k-2)-22` is exactly `[8,7]++replicate(k-4)9++[1,1]`. Its actual signed prefix is `[7,6]`. The full `FamilySource k (88*10^(k-2)+22)` witness instead supplies `[1,5]`, so membership is impossible. The h≥3 consumer uses k=h+1; k4 is excluded by the source predicate's own lower bound5.

The four public endpoints are `common_exit_complement_word`, `common_exit_complement_signed_prefix`, `common_exit_no_full_five_source`, 和 `next_exit_no_full_five_source_from_word`. The first is the explicit full digit reconstruction, preserving the SAME A, boundedness, length, 和 value.

The only import is accepted `P196.X07FiveReturnFullGauge.Main`, with its42-module closure. No NextExit, LiteralPrefix, T4, or extra palindromic-source import is needed. Frozen FastAbsorption is unchanged. This refactors the uncompiled IncomingFour prefix 和 Nonrestart exclusion; it does not duplicate accepted dynamics or census work.

Fixed-padding uniqueness consumes accepted `Agent120.Neutral.digits_val` after appending the same leading1 to both bounded lists. The explicit word value consumes accepted `X07FiveReturn.value_nines` 和 `val_append`; literal reversal supplies its prefix. The T5 contradiction extracts the actual `FamilySource` witness, proved length, quotient equality, boundedness, 和 full signed word.

The reconstruction/prefix endpoints are available for later T4/T11 consumers. They do not assert that this numeric quotient is reached on an ordinary orbit. Existing NextExit dynamics remain the separate source for that connection. Old uncompiled callers are preserved until a verified replacement is ready.

Textual checks confirm four theorem declarations with matching axiom-print commands, one expected import, 和 no sorry/admit/custom axiom declaration. No compilation credit is inferred. The parent owns hosted verification 和 publication.

Pre-gate static repair: private append-one canonicality 和 literal-prefix tactics now combine normalization with `<;> rfl`, avoiding a no-goals tail if normalization closes the target. All public statements 和 bodies are unchanged. Previous source de198a97 is preserved under history; current exact-hash source review passed; native verification remains pending.
