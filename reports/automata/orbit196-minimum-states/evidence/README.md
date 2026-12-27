# A 20-state lower bound for an actual 196 folded invariant

This packet contains 15 Lean modules and 48 audited declarations. The main theorem applies to the original full folded coefficient word, read by `Agent107.FoldedDFA.DFA`. It proves that any DFA satisfying the following hypotheses has at least **20 total states**, counting a rejecting sink if one exists:

- It accepts the canonical coefficient seed `⟨[7], some 18⟩` associated with 196.
- Its accepted language is closed under the actual full column update for every admissible coefficient word.
- It rejects both original `BadWord` patterns on every admissible accepted word.

The conclusion is `20 ≤ N`. This is a restriction on one proposed invariant method. It supplies no accepting invariant DFA and does not prove or disprove P196.

## Certificate content

The certificate uses 20 literal prefixes and a common-suffix distinction for all 190 unordered pairs. Positive completions belong to the checked first 11 words of the actual seed trajectory. Negative completions are among 183 stored words with explicit positive-time palindrome hits, containing 530 stored decimal additions in total. The generic checker derives acceptance from the seed and closure premises, derives rejection by replaying the stored finite negative evidence, then applies the same suffix to distinguish the reached DFA states. A finite pigeonhole theorem gives the state bound.

The recovered eleven-state paper result is included only as a corollary. Its original provenance is [the existing paper certificate announcement](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-6570843103); it is not presented as a second new discovery. The twenty-state certificate extends that method. No minimality or optimum-state claim is made.

The separate `Candidate110Negative` module checks the previously saved chain

```text
69950 → 75946 → 140903 → 449944
```

It verifies the fold `([6, 14], some 9)` in ordinary-center notation, `([6, 14], some 18)` in coefficient-center notation, the three decimal additions, and the final palindrome. It does not assert that 69950 occurs in the orbit of 196.

## Verification and the canonical import port

All 15 original modules passed compilation, fresh official kernel replay, and fresh axiom audit in the preserved local dependency closure. `local_receipts/` contains the exact completed receipts. All ten candidate-110 declarations are axiom-free; the generic state-bound endpoint uses only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. There are no admitted declarations or added axioms.

The public packet changes exactly one source line: `FinitePrefixCertificate.Core` imports the existing canonical `Agent107DFA` module in place of the local dependency extraction `Agent107DFACore`. Every declaration, statement, proof body, and numerical payload remains unchanged. The original verified sources and objects remain untouched outside this packet; no compiled object is included here.

At reviewed main commit `df040211b2bfb2d518ac6ef309928368ec0a9bc9`, the canonical DFA, transducer definitions, and full Foundation file are byte-identical to their saved originals. The entire extracted DFA definition and basic run-lemma segment occurs verbatim in that canonical DFA source. The independent candidate-110 import of `A120Base` also matches canonical main exactly.

**The canonical import port passed the unchanged repository verification gate.** [The source-bound receipt](verification.json) records compilation, official kernel replay, and all 48 endpoint axiom audits for these 15 modules. This is changed-source verification, with its exact source commit recorded in the receipt; it is not a full-repository build claim. The local receipts preserve the original isolated verification universe. No Foundation declarations, extracted DFA definitions, verifier changes, or toolchain changes are part of this packet.

## Files and provenance

The original intake manifest's `canonical_gate_status` and the comparison record's `FRESH_CANONICAL_CI_REQUIRED` status are preserved pre-publication metadata. They describe the stage before the later [canonical publication summary](canonical_publication_summary.json) and [successful canonical receipt](verification.json). The fifteen [local receipts](local_receipts/) retain their original isolated import closure; they are not relabelled as verification of the canonical import port.

The checkpoint validator checks the [publication manifest](publication_manifest.json), all staged source/receipt hashes, the five [canonical dependency comparisons](canonical_source_comparison.json), and the exact import-only distinction. Fourteen source hashes are unchanged. For Core, reversing only the declared import line in memory recovers the original verified source hash; no original object or source file is fabricated. The original object hashes remain fingerprints in the retained receipts, not claims that those object files are present in this checkout.

Canonical Lean sources are in [FoldedDFAMonitor](../../../../lean/P196/Automata/Actual196/FoldedDFA/), with the exact endpoint map in the [registry](../../../../lean/registry.d/automata/actual196/foldeddfa/Actual196FoldedDFAMinimumStates.json).

- [source_manifest.json](source_manifest.json) records every staged source hash, original verified source/object hash, exact receipt hash, audited declaration, and direct import.
- [canonical_source_comparison.json](canonical_source_comparison.json) records the pinned main-source comparisons; [the local receipts](local_receipts/) retain the original isolated checks.
- [The canonical registry](../../../../lean/registry.d/automata/actual196/foldeddfa/Actual196FoldedDFAMinimumStates.json) maps all 48 endpoints to their 15 modules. [The generic certificate](../../../../lean/P196/Automata/Actual196/FoldedDFA/FinitePrefixCertificate/Certificate.lean) supplies the reusable implication; [GenericMinimumStates.lean](../../../../lean/P196/Automata/Actual196/FoldedDFA/TwentyStateLowerBound/GenericMinimumStates.lean) instantiates the 20-state bound; [Candidate110Negative.lean](../../../../lean/P196/Automata/Actual196/FoldedDFA/NativeRefinements/Candidate110Negative.lean) contains the separate finite negative example.
- The original off-repository verification archive was retained separately as `portable_generic20_verified.tar.gz`, SHA-256 `028835ee10bcc8e1182de0a8c2631d12f5103ca1361d02ba8f2b05d8877e389b`. It is historical external provenance, not a file in this checkout. The source manifest, local receipts and canonical source-bound receipt linked above are available here.

P196 remains unresolved.

## Stronger bound using this certificate

The later [compact twenty-one-state packet](../../folded-dfa/21-state-lower-bound/evidence/README.md) reuses this twenty-prefix certificate, 31 of its negative proofs and the already checked positive extension through time 19. Its separately registered endpoint proves `21 ≤ N` under the same original full-word `Closed`, `Safe` and actual196-seed acceptance premises. The present 15-module packet still proves its stated `20 ≤ N` bound; its unique certificate, generic checker, finite negative control and original receipts remain intact. The stronger necessary bound is not a new copy of this work, an attainable optimum, or an accepting DFA.
