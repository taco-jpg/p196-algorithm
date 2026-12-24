# A 20-state lower bound for an actual 196 folded invariant

This packet contains 15 Lean modules 和 48 audited declarations. The main theorem applies to the original full folded coefficient word, read by `Agent107.FoldedDFA.DFA`. It proves that any DFA satisfying the following hypotheses has at least **20 total states**, counting a rejecting sink if one exists:

- It accepts the canonical coefficient seed `⟨[7], some 18⟩` associated with 196.
- Its accepted language is closed under the actual full column update for every admissible coefficient word.
- It rejects both original `BadWord` patterns on every admissible accepted word.

The conclusion is `20 ≤ N`. This is a restriction on one proposed invariant method. It supplies no accepting invariant DFA 和 does not prove or disprove P196.

## Certificate content

The certificate uses 20 literal prefixes 和 a common-suffix distinction for all 190 unordered pairs. Positive completions belong to the checked first 11 words of the actual seed trajectory. Negative completions are among 183 stored words with explicit positive-time palindrome hits, containing 530 stored decimal additions in total. The generic checker derives acceptance from the seed 和 closure premises, derives rejection by replaying the stored finite negative evidence, then applies the same suffix to distinguish the reached DFA states. A finite pigeonhole theorem gives the state bound.

The recovered eleven-state paper result is included only as a corollary. Its original provenance is [the existing paper certificate announcement](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-6570843103); it is not presented as a second new discovery. The twenty-state certificate extends that method. No minimality or optimum-state claim is made.

The separate `Candidate110Negative` module checks the previously saved chain

```text
69950 → 75946 → 140903 → 449944
```

It verifies the fold `([6, 14], some 9)` in ordinary-center notation, `([6, 14], some 18)` in coefficient-center notation, the three decimal additions, 和 the final palindrome. It does not assert that 69950 occurs in the orbit of 196.

## Verification 和 the canonical import port

All 15 original modules passed compilation, fresh official kernel replay, 和 fresh axiom audit in the preserved local dependency closure. `local_receipts/` contains the exact completed receipts. All ten candidate-110 declarations are axiom-free; the generic state-bound endpoint uses only the standard Lean axioms `propext`, `Classical.choice`, 和 `Quot.sound`. There are no admitted declarations or added axioms.

The public packet changes exactly one source line: `FinitePrefixCertificate.Core` imports the existing canonical `Agent107DFA` module in place of the local dependency extraction `Agent107DFACore`. Every declaration, statement, proof body, 和 numerical payload remains unchanged. The original verified sources 和 objects remain untouched outside this packet; no compiled object is included here.

At reviewed main commit `df040211b2bfb2d518ac6ef309928368ec0a9bc9`, the canonical DFA, transducer definitions, 和 full Foundation file are byte-identical to their saved originals. The entire extracted DFA definition 和 basic run-lemma segment occurs verbatim in that canonical DFA source. The independent candidate-110 import of `A120Base` also matches canonical main exactly.

**The canonical import port passed the unchanged repository verification gate.** [The source-bound receipt](verification.json) records compilation, official kernel replay, 和 all 48 endpoint axiom audits for these 15 modules. This is changed-source verification, with its exact source commit recorded in the receipt; it is not a full-repository build claim. The local receipts preserve the original isolated verification universe. No Foundation declarations, extracted DFA definitions, verifier changes, or toolchain changes are part of this packet.

## Files 和 provenance

- [source_manifest.json](source_manifest.json) records every staged source hash, original verified source/object hash, exact receipt hash, audited declaration, 和 direct import.
- [canonical_source_comparison.json](canonical_source_comparison.json) records the pinned main-source comparisons; [the local receipts](local_receipts/) retain the original isolated checks.
- [The canonical registry](../../../lean/registry.d/Actual196FoldedDFAMinimumStates.json) maps all 48 endpoints to their 15 modules. [The generic certificate](../../../lean/P196/FoldedDFAMonitor/FinitePrefixCertificate/Certificate.lean) supplies the reusable implication; [GenericMinimumStates.lean](../../../lean/P196/FoldedDFAMonitor/TwentyStateLowerBound/GenericMinimumStates.lean) instantiates the 20-state bound; [Candidate110Negative.lean](../../../lean/P196/FoldedDFAMonitor/NativeRefinements/Candidate110Negative.lean) contains the separate finite negative example.
- The original off-repository verification archive was retained separately as `portable_generic20_verified.tar.gz`, SHA-256 `028835ee10bcc8e1182de0a8c2631d12f5103ca1361d02ba8f2b05d8877e389b`. It is historical external provenance, not a file in this checkout. The source manifest, local receipts 和 canonical source-bound receipt linked above are available here.

P196 remains unresolved.
