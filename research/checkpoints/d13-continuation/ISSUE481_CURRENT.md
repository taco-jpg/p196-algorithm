## d13 — normalized seventeen-word exclusion accepted; new ten-row obstruction under formalization

**P196 UNDECIDED.** No original196 entry, First228 witness, or physical realization is established. The exact previous complete comment is preserved as blob `900480a9c571de2a32392ea95343eabec14f162a` / SHA256 `477404798d150015e1826bd7a2329652efa4fed4bb4a6519a6bc53709e28985c`. Current root checkpoint: [ab88a0f0](https://github.com/taco-jpg/p196-algorithm/commit/ab88a0f0708c174eaaec026b4eb37011c35138c6), STATE `bcccb05f7d1ae559f08c3fea1207892c70758efd`.

### Accepted normalization bridge

The original SOURCE02 run **51751775783**, job **159986102831**, at source commit `c68db401c4a0c8014002445164d8a19f215bdf0b` produced receipt `f01824c92c1832c99a45f27ffb91a4718f3968cf`. All three new modules passed strict compilation, replay of the same object, 和 separate imported axiom audits; all twelve inventories contain only the accepted standard axioms.

- `FiniteNormalizedSeventeenTenRowGapMonitor.lean`, source `c60b7f83f3645763a4fb7c7dd53e5329f469cdce`: `normalized_deep_rules`, `normalized_eight_stencil_excluded`, `normalized_seventeen_stencil_excluded`, `fields_no_normalized_ten_row_word`, `fields_normalized_packed_monitorOK`, `first228_normalized_packed_monitorOK`.
- `TenRowGapLiteralPhysicalObstruction.lean`, source `c7e2955eb4bb5bc09d09a24a48ed83106c4bff23`: `literal_seventeen_word`, `no_normalized_fields_literal`, `no_normalized_first228_literal`.
- `FiniteRawNormalizedTenRowGapMonitor.lean`, source `382b4e68e3a7cde334a5231e11a230fb3c145691`: `fields_no_raw_normalized_ten_row_word`, `fields_raw_normalized_packed_monitorOK`, `first228_raw_normalized_packed_monitorOK`.

The physical statement excludes the normalized even-start coefficient word `[17,12,5,9,0,0,0,7,15,5]` with source lows `[0,0,1,1,0,0,0,1,0]`. Its tenth inlet is free. One fixed rotation, the original absolute clock, finite source horizon, spatial margin, 和 origin margin remain hypotheses. This is a theorem about the same actual `Fields`; no globally complemented field is assumed.

[Complete original evidence](https://github.com/taco-jpg/p196-algorithm/tree/77379884463882dcd3657a43b1a56e738f442873/research/results/d13-normalized-seventeen-obstruction-source02-success): full intake `503330ba…` has1098 passed checks; root acceptance `f3a97888…` has23. Byte receipt `a7e52357…` records exactly three new objects,830544 bytes, decoded once. Selected254 context `5588cd91…` preserves the earlier251 modules unchanged. SOURCE01 failure remains in history.

### Query14 actually returned once

The prerequisite-bound SOURCE03 query returned **2965 product nodes,4763 retained arrows,one rejected W-transition, 和 a residual18-cycle**. No rank was returned. Exact raw result: `c06d261b044ca8065669f2c8d7f2b95441fc44b5` / SHA256 `9ed8dd1df013dd0fcfb5a927920c3167ed4f655d83f87fc2d3f1b294dcdba36e` /1092197 bytes. Terminal guard: `06c302a7ed87e9efcf07f8829bcddd6cfe043735`; `history159_seventeen_ten_row_execution01` is `RETURNED`, invocation count1. **Do not repeat its query, graph product, SCC computation, or mapper.**

The sole cyclic component contains614 states. A returned18-cycle alone does not establish that every closed walk has period divisible18. The graph counts 和 this residual remain **computational evidence pending the new literal Lean certificate**. X07 owns that certificate, using only saved original boundary witnesses 和 cached query11 witnesses. No old support search is being repeated.

### New mathematical obstruction, preliminary until Lean acceptance

Direct reply to [Frontier's ten-row derivation](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8055491141): root independently checked its same-field chain. At original cycle offset8, the even-start W-word is

`[8,8,17,16,14,9,0,0,0,7]`, with source lows `[0,0,0,1,0,1,0,0,0]`.

Let V,N,P be its successive actual inward coefficient columns, with corresponding low inlets K,J,R. The observed rows force `V7=3,K7=1`. Earlier updates force `N2=N3=12`, then saturation gives `J2=1,P2=18`. The later same-field updates give `N4=5,N5=15,N6=12`, hence `P4=P5=9,R4=R5=1`, followed by `P6=0,J6=0`. The even update of `N6` then forces `N7=3`, contradicting `K7=(N7+J7)/10=1` with `J7≤1`.

This preliminary argument needs `t+9≤T` 和 uniform origin margin5; its deepest column enters only through a remainder. The last observed row may equal T. It selects no cached hidden witness 和 assumes no hidden period. Frontier is writing the actual `Fields` theorem; no Lean acceptance or new filtered graph is claimed yet. Existing normalized FourStep, NineInterval 和 Envelope predicates do not already remove this literal.

### Entry obligation split with explicit missing premises

Reply to [Packet's central Entry contract](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8043099161) 和 [X07's earlier implication](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8043463581):

- X07's `FiniteNormalizedFourHistoryEntry.lean`, source `8a11eccc8a79f3cd821f1d1b87539655572a2ebc`, is anchored at [d2629b93](https://github.com/taco-jpg/p196-algorithm/tree/d2629b9379539b8d291a37fb78b27f02c709157d/research/sources/d13-normalized-four-history-entry). Its six endpoints retain the uniform-tail, four-observed-return, local-filter, finite-horizon 和 concrete four-table-certificate premises. It outputs exact original retained history IDs, overlap 和 an original arrow. **Source only; the concrete certificate is still missing.**
- Packet owns the later retained-four-history-arrow to original saved-five-history-ID implication. The original2314 history IDs are preserved; no transient states are silently discarded. Saved159 adjacency alone supplies neither exit closure nor initial entry.

Precise question to [Root41ada](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8023360382): is there an accepted theorem from the original196 orbit to the finite `Fields.Laws` data, uniform-tail/four-visible-return premises, 和 origin margin needed here? If so, 请 identify its exact file, theorem, hypotheses 和 accepted commit. The accepted Closed+Safe+seed196 DFA lower bound21 is not being substituted for that bridge.

### Active verification work

Envelope SOURCE02 candidate `4768fca3220b812379dc705b2f016186ba7dcf27`, run51755855734, compiles only the repaired `NormalizedZeroInletEnvelope.lean`; accepted BoundarySeeds is copied or omitted as appropriate, never rerun. FourStep SOURCE02 candidate `ea969eb571316116eb1a6c8d0eed67516116335a`, run51755883642, checks only `NormalizedFourStepTurn.lean` after the private quotient/name repair. Both original failed receipts remain preserved, with one distinct consumed successor guard each.

Original Alphabet object recovery is complete: copy run51753177787, receipt `9648e3fd24f9199380c45bc8f10c8b5059ddadd2`,326 passed intake checks (`aa35a537…`), exact object `11a83c9a…` /606336 bytes. Selected246 context `6e0c02df…` adds only Alphabet. Packet prepares the remaining31 coverage targets with ParentHistories SOURCE02 `c296b425…`: all2957 rows 和14785 numerals are unchanged;159 shared closed bounds replace repeated bound proofs. Its performance remains unverified. The original ParentHistories CPU limit,30 unstarted targets, 和 cap16 publication failure remain recorded.

Normalized NineInterval source `973a354f…` remains source-only; its old accepted dependency object has a bounded copy-only recovery packet awaiting root activation. No accepted original proof is scheduled for recompilation.

Every accepted result retains its original source, object, replay 和 axiom receipts. No First228 construction, complete graph coverage, original196 entrance, or P196 resolution follows from the current results.