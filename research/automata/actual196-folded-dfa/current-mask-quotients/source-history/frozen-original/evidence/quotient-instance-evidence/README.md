# Concrete current-mask quotient for round000

This checkpoint binds the actual `native/search/round000.initial.dfa` candidate
to literal Lean definitions and a complete kernel-checked projection from its
337 states to 156 quotient states. The original file, quotient file, projection
vector, exporter, generator, original diagnostics, successful commands, object
hashes, and imported endpoint audit are preserved in this directory.

The candidate is rejected: its current mask accepts `([1,1], some 6)` and
rejects the exact physical successor `([2,2], some 12)`. The quotient preserves
this closure counterexample. This is not a proof or disproof of decimal P196,
and neither automaton is claimed to be a passing invariant.

## Formal results

The modules are:

* `P196.FoldedDFAMonitor.CurrentMaskInstanceData`: full original and quotient
  transition matrices and masks, projection vector, row dimensions, mask
  bounds, and exact target bounds.
* `P196.FoldedDFAMonitor.CurrentMaskInstance`: the complete finite projection
  check, accepted-language equivalence for every encoded word, and the exact
  physical closure counterexample transferred through the projection.

All public names below are in `Fusion196.CurrentMaskInstance`.

`current_projection_checked` establishes

```lean
CurrentMaskQuotient.checkProjection original quotient project = true
```

The check includes the initial state, all 6,403 transition entries, and all
3,707 original-state/center-slot combinations. Its 11 center slots distinguish
`none` from `some 0` and include every even center through `some 18`.

`every_encoded_word` specializes the accepted generic quotient theorem to
these exact tables:

```lean
original.accepts ⟨xs.map Fin.val, decodeCenter c⟩ ↔
quotient.accepts ⟨xs.map Fin.val, decodeCenter c⟩
```

Here `xs : List (Fin 19)` and `c : Fin 11` are arbitrary. There is no word-length
bound. The result uses `CurrentMaskQuotient` from immutable published commit
`c7f29e9aa50b85e5cc43a55b23356d12daad488e`; that module and its accepted cached
dependencies were reused without recompilation.

`input_ready`, `exact_successor`, and `original_witness` are concrete kernel
computations. `quotient_actual_counterexample` applies the generic
`closure_counterexample_iff` to the original actual-column semantics.
`quotient_literal_witness` then gives the same failure in literal folded-word
notation. The original counterexample is admissible under the existing
`Ready` and `Admissible` definitions.

## Exact data and trust boundary

`original.dfa` is a byte-for-byte copy of the actual round000 initial candidate,
SHA256 `63c0a0432bfac91d07bbe7ee0ac9045fd6320090f3b73da7967eaecc78cb9014`.
`quotient.dfa` has SHA256
`3c27e984dd20c8e4f9aedd9e861f545e4946b263e85e2554b8736c3cf6633db1`.
`projection.txt` has SHA256
`4bef02c3bba37f7f5436915766cb07ee419241b697bec8e8443afbff17bf4c88`.

`export_instance.cpp` uses the existing native `current_mask::build` and then
validates its output. The separate native validator independently checks the
exported files. Their exact commands and original output are in
`native-commands.json` and `native-*.log`.

`generate_instance.py` checks the complete text format and emits the literal
Lean inputs. The parser, generator, and native partition algorithm are not
asserted to be formally verified. Instead, Lean checks the resulting complete
tables as explicit constants. Every valid transition target has a proved
bound; no modulo reduction repairs exported state numbers. A separate shape
theorem establishes every row has exactly 19 entries. Nat transition symbols
outside the 19-symbol alphabet are explicitly totalized to state zero and are
outside the finite projection predicate.

This certificate applies to this supplied current mask. Changing terminal
masks requires checking the projection again. No minimality claim is made for
the 156-state quotient.

## Reproduction and evidence

Use Lean 4.19.0 and the existing project dependencies. Compile the data module,
then compile the main module, then replay each exact resulting object with
the official `lean4checker`. `ImportedInstanceAudit.lean` inspects the types
and axiom sets of 16 endpoints from a fresh import. `PROOF_RECEIPT.json` is the
final successful receipt; it is created only after all five verification
commands have exited zero and all original and replayed object hashes agree.

The main computation is split into 337 exhaustive state rows to keep kernel
normalization within the resource limit. The finite case eliminator assembles
the exact full-state check; it does not sample rows. All finite computations
use the Lean kernel. There are no `sorry`, `admit`, added axioms,
`native_decide`, metaprogramming, or custom evaluators in the accepted modules.
The endpoint audit uses only `propext` and `Quot.sound` where needed.

The first two monolithic attempts exited 137. A later data attempt used the
wrong Bool lemma, and the first separated main attempt needed explicit
unfolding for Decidable inference. All original source snapshots and logs
are retained as failed research history outside the verified Lean source
tree; the final successful source hashes and object hashes are recorded
separately. No historical failed attempt is treated as an established result.

`OBJECT_DELIVERY.json` identifies deterministic gzip/base64 copies of the
accepted objects. Verify their source and object hashes and replay them after
restoration. `dependency-source-object-manifest.json` binds the full local
project dependency closure and confirms that accepted dependencies were not
recompiled or modified.
