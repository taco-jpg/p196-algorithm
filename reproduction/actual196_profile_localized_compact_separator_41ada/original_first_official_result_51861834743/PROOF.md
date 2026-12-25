# Localized compact separator: Lean result

Status: strict Lean 4.19 compilation, one same-object kernel replay, and four fresh imported endpoint audits passed. Independent review of the published original evidence is tracked separately.

## Mathematical content

A finite set of native reachability cells contains the seed and is closed under both DFA transitions in each applicable native edge. A supplied list covers both transition columns used by those edges. Agreement on the covered columns preserves this particular closed set. Consequently, a candidate Rc relation satisfying CutSupport cannot retain a pivot outside the set unless its DFA differs on a covered column.

The four audited endpoints are `agreement_preserves_closed_set`, `valid_for_supported_witness`, `local_implies_compact`, and `falsified_by_reference`. Three use no axioms; validity uses only `propext`, `Classical.choice`, and `Quot.sound`.

The valid-letter condition is explicit when embedding the local clause into the full compact clause. CutSupport remains an explicit candidate premise. No smaller certificate, numeric encoding, full-CNF consequence, or resolution of P196 is claimed.

## Evidence

`verification.json` indexes the exact source, object, compiler receipt, original official receipt, and all protected inputs. `original/` contains byte-preserved decoded bodies from the sole original official execution. `raw_custody_manifest.json` records their original locations and hashes. `original_strict/` retains accepted compilation evidence.

The source retains its historical UNCOMPILED comment so that its bytes remain identical to the object-producing source. Actual status is established by the receipts, not by that old comment.

Original official run: 51861834743; job: 160338382744; attempt: 1. Original log acquisition and decoder invocation each occurred exactly once. Artifact 17877977595 remains unread. P196 remains unresolved.
