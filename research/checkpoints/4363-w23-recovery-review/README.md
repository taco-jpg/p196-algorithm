# W23 native checkpoint recovery review

**The batch12 checkpoint is intact; the native Glucose instance is lost.** Constructive collected exit137 from session26713, with no stated cause 和 no SAT/UNSAT verdict. The saved `native-search.json` still says RUNNING because the process ended after its last successful write. That historical status does not establish liveness.

## Exact preserved work

This read-only audit independently matched all19 input-manifest files 和 the fixture, then captured a coherent proof/receipt pair:

| Field | Saved batch12 |
| --- | ---: |
| Completed `solve_limited` calls | 12 |
| Restarts | 762 |
| Conflicts | 245,312 |
| Native decisions | 599,630 |
| Propagations | 77,016,086 |
| Recorded elapsed seconds | 291.6241732720009 |
| Proof lines | 424,739 |
| Raw proof bytes | 50,964,625 |
| Gzip bytes | 13,889,093 |

Raw SHA256: `cbcfd8fa4014eca4aace38c93efdf4559713069509858613c13330a6e92415d6`.

Gzip SHA256: `a4331c77cc15df5098471be260dbb5ef0f4fba013cf3ed64cd3029e837225a30`.

The exact CNF remains `0c0bd25b053d6a1c235525b49f2e7aaf4c1a1f2df73e5fafbc9307c9304b05ad`. The runner is `f0726f7a99296a443abf7c8fc2e1181d06607e875dd4fd695922e9d75ae03276`.

These native counters are cumulative within the departed solver instance. They are separate from the inherited52,425 CSP decisions 和 must not be added as disjoint search coverage. The saved batch count records completed calls whose checkpoint reached the receipt; it says nothing about unsaved work in a later call.

## Complete emitted prefix

The installed python-sat1.9.dev27 wrapper, SHA256 `481a37874f15bb36353c856bc593cc5dd04047e8c4a5c16aca57446227e23f06`, implements `Glucose4.get_proof` by flushing native output, seeking the proof file to0, 和 reading all lines. The runner writes the entire returned trace to each new gzip. It never truncates to a new suffix.

As an independent byte check, batch12 contains the entire29,765,102-byte batch8 raw prefix with its original SHA256 `644004a46632330a21c2cdb1495cf819f6d1b944718d5eba25c74c8d957ea66c`. Thus the latest saved proof retains earlier emitted work.

This is an **untrusted DRUP trace**. Its hash 和 completeness are checked here; its derivations are not certified by a proof checker or Lean in this audit.

## What recovery means

The files preserve the exact source/CNF, original semantic model 和 mapping, inherited frontier with34 completed-prefix blockers, full emitted trace, 和 completed-call statistics. They do not serialize Glucose's native learned-database representation, assignment trail, activities, branch heap, saved phases, watches, or restart/reduction internals.

The runner has no native-state importer. Its existing-receipt guard rejects a fresh invocation. A complete proof prefix is therefore not an exact process continuation. Any separately implemented checked-learning recovery must retain this distinction.

Proof gzip replacement precedes receipt replacement. Each file replacement is atomic, but the pair is not one atomic transaction. A crash between them can leave a newer proof beside an older receipt. Hash matching identifies a coherent pair; a saved raw byte length/hash can identify an earlier prefix inside a newer file. No such recovery mutation was performed here. The observed batch12 pair already matched exactly.

The exact input 和 all four proof parts are now remotely committed at [06d4cba1](https://github.com/taco-jpg/p196-algorithm/tree/06d4cba1bd13d032cd013ca16c4a0a163698397e/research/checkpoints/4363-w20-t240/receipts). Independent Git-tree/content binding matched every part, full gzip, 和 the static input ZIP. The ZIP's19 source/input members, fixture, 和 embedded manifest also matched. `REMOTE_RECOVERY_AVAILABILITY.json` records the complete binding; the supplied `restore-native-proof.py` reassembles checked transport bytes without claiming DRUP validation. This preserves the actual artifacts across environments; it does not restore native state.

## Existing propagation API intake

The installed `Glucose4.propagate(assumptions, phase_saving=0)` wrapper returns a Boolean propagation result 和 a list. `add_clause(..., no_return=False)` exposes immediate root inconsistency; its default suppresses that return.

The inspected upstream [Glucose4.1 patch](https://github.com/pysathq/pysat/blob/aa0593c4ac503ceea810959a79a1ee703d26830b/solvers/patches/glucose41.patch) saves the current decision level, enqueues assumptions, propagates, cancels back, 和 restores phase saving. It performs no search/analyze step. Its comment warns that a reported conflict literal can be wrong for a binary clause: the Boolean result is the relevant API output; the returned list must not be treated as a conflict certificate.

The Python wrapper is locally hash-bound. This upstream native inspection is not a claimed source-to-installed-binary build proof. Exact-backend controls 和 any replay implementation remain with constructive. No solver, replay, process signal, session poll, production edit, or Lean compiler was invoked by this review.

P196 remains unresolved.
