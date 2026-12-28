# Initial six-column extension independent review

PASS 535 checks / 13 findings. One comparison, zero failures, zero source or audit corrections. Status: SOURCE_ONLY_UNCOMPILED.

Selected source6515ac965543691edc59b95180601a67e7db9c0f and audit60176333a32b0c5ecdadfc7f9dc3f182c2288e26 define the ten targets [6,13,13,10,14,d] for d=0..9.

## Exact extension

The saved five-column relation has one nongrowing parent [3,6,16,14,16] and four growing parents [15,7,6,4,9], [15,7,15,4,9], [15,16,6,4,9], [15,16,15,4,9]. Their exact existing source/result row and order are reused.

Direct fixed-word transition checks establish the unique endpoint ports: nongrowing lower/reflected(1,1); every growing parent lower/reflected(0,1), previous coefficient9. This uses21 fixed transitions and42 binary choices, without searching five-column predecessor words.

Only two new local extension equations remain. Their38 coefficient/bit assignments each are checked once;76 new assignments cover the entire bounded extension domain. The saved constructor is not invoked.

| Target tail d | Nongrowing coefficient | Nongrowing next reflected bit | Growing coefficient | Growing terminal witnesses |
|---:|---:|---:|---:|---|
| 0 | 9 | 1 | 10 | 0, 1 |
| 1 | 10 | 0 | 11 | 0, 1 |
| 2 | 10 | 1 | 12 | 0, 1 |
| 3 | 11 | 0 | 13 | 0, 1 |
| 4 | 11 | 1 | 14 | 0, 1 |
| 5 | 12 | 0 | 15 | 0, 1 |
| 6 | 12 | 1 | 16 | 0, 1 |
| 7 | 13 | 0 | 17 | 0, 1 |
| 8 | 13 | 1 | 18 | 0, 1 |
| 9 | 14 | 0 | 9 | 1 |

For all growing extensions the sixth reflected bit is1. The later terminal bit is free in{0,1} for coefficients10..18; it is1 for coefficient9. No free phase is silently selected.

Each target has exactly one extension per old parent. The source preserves all50 ordered entries, partitioned10 nongrowing and40 growing. The exact parent-head set is[3,15].

## Completeness and source API

A six-column path truncates to an old five-column predecessor. In the growing case, the sixth transition supplies the terminal witness required by the old prefix. The fixed old words have unique carry paths, so the two classified port equations exhaust all possible extensions. Each parent contributes one child for each target; the inherited order therefore agrees with the inverse provider's range order.

The full0/4/4 public contracts, three complete imported applications, and three fully qualified axiom queries are checked. The membership proof is literal reuse of the reviewed SixtySeven schema. PrefixInverse is the sole import, and its exact carry, digit, growing terminal, range-order, and positive-outer definitions are retained.

## Scope and history

The comparison does not execute the old five-column inverse, the new full six-column producer, the saved constructor, a source builder, a previous review, Lean, or a host command. The saved constructor's1900 tests and one execution are provenance only.

Descendant tables and the actual supplier ec30e286f84832ac4675aba9f5e26bf206ecf794 are outside this review. The relation is a finite-prefix overapproximation, with no actual-orbit realization claim.

Input and checker were genuinely saved and wholly read before execution; report and execution afterward. One pre-dispatch interruption executed no comparison. No candidate or reviewer correction occurred. Reviewer387 did not author the selected table or extension.
