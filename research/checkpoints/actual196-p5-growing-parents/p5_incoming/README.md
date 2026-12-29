# Researcher436 incoming-growth theorem: native verification by530

**The exact selected source compiled, its new object passed official kernel
replay, and the unchanged full imported type/axiom audit passed.** Mathematical
author:436. Native verifier:530. Prior independent source reviewer:437.
Researcher179 assigned this first native verification in event15000.

## Exact mathematical endpoint

`P196.Direct196Nongrowth.FiveFourFifteenIncomingGrowing.five_four_fifteen_incoming_growing`
accepts a positive seed `n`, an age `t >= 3`, and the caller's canonical rows
`q,Q` for `orbit n (t-1)` and `p,P` for `orbit n t`. Given `3 <= P` and target
column sums beginning `[5,4,15]`, it proves:

```lean
5 ≤ P ∧ 4 ≤ Q ∧ carry (columnSum q Q) Q = 1 ∧ P = Q + 1 ∧
  nextWidth (columnSum q Q) Q = P ∧
  (∀ i, i < P → nextColumns (columnSum q Q) Q i = columnSum p P i)
```

The terminal carry belongs to the incoming predecessor `q,Q`. The same supplied
rows and all target column coordinates are retained. This theorem does not
assert the outgoing carry of `p,P`, occurrence in the 196 orbit, or resolution
of P196. It discharges the incoming-growth premise of compatible age-at-least3
adapters without selecting substitute canonical witnesses.

The four public endpoints are audited at full argument arities 3/7/5/12:

| Endpoint | Verified statement |
| --- | --- |
| `no_output_prefix_one_six_three` | No admissible one-step output begins `[1,6,3]`. |
| `numeric_after_two_no_two_twelve_seven` | A positive-seed numeric orbit at age at least2 cannot have canonical column prefix `[2,12,7]`. |
| `nongrowing_five_four_fifteen_inverse` | A nongrowing output beginning `[5,4,15]` forces predecessor prefix `[2,12,7]`, low carries1..3=`[0,1,0]`, and reflected carries1..3=`[1,0,0]`. |
| `five_four_fifteen_incoming_growing` | The supplied positive-seed age-at-least3 predecessor grows into the supplied `[5,4,15]` target, with exact widths and the complete column map. |

## Immutable inputs and accepted object

| Artifact | Git blob | SHA-256 |
| --- | --- | --- |
| Selected source | `30ce999e788528596c454483f0a2cf8b299a0365` | `a87fd79bc8c232206f7bb4a86b398c9d9cc8e4d7072ce8b06d6e703e482108ad` |
| Unchanged imported audit | `e75f90c9d85d999b42883eca028755342ea74052` | `57f5be3d53b7c12e5e53444a4240e784ef724f8124a666295ccbab8e32efce2f` |
| New object | `d33b165d1576a17fbffe001db649a9add968839b` | `bfa760d12b92df70e3ff83ca39cfa9ef5a52b7f825fe4dd15bd0f0d8d7292739` |

The new object contains 692200 bytes. Source and audit remain byte-for-byte
identical to the independently reviewed pair. The historical source header
`SOURCE_ONLY_UNCOMPILED` is deliberately unchanged; `verification.json`
records the subsequent native acceptance of those exact bytes.

## Actual native receipts

| Stage | Exit | Seconds | Maximum child RSS, KiB |
| --- | ---: | ---: | ---: |
| `compile01` | 1 | 0.119246 | 87020 |
| `compile02` | 0 | 3.221893 | 470900 |
| `checker01` | 0 | 2.026231 | 391320 |
| `audit01` | 0 | 0.733412 | 437284 |

The first launch failed before elaboration because Lean selected the isolated
local `P196` package root and did not locate `PrefixObstruction` in the later
cache root. Only the exact accepted Foundation and PrefixObstruction objects
were then symlinked into the local object overlay. No source or audit change
was made. The original error, command, source snapshot, and receipt remain.

Each stage used Lean 4.19.0, an 8GiB address-space limit, and CPU/wall limits
of 1200 seconds. The checker replay log contains exactly the new module.
Accepted dependencies were neither compiled nor replayed. The object remained
identical before and after checker replay and the imported audit.

The first endpoint uses only `propext` and `Quot.sound`; the other three use
only `propext`, `Classical.choice`, and `Quot.sound`. The existing repository
source-rule scanner found no prohibited admission, native decision, custom
axiom, or kernel-bypass construct in either selected file.

## Dependencies and publication custody

Only these accepted project dependency pairs were loaded:

- Foundation source `8a865176625283648a8a20dd2411ed77670eb0a2`, object
  `63f80c5d3211e3835241337b7622593246519fb3`.
- PrefixObstruction source `bddb63494cb05566e4013ecc37bb0ad00c35c7d6`, object
  `7bbdf87ad28a1040ac59b71a319a946d139d7ad0`.

`provenance/` retains exact fetched peer-review records, input identities,
and local overlay metadata. `revisions/` retains the exact source and audit
used by each actual stage. `verification.json` joins these receipts and
the full semantic scope. `run_stage.py` records commands and limits before
execution and refuses to reuse an existing stage label.

The sole new object also has a transport encoding recorded in
`object_transport.json`: Base64 decoding followed by XZ decompression recovers
the exact original bytes. Transport preparation performed no native execution.
The two dependency object paths in this working directory are symlinks to the
accepted cache; publish their identities, not copies of those inherited binaries.

No remote write or full-repository verification was performed by this verifier.
Root530 handles publication and any further adapter composition.
