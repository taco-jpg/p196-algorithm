# Pending eighth- 和 ninth-row P196 research

## Status

This immutable source checkpoint contains nine Lean modules with 42 public theorem declarations, exact saved diagnostic data, reproducer scripts, 和 source-review receipts. These nine sources have **not** received Lean compilation, official same-object checker replay, or imported endpoint axiom-audit acceptance. Their `.lean.txt` suffixes keep them outside the verified main build. No native proof process was started for this checkpoint. No resolution of P196 is claimed.

The checkpoint is an unattached child of `8f72ea725d36bd56f3ead086578064655c230e11`, preserving that tree. That ancestor contains the frozen 39-module delta-one packet with 73 public audits. The exact helper source used by the new eight-row adapter is the released `DeltaOneTripleOverflowActual`, SHA256 `c2d4fdf18ea657e5fcf44cbb4375330251fc4807ffa473808870eed565e59ca1`. Source review did not substitute the older local helper. Acceptance of the full dependent six-row chain remains separate from this source checkpoint.

The accepted minimum-width result is separately recorded at `0c069159b3f999de4248f81c6a87fbb25b277167`. No accepted theorem or dependency verification was repeated here. No branch or ref was updated by this publisher.

## Mathematical scope

For the actual-history theorems, the final row is the canonical column-sum row of `orbit 196 t`, with width `2*m+9`, `m >= 4`, overflow carry `1`, prefix `ZeroGapB.target m 11`, 和 a palindrome at `orbit 196 (t+1)`. The new sources extend the necessary original history of this candidate configuration. They do not establish that such a configuration occurs.

| Module | Pending statement |
| --- | --- |
| `BDeltaOneIncomingProfiles` | Exact original inverse queries narrow earlier prefixes while retaining carry-1 prefix `[11,7,0]` alongside nongrowth prefixes `[1,4,12]` 和 `[1,4,13]`. |
| `BDeltaOneEarlierClock` | At `t >= 105`, retains a common canonical fifth/seventh history. At `t >= 108`, the same eighth predecessor has either width `2*m+7`, carry `0`, prefix `[1,4,12]` or `[1,4,13]`; or width `2*m+6`, carry `1`, prefix `[11,7,0]`. Full successor equalities connect all original rows. |
| `BEightPrefixDefs` | Defines the eight-port physical product with clock `10011000`, the original input prefix `[11,7,0]`, 和 the B target grammar. Completeness reuses generic physical transition/flush lemmas. |
| `BEightPrefixCert` | Preserves the exact 95-state tree, pending `decide +kernel` initial/closure checks, 和 the physical no-close theorem. |
| `BEightPrefixActual` | Maps eight original admissible rows, all original joins, 和 the complete center cascade into that product. The canonical wrapper is generic in the final integer `n`; it does not assert actual196 membership. |
| `BDeltaOneEighthClock` | Applies that generic candidate to the same actual196 history, forcing its eighth predecessor to have width `2*m+7`, carry `0`, 和 prefix `[1,4,12]` or `[1,4,13]`. |
| `BDeltaOneNinthProfiles` | Reuses the accepted original inverse 和 old width-three guard. An original source of either surviving eighth prefix has carry `1`, with prefix `[10,3,9]` or `[10,12,18]`. |
| `BDeltaOneNinthClock` | At `t >= 109`, retains the same seventh history, eighth predecessor, 和 full ninth-to-eighth join. The ninth canonical predecessor has width `2*m+6`, carry `1`, 和 one of those two prefixes. No nine-row exclusion is asserted. |
| `BNineClockControl` | Preserves a separate ordinary reverse-add seed `3391995599996000070007`, a first palindrome at step `10`, all canonical rows/full joins, clock, full B target, old W3 guards, 和 explicit congruences. It asserts no actual196 membership. |

Exact declarations, imports, source hashes, 和 byte counts are in `checkpoint.json`. Every proof body 和 finite certificate is preserved in `sources/P196Research13/`.

## Corrected predecessor branch

The old width-three guard does **not** reject `[11,7,0]`. The pending fixed query records `forwardPrefix [11,7,0] 0 = [2,9,7]`, high carry `1`, 和 a successful old-guard lookup. Dropping this branch during prefix classification would therefore be invalid. IncomingProfiles retains it, EarlierClock preserves its full original predecessor, 和 the new eight-row product addresses the branch through the entire physical history.

This local prefix control is not a canonical actual196 witness. It prevents an unjustified branch elimination.

## Eight-row physical binding

With `k=m+3`, the original row widths relative to `2*k` are `[0,1,1,1,2,3,3,3,3]`, 和 the eight carry bits are `[1,0,0,1,1,0,0,0]`. The first three input restrictions apply to `q0`, not to final emitted letters. Every transition emits the next original row through a full `nextColumns` equality.

At column `k`, the even/odd terminal aliases propagate the original centers through all eight layers. The resulting flush is exactly

```lean
PhysicalFlush (ports8 k q k) [] none
  [q 8 k] (some (q 8 (k+1)))
```

The final B prefix supplies `q8(k)=11`. The same final canonical digits, overflow, 和 `Palindrome(step n)` supply `q8(k+1)=0`. The target grammar consumes the last `[11]` from state `7` to state `8`.

Independent source review found no concrete semantic/API mismatch. It checked the released six public aliases, widths, original inputs, full original successor equalities, every center handoff, 和 the final canonical binding. This is source evidence only; the two adapter endpoints remain uncompiled. The complete center map 和 exact reviewed hashes are in `review/BEightPrefixActual_source_review.json`.

## Saved diagnostics 和 retained obstruction

The eight-row generator report records 95 states, 95 port tuples, 110 edges, 和 zero terminal records for clock `10011000`, original prefix `[11,7,0]`, even source width, minimum B gap `4`, 和 final center `0`. The pending Lean tree matches the saved `fset.lean.txt`. Review did not rerun the generator or recompute closure. The report remains explicitly `UNVERIFIED_COMPUTATIONAL_DIAGNOSTIC`; the Lean finite checks are pending.

The bounded nine-row diagnostic used clock `100011000` 和 overapproximate input restrictions `[10]`, `[3,12]`, `[9,18]`. It stopped with `complete=false` after recording 20,011 states, 13,921 port tuples, 37,364 edges, 和 five terminal records. The incomplete graph provides no exhaustive nine-row conclusion.

The saved recovery script follows existing terminal paths rather than restarting the search. Its Python-only report records five ordinary reverse-add controls from arbitrary seeds, including `9391995599996000070001`, with the final B prefix, center zero, 和 a palindrome at the following step. These controls use one of the exact two retained source prefixes. No actual196 orbit membership is claimed.

The new `BNineClockControl` source formalizes the adjusted seed `3391995599996000070007`, which preserves the full source column word 和 first ordinary successor. Its 16 pending endpoints include all 11 canonical rows, all 10 full successor joins, first palindrome at step `10`, exact coefficient rows/carries, nonfull B configuration with `m=8`, all 10 old W3 source guards, divisibility by `11`, 和 the explicit congruence

```lean
orbit seed k.val % 9 = orbit 196 (k.val + 2) % 9
```

The congruence is the stated phase shift by `2`; it is not an assertion of actual196 membership. Its independent Python arithmetic receipt records exit `0`, but its Lean source remains uncompiled. The accepted earlier `DeltaOneControl` was not modified.

NinthProfiles excludes `[10,3,18]` through the old guard 和 retains `[10,3,9]` 和 `[10,12,18]`. Both alternatives remain in NinthClock. No generic nine-row exclusion, P196 proof, or P196 counterexample is claimed.

## Remaining verification obligations

All nine new sources require strict compilation, exact-object official replay, 和 imported public-endpoint axiom audits. Consumers of the pending six-row chain additionally require that chain's genuine acceptance. Fixed lookup theorems can produce Lean's axiom-free print format; future audits must recognize that format as well as ordinary dependency lists. This checkpoint does not convert source review, diagnostics, or partial dependency success into acceptance.

## Payload

`MANIFEST.json` binds the SHA256 和 byte count of every payload file, excluding itself. `snapshot_origins.json` records original workspace-relative paths. Existing receipts retain their original timestamps, attribution, 和 status.

The archive contains all sources/reviews plus complete saved diagnostic graphs 和 transitions. The large nine-row graph/transition files are stored inside the archive; readable smaller files are also published directly. Generator/recovery scripts preserve their relative layout under `reproducer/`, including the exact `nonfull_b_math/global_binary_product.py` dependency. Fixed-prefix scripts additionally require the accepted P196 source closure referenced by the original receipts 和 ancestor packet; that closure is not duplicated.

`ARCHIVE.json` beside the archive records its exact size, SHA256, 和 unpacked file count. No compiled object, fabricated ledger, private conversation, or credential is included in this pending-source checkpoint.
