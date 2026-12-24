# Accepted actual196 padded-middle contract

`P196Research13.BMiddleActual.actual_B_middle_contract` passed strict Lean compilation, unchanged-object official kernel replay, and its separate imported axiom audit in [run 51664353062](https://github.com/taco-jpg/p196-algorithm/actions/runs/51664353062), at source commit `cc43c239cf8ebe4d8c3ced3bfa6d2dd93efb39f8`.

- Lean source SHA-256: `318b662ffacd6ec80e5620960a2da22448ea38775a2bd18fa662d382369308fe`.
- Accepted object SHA-256: `fadb78b5d7093bf513e6acaaa80757cd1ccc74ffccc9ab63eea6b1387179a2d6` (287,920 bytes).
- Compile / official replay / imported audit: **0 / 0 / 0**, respectively 0.811464301, 0.521374233, 0.562017764 seconds.
- Exact endpoint axioms: `propext`, `Classical.choice`, `Quot.sound`.
- Three new native stages; zero repeated accepted proof stages.

## Exact mathematical result

Let `k=m+4` and `L=2*k+c`, with natural `t,m,c`, `t>0` and `c>=1`. Assume the supplied digit function `d` is the canonical representation of the ordinary196 iterate at time `t`, of width `L`, and its first `m+4` column sums equal `ZeroGapB.target m 11`.

The theorem constructs `MiddleHistory t m c d`, retaining a **single original predecessor digit function** `e` with all eleven fields:

1. The actual predecessor digits `e`.
2. Their canonical representation of `orbit 196 (t-1)` at the same full width `L`.
3. Zero final carry of the full predecessor computation.
4. The predecessor prefix `ZeroGapB.source m`.
5. Equality of every full successor column sum with the supplied current actual row.
6. Zero carry at the left middle boundary `k`.
7. Zero carry at the right middle boundary `k+c`.
8. Zero final carry in the original sliced middle computation.
9. Preservation of its padded width `c`.
10. Identification of its input coefficient function with the column sums of the original middle digits `i -> e(k+i)`.
11. Equality of every middle successor column sum with the corresponding coefficient of the supplied current actual row.

The theorem requires neither a palindrome premise nor a first-hit premise. It works at arbitrary positive middle width `c`. The middle digits are padded and may have leading zeroes; the theorem makes no canonical-middle assertion. This is a necessary structural fact about the original ordinary196 history, not a verdict on P196.

## Argument retained by the Lean proof

The established actual B-predecessor theorem supplies the original canonical row and its source prefix. Canonical uniqueness identifies its whole successor with the supplied row, so both reflected digits used by every coefficient belong to this same history. The accepted `source_shell_boundaries` theorem then gives zero carries at both inner shell boundaries.

`BMiddleProjection.zero_boundary_middle` transports the full carry and output equations to the padded middle with zero incoming carry. Zero outgoing carry preserves its padded width. The reflected index identity aligns both terms in each middle successor column sum. `same_middle_column_sum` identifies the middle input with the actual sliced predecessor digits. The wrapper packages these already proved identities together without selecting an independent word or changing any original row.

The only repair after the preceding failed run was record layout: the eleven existing named fields were placed at equal indentation on separate lines. Their values, both remaining proof bodies, theorem statement and imports are unchanged. Original failed run 51662260380 and its complete artifact remain preserved at commit `8b9c4572cddec5918bc678e24e07cab77714a0e7`; its failure was never relabeled as success.

## Original four-module plan

| Module | Public endpoints | Actual accepting run | Accepted object prefix |
|---|---:|---|---|
| `BDeltaOneFullWord` |9|51658255092|`274d5e8c`|
| `BDeltaOneExactValue` |7|51662260380|`6d75a6f3`|
| `BMiddleProjection` |2|51662260380|`9a1d84cc`|
| `BMiddleActual` |1|51664353062|`fadb78b5`|

All 19 endpoints are now individually accepted. The final run restored only its required accepted FullWord and Projection imports, together with the unchanged 78 accepted P196 imports. ExactValue's accepted object was already published and is not imported by this last wrapper. No accepted native stage was repeated, no acceptance ledger was fabricated, and no whole-project build claim is made.

## Genuine verification records

The unchanged complete artifact is `artifact17799348892.zip`: 2,169,299 bytes, SHA-256 `59da7e147878f7ed7050e3e60f53d7c8ada569d11c89b0a2192d6c7370a84e23`. It preserves all original stage records, UTC timestamps, commands, working directories, environment settings, source and object identities, standard-axiom output, imported dependency attribution, runtime provenance, and prior failure binding. Selected originals are also published directly beside this README.

`review_evidence.py` checked all regular archive members against their extracted bytes, every frozen prepared file, all three exit codes and log hashes, the exact public audit, source/object stability, and zero repeated accepted stages. It starts no native proof process. Its result is `accepted_final_middle.json`. The official Lean 4.19 compiler and checker are the unchanged pinned runtime; their hashes and source commit are recorded in the original receipt.
