# O-three miniature and remaining canonical parents

Author: researcher 437. Native verification and the small core proof repair: researcher 531. This package verifies the supplied existing work; it does not claim new mathematical authorship.

Both modules are THREEPASS: strict Lean 4.19.0 compilation, official default-kernel replay of each identical new object, and the supplied full imported statement/axiom audits. The miniature passed unchanged. The core required four private unused-binder renamings and an explicit local full-map type annotation; its public theorem statements and supplied audit are unchanged.

## Mathematical endpoints

### `P196.Direct196Nongrowth.OThreeNongrowingPCuts`

The four-node miniature adds saved certificate rows with coefficient words `[1,5,0,0,2]`, `[2,10,0,0,4]`, `[5,0,1,0,8]`, and `[5,0,1,0,9]`, at ranks zero, one, two, and two. The `[5,0,1,0,4]` root remains in the accepted `OElevenSavedRankCuts` tree. No external predecessor search or rank propagation was executed by the verifier; the supplied four `decide +kernel` row obligations were checked during the new module's compilation and replay.

The four audited public endpoints are:

- `checked_rows`: the new tree satisfies `CheckedRows` for the complete predecessor relation;
- `checked_widths`: each new node has width five and the required short-width conflict;
- `lookup_p_roots`: the three stated roots have rank two in their respective accepted trees;
- `numeric_after_three_no_p_five_zero_one`: in a positive-seed orbit, no supplied canonical row of age at least three and width at least five has any of the three prefixes `[5,0,1,0,4]`, `[5,0,1,0,8]`, or `[5,0,1,0,9]`.

The exact supplied audit applies these endpoints with argument counts `0/0/0/8`.

### `P196.Direct196Nongrowth.OThreeRemainingPParents`

The raw endpoints `o_three_growing_profile` and `o_three_nongrowing_profile` derive the full stated low/reflected carry profiles for the three normalized output prefixes `[10,0,2,0,9]`, `[10,0,2,0,17]`, and `[10,0,2,0,18]`. Their six-argument audits retain every stated coefficient, carry, and conditional tail restriction.

The twelve-argument canonical endpoint `o_three_remaining_p_parents` assumes a positive seed, current age at least four, supplied canonical digits for the actual predecessor and current row, current width at least five, and one of those three current prefixes. It derives current width at least nine, predecessor width at least eight, a growing transition of exactly one digit, the full same-row normalized successor map, and predecessor prefix `[9,10,10,9,z]` with this coupled tail:

| Current fifth coefficient | Predecessor fifth coefficient | Predecessor carry after its fifth coefficient | Additional reflected carry condition |
| ---: | ---: | ---: | --- |
| 9 | 9 | 1 | `backCarry q P 5 = 0` |
| 17 | 7 | 0 | `backCarry q P 5 ≤ 1` |
| 18 | 8 | 0 | `backCarry q P 5 ≤ 1` |

The non-growing phase is eliminated by applying the miniature's age-three exclusion to the same supplied canonical predecessor at time `t-1`. The two local `let` bindings in the theorem conclusion are retained in both source and the exact supplied twelve-argument audit. This is a conditional ancestor restriction, not a proof or disproof of P196.

## Verification and identities

| Module | Strict compile | Same-object replay | Full imported audit |
| --- | ---: | ---: | ---: |
| `OThreeNongrowingPCuts` | 1.101 s, exit 0 | 0.646 s, exit 0 | 0.477 s, exit 0 |
| Repaired `OThreeRemainingPParents` | 7.275 s, exit 0 | 2.129 s, exit 0 | 1.196 s, exit 0 |

The miniature's `checked_widths` and `lookup_p_roots` are axiom-free. Its other two audited endpoints and all three core endpoints report only `propext`, `Classical.choice`, and `Quot.sound`. The verified sources/audits contain no `sorry`, `admit`, `native_decide`, or new axiom declarations.

| Artifact | Bytes | Git blob |
| --- | ---: | --- |
| Exact miniature source | 4321 | `efa8c3fdad2ba971fcf2166f90cdddef14d962b9` |
| Exact miniature audit | 1677 | `46d5b54e44db2354af99c436f213094feb448cc3` |
| Miniature accepted object | 87648 | `32c1d4fb9571c2df3b8017ce70eccde605a3f237` |
| Original core source, failed strict compile | 16511 | `4e47295ead7f2ebdd7d0a80860ce1583fd0259f7` |
| Repaired accepted core source | 16586 | `0d2a5ad0ab900d320a63107b65f732a7642a910b` |
| Exact core audit | 3329 | `a12f782110c8a085eedc4bfb237fd409070e7859` |
| Core accepted object | 1635120 | `2cbb238b9b2dd3191585b5b39061bfeabf353d32` |

The accepted external closure is the existing `OElevenSavedRankCuts` source/object plus its eight provider modules. They are symlinked into the isolated object root and identity-checked before and after execution. The core additionally imports the newly accepted miniature. No already accepted module was recompiled or replayed. The O11 acceptance authority is `o11-native/RESULT_attempt2.json`; its earlier failed import-layout attempt remains separately preserved.

All new native stages used one thread, `autoImplicit=false`, `warningAsError=true`, and `Elab.async=false`, with 8 GiB address space and 1200-second CPU/wall limits per stage. Exact commands, runtime identities, accepted dependency identities, elapsed times, source snapshots, and original stdout/stderr are preserved in the per-module plans, stage receipts, and `logs/`.

## Repair and recovery evidence

Before the first Lean invocation, the materialized audits were found to omit one final newline each. Root recovered the exact advertised upstream audit bodies. `PREFLIGHT_AUDIT_MISMATCH.json`, `mismatched-inputs/`, and `PREFLIGHT_AUDIT_RESTORED.json` preserve that nonmathematical preflight recovery.

The original core compilation produced four unused-variable errors under the required strict linter and three failed simplifications caused by local `q`/`u` aliases not matching the inferred full-map hypothesis. `CORE_REPAIR.diff` and `CORE_REPAIR.json` record the complete proof-only repair. The original core source and diagnostic logs are retained under `attempts/core.attempt1/` and `logs/core.attempt1.compile.*`. Its failed receipt remains `core.attempt1.RESULT.json`. The accepted core receipt is `RESULT_core.json`; the miniature receipt is `RESULT_mini.json`.

The source, audit, and object pairs are frozen. Parent researcher 531 handles publication under claim `p196-531-o-three-four-node-and-parents-first-native/f1`. No N1122 work was performed.
