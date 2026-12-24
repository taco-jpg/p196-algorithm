# K1 parity-flip all-positive-advance formalization

## Mathematical scope

The original finite odd-overflow tables in `P196.K1Finite.K1Twist` are extended to every natural start phase and every positive advance. The existing lattice definitions, overflow sums, mismatch counter and finite table theorems are unchanged.

For `lat_rec0` and `lat_rec1`, for every `t,d,e : Nat`, `1 ≤ d` and `e ≤ 1`, the exact statement is

```lean
K1Twist.OddComplement L t d e ↔
  (e = 0 ∧ d % 80 = 18) ∨ (e = 1 ∧ d % 80 = 62)
```

Here `OddComplement L t d e` means precisely

```lean
L.G t d % 2 = 1 ∧ L.mis t d ((L.G t d + 1 - e) / 2) = 0
```

For `lat_rec2` and `lat_p12m9`, that conjunction is impossible for every positive advance and either starting parity. Two successive rec0/rec1 coefficient complements with parities zero then one require a positive multiple of 80 total steps; 18 followed by 62 realizes equality at the coefficient level.

This completes the missing all-positive-advance odd-overflow coefficient reduction identified in `reports/PaperProofAutomatonAudit.md` for `reports/Agent14ParityFlip.md`. It does not prove a steady-carry complement, a physically realizable finite centre, or a property of the actual orbit of 196. Those source obligations remain separate.

## Existing results reused

- Original `K1Twist.G_add`, `G_mod`, `G_period` and `mis_congr`.
- Original concrete lattice shapes, period data and every finite `*_t*_table` theorem. The finite tables are used through their existing proofs; their searches are not reimplemented.
- Original all-positive-advance even-overflow exclusions remain intact.

## New source and endpoint correspondence

| Module | Public endpoints | Purpose |
| --- | --- | --- |
| `ParityFlipReduction` | `reduce_positive_remainder`, `half_shift_mod`, `oddComplement_congr`, `oddComplement_positive_iff`, `mis_start_mod`, `oddComplement_start_mod` | Reduces arbitrary positive advances to the positive representative `(d-1)%L+1`, preserving the exact residue, target phase, overflow parity and centre shift modulo the row width. |
| `ParityFlipScan` | `flipList_scan_iff`, `odd_complement_iff_mem_flipList_scan` | Proves that the original scan membership means exactly an advance in its stated interval with odd overflow and zero original mismatch count. |
| `ParityFlipClassification` | `rec0_oddComplement_all_d_iff`, `rec1_oddComplement_all_d_iff`, `rec2_no_oddComplement_all_d`, `p12m9_no_oddComplement_all_d`, `rec0_two_stage_lower_bound`, `rec1_two_stage_lower_bound`, `rec0_two_stage_sharp`, `rec1_two_stage_sharp` | Combines the symbolic reduction with the existing tables to obtain the complete classes and their two-stage consequence. |

All names above are in namespace `K1Twist`, and all source paths are under `lean/P196/K1Finite/`.

## Verification evidence

The theorem source is fixed by commit `8ae6e20ff03cb9703c8dd09dce3e61a7a4b04f85`. Actual GitHub run `51658630343`, job `159682090883`, passed the exact four-module build, the unchanged canonical verifier in changed mode, all four official kernel replays, and all sixteen registered endpoint axiom checks. The fourth module is the unchanged original `K1Twist` prerequisite, recovered after a documented original-cache miss; it receives no new mathematical credit.

The complete original artifact is stored losslessly in commit `93a1dcb9187fd16d0b921d399fbe0422bf17ab32`, under `research/checkpoints/serotine68-k1-parityflip/attempts/ci51658630343/`. Its SHA256 is `7693220fc4a02e14dadae1e355887934fd828352ba06f0b9a589493665dc5205`. The artifact includes actual source/object/trace bytes, raw logs, the official replay ledger and complete canonical report.

The extra imported explicit-type audit initially failed only unused forall hypothesis binder names under `warningAsError`. The repair prefixes those names with underscores and does not alter any proposition or theorem source. The audit-only continuation passed in run `51659679439`, job `159685571622`, at commit `e8b5df59b8a7e6fdfcd260fb3d32a75babd343b2`. It checked all sixteen explicit endpoint types and axiom lists in 0.716 seconds, with zero new project builds or official replays. The four previously accepted objects remained byte-identical. Its actual completion receipt SHA256 is `4f0ced470ce9ea38ead4781b3deeef5c832b47b374fc9c2c70c40c39b22008b4`. The composed package is fully accepted within this exact changed-only scope.

Allowed observed axioms are `propext`, `Quot.sound` and `Classical.choice`. No `sorry`, `admit`, custom axiom or kernel-bypassing computation is introduced.

## Selective integration contract

Integrate the three named source files and `lean/registry.d/K1ParityFlip.json` together with the final verification evidence. Preserve the original verifier, toolchain, Lake configuration, original K1 module and all existing registries. Update only the Agent14ParityFlip statement-level coverage to mark the all-advance odd coefficient reduction complete, retaining the steady-carry and physical-alignment obligations. Regenerate the canonical catalog with its existing maintenance tool and run its existing checks. The finite CI workflow and preparation-only variants need not become persistent workflows on main.
