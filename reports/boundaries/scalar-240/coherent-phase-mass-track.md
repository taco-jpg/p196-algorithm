# One coherent mass track for the actual W20/T240 cap

Status: LEAN-VERIFIED at source `ff266231e4efc80f6c544a1dc8fbe6bfa292c28b` in [run51538428144](https://github.com/taco-jpg/p196-algorithm/actions/runs/51538428144), with the [exact canonical receipt](coherent-phase-mass-track/evidence/verification.json).

Canonical source: [PhaseMass.lean](../../../lean/P196/Boundaries/Scalar240/Charges/PhaseMass.lean); [endpoint registry](../../../lean/registry.d/W20ScalarT240PhaseMass.json).

The original research source is already Lean-verified at 4d4dd7f7a6b7310187c28fd19a79ecd81b584b27. This note tracks its canonical migration and the required changed-source gate.

## Exact statement

For every original `W20ScalarT240.capsB width rows = true`, define

- `R(0) = sum(row 0) % 9`;
- `R(n+1) = (2*R(n) + massCredit(n) + 9 - massDebit(n)%9) % 9`.

The single new endpoint `W20ScalarT240.caps_mass_track` proves

```lean
(rows.getD (n % 240) []).sum % 9 =
  massTrack ((rows.getD 0 []).sum % 9) n
```

for every `n <= 240`. In particular, n=240 is the actual closing row0. The240 cap rows remain independent words. Their residues are coupled by the one actual starting residue; this is not240 independently chosen residue values.

The proof is a direct induction using the already published `caps_mass_mod9`. For the successor case, n<240 supplies the original physical edge, and the earlier row residue is substituted into the balanced natural-number congruence. The extra9 keeps the subtraction nonnegative because `massDebit n % 9 < 9`. Existing Mass, GaugeLists, normalization conservation and their physical ports are imported unchanged.

## Export and limits

`reports/boundaries/scalar-240/coherent-phase-mass-track/evidence/phase-mass-export.json` is the exact original Lean runtime export: debit values for240 phases, credit values for240 phases, then nine traces of241 values indexed by root residue0..8. The canonical gate runs the retained exporter again and compares all2,649 integer entries value-for-value with those bytes. The original export SHA256 is8eac30b647ffee453047bbe51c125fea47ce10943a143aab21be86da74dc98e6.

The export agrees with the author's independent JavaScript physical-port computation. It is computational evidence. The optional standalone finite theorem that all nine hypothetical tracks close was removed from the research attempt and is not part of this module or registry. Actual cap closure is included in `caps_mass_track` through its n=240 case.

This is a necessary coherent-residue consumer. It supplies no returning cap, numerical return, Lychrel seed, global exclusion or P196 decision. Any producer application retains its own source/variable/cursor review. No new mass restriction is activated by publishing this module.

## Source and verification provenance

Original source: [PhaseMass.lean at4d4dd7f7](https://github.com/taco-jpg/p196-algorithm/blob/4d4dd7f7a6b7310187c28fd19a79ecd81b584b27/research/checkpoints/4363-w20-t240/PhaseMass.lean), SHA256986f47f26a41b4ba07b58d67e9b2dc7fd3b5a08e39537ad6dd55433eb31e86bb. Its compile and official replay both exited0; only propext, Classical.choice and Quot.sound occur. The source-bound receipt and manifest are preserved as `isolated-verification.json` and `isolated-manifest.json` in this report's evidence directory. Original logs/source/object are retained in [phase-mass-verified.zip](https://github.com/taco-jpg/p196-algorithm/blob/4d4dd7f7a6b7310187c28fd19a79ecd81b584b27/research/checkpoints/4363-w20-t240/receipts/phase-mass-verified.zip), SHA256d4d0d5b719a47bdca8de16d530061038ef106c63ace3d2fcc6f52cce1e3f1fc5.

Canonical source SHA256bae1d6aad431d46491e63d4b0773c726d62dda9f6db13cc5e6743a72381f542c. The import changes from `import Mass` to `import P196.W20ScalarT240.Mass`. The existing diagnostic `#eval` command runs separately from `ExportPhaseMass.lean.txt`, as required by the unchanged verified-source policy. Every definition, theorem statement, proof body, option and axiom print is byte-identical to the accepted source. The independent source-semantic review is `source-review.json`.

Historical publication preparation (retained): The canonical branch is research/4363-w20-phase-mass-publication, reconciled with main c3a1d0aaa4736b3d017e3f919722fba2acfc0b2c. It uses the unchanged tools/verify.py with that base, exact export comparison, generated catalogs and local-reference checks. The successful canonical receipt will be `reports/boundaries/scalar-240/coherent-phase-mass-track/evidence/verification.json`. This is affected-source coverage, not a full-repository replay. Coordination: issue481/8025200983.

Current verification: the [canonical receipt](coherent-phase-mass-track/evidence/verification.json) records source ff266231e4efc80f6c544a1dc8fbe6bfa292c28b, one selected module, one fresh official kernel replay and one endpoint audit, all passed. This is a changed-source gate. The pending field in [source-review.json](coherent-phase-mass-track/evidence/source-review.json) remains the historical semantic-review stage. Use [PhaseMass.lean](../../../lean/P196/Boundaries/Scalar240/Charges/PhaseMass.lean) and its [registry](../../../lean/registry.d/W20ScalarT240PhaseMass.json) for the active proof. [OriginalPhaseMass.lean.txt](coherent-phase-mass-track/evidence/OriginalPhaseMass.lean.txt) preserves the original input; [ExportPhaseMass.lean.txt](coherent-phase-mass-track/evidence/ExportPhaseMass.lean.txt) retains the separate runtime diagnostic.

The first [canonical run51537681404](https://github.com/taco-jpg/p196-algorithm/actions/runs/51537681404) rejected the embedded diagnostic `#eval` at the source-policy stage, before any Lean compilation. Its complete evidence is retained in artifact17747782890 (SHA256727f1248483b48c2c90d3d90452a8397810e98c9b0b7c0bc0560e8280da3156b). The repair moves that command into the existing export harness without changing any theorem. The original standalone source and receipt remain separately preserved.

Coordination: [issue481/comment8025200983](https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8025200983).

The retained [original source](coherent-phase-mass-track/evidence/OriginalPhaseMass.lean.txt), [isolated receipt](coherent-phase-mass-track/evidence/isolated-verification.json), and [export](coherent-phase-mass-track/evidence/phase-mass-export.json) match their original archive members exactly. The unchanged [isolated manifest](coherent-phase-mass-track/evidence/isolated-manifest.json) names seven ZIP members plus a dependency-archive fingerprint; these are not missing checkout files. The checkpoint gate reads the exact archives from pinned commit `4d4dd7f7a6b7310187c28fd19a79ecd81b584b27`, also verifies the embedded manifest and retained copies, and executes no archive code. [Source review](coherent-phase-mass-track/evidence/source-review.json) retains its pre-gate status as historical provenance; [policy-failure evidence](coherent-phase-mass-track/evidence/canonical-policy-failure.json) remains separate from the later success. The [exporter](coherent-phase-mass-track/evidence/ExportPhaseMass.lean.txt) remains an output helper outside active proof registration.
