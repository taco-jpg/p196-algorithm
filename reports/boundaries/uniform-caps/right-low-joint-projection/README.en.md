> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/reports/research/AAECJointLowProjection/README.md). The [preserved original](README.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Accepted shared-carry joint low-frame projection

## Result

`P196.UniformCapGluing.RightLowJointProjection` proves that adjacent low-frame outputs use the same physical exterior carry pair. The paired support relation is stronger for local propagation than independently selecting each output's carry witnesses.

The padded original 228-step adapter covers every transition, including the closing edge, arbitrary rotation, variable row widths, and the moving boundary at source column 0. At that boundary the first target output is the actual collar value. The interior specialization preserves adjacent free-column indexing.

Public endpoints:

- `N76RightLowJointProjection.physical_low_joint_projection`
- `N76RightLowJointProjection.right228_low_joint_padded`
- `N76RightLowJointProjection.right228_low_joint_projection`

No converse from local support to a physical cap is claimed. P196 remains unresolved.

## Actual verification

Source SHA-256: `51757c26ee84d4eda92f51a003d381f499e3c946e00a9a60fb24705a29a3faf7`.

Object SHA-256: `e6d7bdf13131de7779925a2081ffcbd21c8a5c572a5f76e68463e19b156b905c`.

Strict Lean compilation exited 0 in 5.700192353 seconds. The official independent checker replayed the same object with exit 0 in 1.731854478 seconds. All 107 accepted dependency source/object pairs remained byte-identical; no accepted dependency was rebuilt. All 3 public endpoints depend only on `propext` and `Quot.sound`.

The unchanged target runner, pinned Lean 4.19 compiler, pinned official checker, 8 GiB memory ceiling, 1200-second CPU ceiling, and single-CPU setup were retained. A disk guard stopped an earlier preparation before compilation; that record is preserved separately. Exact-byte read-only hardlink deduplication restored space without changing proof, runner, or accepted dependency bytes.

## Durable recovery

Verified object archive: [P196_RightLowJointProjection_Verified_000001.tar.gz](https://chatgpt.com/library?file_id=libfile_195ab7a3ee588191ab9eef8b1729574b&account_id=personal), Library version 0.

Archive SHA-256: `2446cd74ce3521248dde5012c5e126095313320c6d4235bdb9aa134c3102cccd`; 186588 bytes, 13 members. Accepted source/object bytes, actual gate outputs, original input manifest, exact runner, source review, and recovery locators are retained.

The complete accepted dependency archive is retained in the earlier low110 object archive identified in `RECOVERY_LOCATORS.json`. `INDEPENDENT_ACTUAL_REVIEW.json` binds the exact accepted source, object, gate report, and unchanged dependency closure.

## Publication scope

These files publish the accepted result and actual evidence. They do not claim that canonical main already contains this new active Lean module. Canonical integration must pass the repository's unchanged changed-module gate.

## Canonical intake snapshot

The report source snapshots use the `.lean.txt` archival suffix. Their bytes and immutable original paths are recorded in `../UniformCapPairConstraints/integration_source_manifest.json`; failed variants remain unaccepted. The byte-identical accepted active sources are proposed under `lean/P196/UniformCapGluing/` in the separate four-module intake. Its canonical changed-closure gate and main publication remain pending; the actual standalone acceptance above is unchanged.

The original standalone input contract is retained byte-for-byte as `INPUT_MANIFEST.json.txt`. It records that earlier runner's overlay and archive layout, not the canonical checkout. Its original filename, Git identity and byte hash are mapped in the canonical intake manifest; the actual successful source/object receipts remain separate and unchanged.
