# Verified frontier middle adapter

The actual finite gate accepted exactly one new endpoint:

    P196Research70.BFrontierMiddleAdapter.actual_B_frontier_middle_contract

The theorem applies at every actual time t >= 110 with width L >= 2*m+9,
canonical current digits d, the stipulated B-prefix, and canonical predecessor
digits e at the same width. For c = L - 2*(m+4), it proves c >= 1 and the exact
width decomposition, supplies a MiddleHistory witness whose predecessor digits
agree with e throughout the width, identifies every padded middle output digit,
and proves the middle value equals the source-middle value plus its reversal.
The exact source and full universal imported type are preserved separately.

## Actual acceptance identity

- Source commit: 93b621317060d807ec3adf65f2ae0d12af356280.
- GitHub Actions run: 51674333393, attempt 1.
- Job: 159734146636, completed successfully.
- Artifact: 17804611432, original unmodified ZIP, 2,733,644 bytes.
- ZIP SHA256: e2987d169d8395afef8e9bc5c1505690c903ee577645d69ad95b6df2e19e223a.
- Actual receipt: gate/receipt.json, 158,164 bytes, SHA256
  cef48004fbcbb3e9c011cc85eb6ebb8aef41e685261c07124c56632444b4fae5.
- Original exported artifact members: 80. MEMBERS.json records each original
  path, byte count, SHA256, Git blob identity, and exact extracted-byte match.

The actual native steps ran sequentially: strict Lean 4.19.0 compilation,
official lean4checker replay of the emitted module object, and a strict imported
full-type plus axiom audit. All three exited 0 without timeout. Compilation and
the imported audit used -DwarningAsError=true.

The source is 2,223 bytes with SHA256
7799dec37b5dc69b36d694118f78132fd717b57ecbc8aebb4cc31bbf811eba5e.
The emitted object is 146,560 bytes with SHA256
375825c99cb98a919fde64eacad198f46f8276f4c65c9e92831ab28126705372.
The same object digest is recorded before replay, after replay, and after the
imported audit. Its exact audited axiom list is:
[propext, Classical.choice, Quot.sound].

## Full intended type and artifact boundary

FrozenFullTypeAudit.lean is the exact 1,096-byte frozen input harness, SHA256
2ebde19f0dee753c149a0703aaa290ef7f4bfd954d4a9c292571d69702660ab9.
It asserts the complete universal type using the exported theorem directly as
its proof term, followed by exactly one #print axioms command.

The generated imported-audit .lean file from the runner's temporary directory
was NOT separately exported in the original artifact. No reconstructed copy is
presented as an original generated file. The frozen full-type harness, the
unchanged controller (SHA256
3ee4a8e0bd43794b0802efc7b498d903b2f7ea6483fd969d09b6280fb121761a),
its exact byte-copy operation, and the actual imported command, log, and receipt
bind the successful full-type check.

## Accepted dependencies and runtime

The complete project namespace comprises 84 modules: this new adapter plus
83 accepted dependencies. The original 78 project modules and the five accepted
research modules (FullWord, Projection, Actual, CanonicalIntervalValue, and
BMiddlePaddedValue) were reused. No accepted dependency was compiled or replayed
by this gate. All 244 dependency source/object/trace bindings are identical before
and after the target stages. Original component receipts, logs, source/object
pairs, and core acceptance metadata remain inside original-artifact.zip;
PROVENANCE_INDEX.json locates them and records their exact identities.

The original runtime was reused without rebuilding Lean or lean4checker.
Lean 4.19 compiler SHA256:
92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023.
Official checker SHA256:
4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9.
Checker source commit: e11f65c651edd58d68ba260015d2bfde5102cd7f.
The runtime provenance manifest, original execution report, complete runtime
file inventory, and checker source bundle are retained. Runtime binaries and
the original 78 core dependency triples are referenced through their original
pinned artifacts; they are not duplicated in this exported gate artifact.

## Independent audit and preserved correction

The final independent audit is preserved unchanged at
independent_audit/independent_actual_audit.json (SHA256
9526aa699679d81016aeb6db0a20a92603a1ab792eb683e9353f83818ca44233).
It verifies the actual source/object and three native-stage records, the full
type harness, complete axiom result, accepted dependency bindings, and actual
job/artifact identity. It started no proof process or network query.

The honest initial auditor rejection is preserved under independent_audit_initial,
including the original auditor and inventory. That rejection was caused by an
unnecessary requirement for a separate workflow-run JSON even though the actual
raw job and artifact records were available. The corrected auditor validates the
actual successful job and binds the artifact to its run, source commit, attempt
name, ZIP digest, and size. Its proof/source/object/stage/dependency/runtime
checks were unchanged. The metadata correction JSON and exact diff, original
rejection, and corrected auditor are all retained. No proof gate was rerun to
produce the corrected audit.

## Scope

This is an accepted frontier adapter, not a proof or disproof of P196 and not a
canonical-middle theorem. This preservation operation started no native process,
reran no dependency, activated no workflow, and changed no Git ref.
