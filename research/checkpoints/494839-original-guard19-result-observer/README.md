# Guard19 original-result observer

Current checker: 191e4a1449c4f8d64af39aff3aa2f623e25c57a5
Expected plan: 41fb5ca9f87e7b387ef41319646a26b565e041ae
Current input schema: 575af6f4a0f5bf4d22187d0d7c5a357345ad53b2
Unbound input template: c3ab142d1aa2894a36646e1ce6edab08ac2db38e

This is a read-only result observer. It launches no compiler, controller, provider, imported audit, network request, workflow, ref mutation or registry write. The expected plan is an immutable contract, not live outcome evidence.

## Invocation

Load the exact checker and expected-plan UTF-8 from their immutable blobs. Parse the unbound template and fill only actual Root-authenticated custody fields. A host can expose the function without a module loader:

```js
const observe = eval("(() => {" + checkerUTF8 +
  "; return observeOriginalGuard19; })()");
const report = await observe(
  expectedPlanUTF8,
  actualInput,
  async (relativePath, exactExpectedBytes) => {
    // Return a Uint8Array from Root's already recovered original byte store.
    // Enforce exactExpectedBytes here; the observer independently hashes it.
    return recoveredOriginalBytes(relativePath, exactExpectedBytes);
  }
);
```

There is no built-in network or archive reader. Do not substitute expected identities for bytes. Do not call a source or provider to supply missing evidence.

## Current original and recovery identities

Original run: 53021627327; original job: 164176009816; attempt: 1.
Original activation: 7ef6c9c8360672fd8058a93b540b408f06e7dc3a.
Prepared stage: bf732ddebe015109bc52a936e35b3d7fa91da2e1.

Root reported a terminal original job and unavailable original decoded job log. The observer makes no original-log acquisition claim.

Artifact mode is PINNED_ARTIFACT_DUPLICATE_CARRIERS_OMITTED.
It binds original artifact 18353680191, exactly 15,954,500 bytes,
SHA256 ab255220be3fdf24c68e1fc6b01e626b9120036c5a40cf63276aad7622773d46.

Exact read-only recovery source: 3a63b6423141b9f9283c03658d79288d3974e0cd.
Exact recovery workflow: 4d3d8e3a4de9ae7298820dc2ccedd09955d41706.
Root reported recovery run53023016363/job164180591084.
The recovered report locator supplied by Root is034f7966e0c76c96ab5dbf47f7396ad4c9abc57e. Supply its full byte/SHA/Git pin from the verified decoder inventory; this document does not invent the missing pin fields.

The Root-reported BATCH locator168b0793f35ed0112fcc9cde49179502025391f2 and cache locatorbefcb66276893391590aa98261e4b4a38c7341e2 are inputs through their recovered original paths. Their contents were not read or assessed in this authoring lane.

## Required input binding

Set origin.root_custody_record to the actual decoder/digest-custody review, not the final source-adoption record. This avoids a circular adoption prerequisite.
Set origin.original_inventory to the complete authenticated original inventory.
Set artifact_recovery.recovery_custody_record to the corresponding actual recovery-origin record.
These can reference the same actual custody report if that report establishes both original artifact identity and recovery origin.

Set artifact_recovery.report to:
- path: RECOVERY_REPORT.json
- pin: the complete actual byte/SHA256/Git identity of that report.

Set artifact_recovery.recovery_run_id/job_id to the actual recovered run and job.
Set root_authenticated_original_custody, complete_output_inventory and root_authenticated_recovery only after Root has verified those facts.
Record the actual successful evidence-reacquisition count; artifact mode does not pretend that the authorized recovery download was absent.
Keep original_run_reexecutions=0 and original_decoded_log_acquired=false.

Normalize input.members from ALL original ZIP inventory rows:
```js
const members = recoveryReport.inventory.map(r => ({
  path: r.path,
  pin: { git_blob: r.git_blob, bytes: r.bytes, sha256: r.sha256 }
}));
```
The derived RECOVERY_REPORT.json is not itself an original ZIP row. Supply it separately through the same local reader. Root reported187 original entries:128 emitted and59 omitted. Those are reported facts to be joined against the actual report, not expected source outcomes.

The reader supplies the128 emitted original files plus the derived report. It is never asked for the59 allowed omissions in artifact mode.

## Exact omission scope

The complete report is byte-hashed first and must bind the exact original artifact, original run/head, recovery run, no proof/audit execution and no original retry.
Its complete original inventory must match the normalized catalogue, including every original path, byte length, SHA256 and Git identity.

Only the58 predetermined prior payload paths and prior_object_carriers/CARRIER_CATALOG.json can be omitted. No new source, source receipt, source object, imported driver, audit receipt, audit output or audit object can use this shortcut.

The catalogue is deterministic original Python sort_keys JSON from the unchanged58-provider descriptor. Its computed expected identity is2f8c686c047d4dbb425657eab279b779cb1c8532,39,763 bytes,SHA25635bcc20c0dafd43cc96145c77258157bbcab54453843b50b044068ce0ecc2afc. This expected identity is not custody by itself: an exact authenticated original-artifact inventory match is required.

All58 original restoration receipts are still read and hashed. Their full source/object and original qualification records are matched to canonical fingerprints derived from exact already-adopted Guard18 cache/adoption records.

Foundation retains the exact4,623,361-byte compressed carrier2872ff56eb3ebb460810ea86a150f475adc8d97a and qualified13,922,984-byte raw identity63f80c5d3211e3835241337b7622593246519fb3. No raw Git publication is assumed. The other57 raw identities remain exact. No new decompression or provider-byte read is claimed for omissions.

## Adoption and failure semantics

A new source is an adoption candidate only after all of these actual records agree:

1. Exact source bytes, SOURCE_CONSUMED target/command/limits, and PROCESS_STARTED witness.
2. Source receipt PASS, exit0, candidate object identity and exact ordered allowed-axiom output.
3. Exact imported driver bytes, pre-entry AUDIT_ENTRY, PASS type receipt, exact type count and ordered audit output.
4. Exact original source-object bytes and original imported-audit object.
5. QUALIFIED_RECEIPT with statusPASS and usable_fresh_object=true, retaining both exact receipts.
6. Matching verified_new_guard_objects entry in the complete fresh-cache manifest.
7. Exact batch source/type-call counts, dependency blocks, restored scopes and zero-replay fields.

Source PASS alone never admits an object. Type REJECTED/TIMEOUT remains final IMPORT_TYPE_AUDIT_REJECTED, with its inner disposition and held object preserved.
A consumed marker is not a process-start witness and never permits replay.
Normal blocked UNINVOKED rows and exception-generated UNINVOKED rows retain their different shapes.
Missing complete BATCH/cache or a controller-failure record yields preservation-only output with no automatic adoption.

Only report.adoptable_new_sources is eligible for Root's subsequent adoption. source_and_type_verified_candidates remains diagnostic if any global evidence inconsistency exists.
No expected success count is encoded. A complete batch may contain independent failures and dependent uninvoked sources while qualifying other fully verified sources.

External21 original named-audit scopes remain unchanged with zero new full-public-type credit. The58-copy subset does not revoke28 other prior qualified objects.
The observer does not claim global orbit/cofinality results or write any authority ledger.

## Validation and limits

The historical base checker isb130e0def44ca105a4ab2aca413cb0003df2d0f0.
The artifact-mode whole inverse preserves that complete source and records nine exact changes.
The entire source/type disposition loop, new-evidence byte readers and BATCH/cache reconciliation are literal across the delta.

Six base negative/helper checks and eleven artifact-delta/negative checks passed. Synthetic negative fixtures checked that a new source, new audit object and unlisted carrier cannot be omitted. No actual original evidence was read in these tests.

JSON reads are capped at8 MiB and one member is processed at a time. The default per-member bound is64 MiB. The redundant5.7 MiB author reproducibility fixture is not an input.
Static-contract source-section identities start at each def and extend to the next top-level declaration; the main section includes the unchanged entry/failure tail.

Runtime's separate receipt-semantics report is4528ac3ea12e88af806e876b54b22ee4a5d61172. Its recovery-code peer is87bb2d790c38ddfb80f2fc75f9f66bbe15860b11. A separate narrow artifact-observer delta review was requested; no completion is implied here.
