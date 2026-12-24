# Durable accepted finite-proof archive

This is an **inactive packaging/publication extension** to the aggregate prototype
in commit `0416de6de590bb49f9282629a8bd3c7ea0d593aa`. It starts no Lean process and
does not verify a theorem anew. It packages only evidence already accepted by a
completed aggregate gate, then permits ordinary publication to one pre-created
research branch. No branch is created or changed by this checkpoint.

## Four durable files

Each generation contains only these publication files:

| File | Contents |
| --- | --- |
| `accepted-base.zip` | Byte-for-byte original accepted-base dependency artifact, including the native replay ledger, its binding, original report, and original source/object manifest. |
| `accepted-base-verification.zip` | Byte-for-byte original verification artifact, including its original report and log. |
| `proofs.zip` | Content-addressed additional sources, objects, all historical/common/aggregate receipts, original phase logs and snapshots, trusted runtime/configuration sources, and the durable manifest. |
| `report.json` | Hashes and byte counts of all three archives, manifest hash, exact accepted scope, and the declaration that packaging started no Lean process and altered no ledger entry. |

The original archives are preserved unchanged, including their existing internal
layout. New payloads are stored once by SHA256. Logical paths reuse matching
members of the original archives whenever possible, so the full accepted-base
cache is not duplicated inside `proofs.zip`. Eight common receipt copies are
retained for each of the two common modules; identical object/log bytes share one
stored payload. Deterministic proof-archive metadata makes repeat packaging stable.

The manifest includes the complete `P196.*` import closure required by every
selected common, leaf, and aggregate module. Every closure record binds source,
object, optional trace, imports, and original evidence category. The pinned Lean
4.19.0 toolchain and official checker remain external dependencies with their
original version/revision/binary evidence preserved. Unselected cache objects in
the original base artifact retain their original recovery-only status. Their
presence is not a new acceptance claim.

## Acceptance requirements

`pack.py` requires the existing aggregate summary to pass. It revalidates the
original preparation and all 77 historical module receipt copies, exact original
artifact ZIPs, four fresh aggregate receipts, unchanged before/after dependency
snapshots, current exact objects, source commit, protected inputs, and receipt
bindings. Validated evidence-file snapshots are enforced during collection and
checked again after writing; original historical ZIPs and fresh receipt/log
bindings are revalidated before packaging can succeed. It uses the existing aggregate readers and original finite verifier
interfaces; it never calls `Gate.verify`, `Gate.finish`, Lean, Lake, or a checker.

The native base ledger is treated as opaque original evidence. Its bytes must
match the explicit ledger hash and original binding, whose
`entries_created_or_modified` field must remain false. The ledger is never parsed
to infer a new finite or aggregate acceptance, never installed in a live cache,
and never extended. Original receipts and logs are not rewritten to make their
historical absolute paths look local.

`bundle.verify` verifies all stored blobs, the logical index, closure coverage,
native original bindings, exact receipt inventory, and report hashes without a
compiler. `bundle.materialize` exports logical paths to a new directory for
recovery; it refuses an existing destination. Archived native-ledger bytes remain
under the evidence directory and are not installed as a current replay ledger.

## Explicit accepted-base pins

`policy.example.json` records accepted115 native-evidence pins. The aggregate
manifest must independently pin the same accepted base:

- Source: `14186e2f4a1101697a59602182484d084332d510`.
- Run: `51576928229`, attempt 1.
- Dependency artifact: `17763879680`; ZIP SHA256
  `168814a5eaa6402dcb61c1103890e17ca54376f59f9c8ba7173ccbe9fccf833f`.
- Verification artifact: `17763364651`; ZIP SHA256
  `a3499c2304857391fcd74cdc75dfcc6478e4940e59649d2d35fe7fe78009c676`.
- Original report SHA256:
  `e23117fb088b4a786bcee3d7bc803f2860a3bb53f344bccb835c4507903ad2f9`.
- Native ledger SHA256:
  `2b6a132817bc6810ff0476e7674bc438fe0575b8f8a2e3995273a83e6d3ed4b6`.
- Native binding SHA256:
  `0c0332e260172e172947d4ad6ef7cb0489737f4ceba08d56454c5488bda117ed`.
- Dependency manifest SHA256:
  `4758360dff1c4ffb4c288512120272f15b8c550793f58b41c41a0136cf73c93b`.

The accepted115 report records 111 fresh replays and four unchanged modules.
Packaging preserves that report without inventing a different replay history.
Accepted115 is a base dependency gate; it does not establish acceptance of the
61 finite leaves or their final aggregate consumer.

## Publication confinement

`workflow.template.yml` is inactive and is not under `.github/workflows`.
It extends the read-only aggregate job with packaging and adds a separate
publication job. Only that publication job requests `contents: write`.
Its dispatch switch defaults false, the example policy has `enabled: false`,
and `expected_parent` is unset. Root must create the target branch, pin its exact
current parent, review the policy, and explicitly activate publication after the
finite and aggregate gates pass.

The only permitted branch is:

`research/x07-finite-accepted-5c8c105226cc`

The only new paths are four files beneath:

`calculation/x07_finite_accepted/<verified-source-commit>/<run>-<attempt>/`

Before publication, the script checks the package, exact committed runtime
sources, external source pin, same workflow run/attempt, and the completed
successful `aggregate` job using authenticated GitHub metadata. It checks the
expected remote parent before fetching and immediately before pushing. A private
temporary Git repository constructs a one-parent commit containing only the four
new files. Each staged Git blob is streamed through SHA256 and a byte count
against the already verified archive/report bytes. The tree diff must equal those exact paths. The final command is an
ordinary nonforce push to the fixed branch; a later race is rejected by Git's
normal fast-forward rule. The script never pushes `main`, creates a branch,
rewrites existing publication files, or force-pushes.

Git and Python use normal certificate validation. Host-specific Git TLS checking
is explicitly enabled; inherited `GIT_SSL_NO_VERIFY` is removed. Authentication
stays in the publication process environment rather than command arguments or
saved reports. Dispatch paths are passed through environment variables and quoted
shell expansion, avoiding direct input interpolation in shell code. Artifact downloads use the existing redirect handling, which does
not forward the GitHub authorization header to signed storage URLs.

## Integrity tests and current scope

`test_durability.py` uses small synthetic fixtures, mocked Git operations, and no
network or Lean execution. It covers original-byte preservation, deduplication,
stable repeat packaging, mutated native bindings/archives, missing dependencies
or receipts even after a manifest is rehashed, unsafe archives, recovery refusal
to overwrite, inactive/wrong branch rejection, stale-parent and publication-race
guards, exact nonforce push arguments, failed aggregate jobs, and enabled TLS.

No real durable accepted finite package has been produced by this prototype.
The full cohort and aggregate must pass before `pack.py` can complete. This
checkpoint's tests and source review establish software integrity evidence only.
