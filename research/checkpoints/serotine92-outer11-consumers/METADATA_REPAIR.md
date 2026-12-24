# Original offline consumer evidence: metadata-only resolution

The original native run 51671452619 verified two new modules and four endpoints.
Its immutable evidence is commit 9ff68c4a7ed18deb37c0ba407cdeb96e25a7227e.
The strict builds, same-object official replays, expanded imported type/axiom
audits, and archive-only canonical check passed. Its checkpoint metadata check
failed because the separately retained original R91 publication manifest was
present without its 99 relative sibling files. The original failed metadata
receipt and every native receipt remain unchanged.

This continuation adds the exact 99 original Git blobs from R91 publication
d73dd02ccedee7929d450b3683e6ece5d17a0a2b. Their bytes and SHA-256 values remain
bound by the unchanged 30935-byte original publication manifest, SHA-256
c97cd667bcf9bd739fe6f591879e19982a71a0ebedaf611aa48c8452bb4c2686.
The separate retained_members.json also records each actual Git blob identity.

## Historical context collision

The original 99-file publication contains two unchanged earlier publication
manifests beside selected module receipts. Those earlier manifests describe
their full historical run directories, rather than the later selected-module
directories. The current relative result.json in scalar-accepted is an
8218-byte module receipt with SHA-256
b6dc4eada57be5e375d9e6136e891f6c839fe3739e79e7bb7ffdc206c90a94b4.
The earlier full-run manifest declares a distinct 9464-byte result.json with
SHA-256 7abe5cf64b609075d6a9ac5845e6e3ff5e146c22f775625ef828b887a686a9ee.
Both historical results are authentic; replacing either would corrupt its
original publication.

The checkpoint auditor therefore resolves exactly these two retained full
manifest paths against their immutable original output commits:

- original-import-provenance/scalar-accepted/publication-manifest.json:
  62 rows in 47bc2bc62a8b2c6f32100ca3d1e1abbd7cb38cf5, original run
  directory reports/research/Serotine91OuterOneSupport/51664926479_1/.
- original-import-provenance/scalar-reuse/publication-manifest.json:
  39 rows in 653ba665c7e3efb6297124f6e00a655e66b8728a, original run
  directory reports/research/Serotine91OuterOneSupport/51663098360_1/.

Both retained paths are under the original consumer evidence directory.
The resolver pins the full retained path, manifest byte count, SHA-256,
Git blob identity, schema, source commit, workflow run, original output
commit and directory, and row count. It requires the original manifest bytes
to match and checks every referenced historical member's actual size and
SHA-256. Missing or changed bytes fail. These checks establish historical
transport identity only; they do not establish new compiler acceptance or
claim that historical rows describe current relative files. Every ordinary
manifest retains its existing validation route.

## Execution and publication

The completed native workflow is removed in this continuation. The replacement
workflow on the same finite branch executes only metadata authentication and
the existing catalog, reference, checkpoint, and preservation checks. It does
not install Lean, build a module, invoke the official checker, or run an
endpoint audit. The actual native source, canonical verifier, accepted objects,
original ledger, and original proof receipts stay byte-identical.

The runner verifies that invariant, validates all 99 newly retained members,
retains actual metadata commands and output, then publishes the result on the
same finite branch using a source-head guard. Metadata failures are retained
as failures. The original native acceptance remains explicitly offline;
active main installation remains a separate canonical integration obligation.
P196 remains unresolved.

## Actual first metadata continuation and follow-up

Metadata-only run 51673462650 preserved its complete actual failure receipts
at c9d5038557b00b523de744d0f06a91994a0a390b. The original native files were
unchanged, all 99 copied members authenticated, the two historical manifests
passed all 101 member checks, and the checkpoint audit reported zero failures.
The existing 554 repository-tooling tests and preservation audit passed.

The catalog then reported 11 unregistered Lean files: the authentic historical
source and audit files newly retained under the original evidence directory.
Its existing rule treated every tracked .lean file as an active module,
regardless of directory. A second reference failure was the old README link
to the retired native workflow.

The follow-up preserves all 99 paths and bytes. The catalog recognizes only
the exact 11 historical Lean members declared by the unchanged pinned original
publication manifest. It checks the manifest size, SHA-256, schema, and member
count, then requires every historical Lean member's current bytes and size to
match that original publication. Missing or changed evidence fails. These
files remain fully inventoried, including hashes and parsed imports, with the
explicit historical-lean-evidence category. They are excluded only from active
module-registration and active-import checks; no general path exemption is
introduced. Every other unregistered Lean file still fails the original gate.
The README now links to the original immutable native workflow.

No Lean compilation, kernel replay, or imported theorem audit is repeated.
Both original native acceptance and the actual failed metadata continuation
remain in immutable ancestry and in their original receipt directories.
