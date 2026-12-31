# Fixed original-evidence Git-blob publication

Status: disabled until Root supplies the distinct exact write-scope review and sole ACTIVATE.

## Input and provenance

The only downloaded archive is recovery-wrapper artifact 18335453247:
4,359,724 bytes, SHA-256
b6d167d6243734285ed4c89c45d72fa3dfd829e081efd12f74125df45fb795d2.
It belongs to run 52978967837, job 164033139345, head
45d59619bcc9b4361727e04d38a5d0fb1d481d6b, attempt 1.
That capture failed at its compressed terminal-projection bound after saving
the original archive, all fourteen selected raw members and verified links.

The publisher does not request original artifact 18333651087 or either job log.
It reads the original ZIP already embedded in the wrapper, checks its exact
2,767,774-byte length and SHA-256, and reuses the original ZIP validator and
receipt-link verifier. All fourteen wrapper raw copies must match their
embedded original members byte for byte. The full original report is bound
to Git blob 7e0fa7020c551382cbb43ccb62eb0e63db0dcbd6 and its full length/SHA-256.

## Explicit write scope

This is a new, separately reviewed workflow with contents: write and actions: read.
Its only remote mutation is POST to the constant endpoint:

https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs

The payload is exactly one verified original byte string encoded as base64.
At most fourteen original payloads and one generated evidence manifest may
be posted. Exact identical byte copies share a POST and retain both original
member/role identities in the manifest. The manifest is posted last.

All selected original hashes, receipt links, object-copy equality, saved
wrapper-manifest identities and request-count/size bounds are checked before
the first POST. The complete prewrite queue is preserved locally.
Each POST has an exclusive local attempt record before transmission,
one bounded response, and a whole Git-blob readback by its expected identity.
No API response URL is used as a write destination.

No ref, branch, commit, tree, content-file, workflow, issue or release is changed.
The old read-only workflow and its activation remain untouched.

## Failure behavior

There is no automatic retry. A timeout, transport error, mismatched response,
failed readback or interruption stops publication. An attempted but unconfirmed
write is reported as unknown or unconfirmed, with its expected raw identity;
the runner does not post it again. A hard external termination may prevent
final artifact upload, so the pre-dispatch attempt record is the durable local
boundary and is not a promise that the server received nothing.

The full downloaded wrapper and embedded original ZIP are preserved before
publication. Original selected bytes, links, control metadata, compact pins,
attempt receipts and outcomes are included in the output artifact even when
the publisher exits unsuccessfully. No raw binary or bulk base64 is printed.
Controlled terminal output is capped at 64 KiB.

## Review and activation

PUBLISH.py, PLAN.json and the new workflow are staged without ACTIVATE.json.
The disabled template has no parent or peer authority.
Root must later supply the actual sole stage parent and the report with
status PASS_HOSTED646137_BOUNDED_BLOB_PUBLICATION_REVIEW, failed = 0, and exact
script/workflow/plan/write_policy bindings. The activation adds only its
ACTIVATE.json path, uses the main push event, and permits run number 1,
attempt 1. The runner verifies its staged parent files and actual event/commit
relationship before downloading or writing.

## Execution qualification

This publisher performs data custody and bounded research publication.
It does not run a source, provider, compiler, runtime, test suite or target,
does not reproduce the original native gates, and does not issue a new
acceptance or registry promotion. Native outcomes belong to the original run.
The author's checks are pure source and metadata comparisons; Python and
all proposed network operations remain unexecuted before Root activation.
