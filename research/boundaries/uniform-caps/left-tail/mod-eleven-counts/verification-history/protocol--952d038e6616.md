# Exact original mod11 object transport

## Fixed scope

Recover only artifact18408326917 from original run53156075732, head c84335ba2121bf69c5fdfac6de1b9368aeef7b17. The source1da8 already passed its original compiler, official same-object checker, 和 six imported audits under receipt48ecd45487fb9ac6e7d98e9e64367f704e64fe35 和 Root adoption851494979059adae0eb3180c4572c0d0113328e4. This transport gives no new proof credit.

The fixed ZIP is343633 bytes, SHA256087fc513ee26310ffeb3efa3f4a25df5482265fb7646fa4de558e0fab892d7bd. Its sole file target001-compile.tar.gz is343471 bytes, SHA2565b5e27677f9ce4afcb61917a18e2a0e55ac77f1874f294af26eaaa8f72d18e2e, Gitc4c1ed5a02675b8cc475eaad669770f1cfd3b134. Only object/P196/Original196FirstCountFourModEleven.olean is read from the bounded tar:1004760 bytes, SHA2566af23c095985d397f7bd9bcd17a679263da792bea0310c1cbf7cab7482efa534, Git9672bd7fb1205247c3f5209e6890eb5907fd76b8.

## Root review, freeze 和 activation

Preparation is inert. Root independently reviews the complete transport source, workflow, exact original receipt/adoption 和 static checks. Only MANIFEST.status 和 MANIFEST.distinct_root_review may change: status becomes ROOT_FROZEN_FOR_ONE_TRANSPORT, review is an exact bytes/SHA256/Git identity. Root publishes the static bundle, then supplies its actual static parent, complete frozen manifest text 和 identity to renderOriginalObjectTransport. The returned eight-field ACTIVATE.json must be the sole newly added path in a unique child commit.

The workflow accepts only main push attempt1. The controller checks the full frozen manifest, its own bytes, workflow bytes, push before/after, 和 exact one-added-file current commit. Neither an old workflow rerun nor a second attempt can reach the original artifact.

## Finite read-only transport

The only authenticated routes are the current activation commit, metadata for artifact18408326917, 和 its exact /zip endpoint. There are at most four HTTP GETs, including at most one signed redirect. Every signed request constructs new headers without Authorization. Signed HTTPS host suffixes are explicitly restricted. Any denial, rate limit, unexpected redirect or network failure stops; there is no retry, alternate credential or fallback route.

Limits are180 wall seconds,60 CPU seconds,512MiB address space,20 seconds per request,1MiB metadata, exact ZIP/package byte bounds,4MiB decoded tar, at most16 tar entries, 和 at most64 output chunks. ZIP identity is checked before decoding; package identity before gzip; EOF/unused/unconsumed checks reject truncation, concatenation or trailing data. Five exact original regular member names are required. No archive is written or extracted to the filesystem; only the exact object member content is read.

## New original job-log output

After all object checks pass, the job emits JSON lines prefixed P196_EXACT_OBJECT_TRANSPORT: one begin frame,62 individually hashed base64 object chunks of at most16384 raw bytes, one base64 receipt frame, 和 one complete frame. No credential or signed URL is logged. The receipt records complete original artifact metadata, exact identities, member metadata, request counts, zero proof/source-entry/repository operations, 和 the new original transport run.

Root reads this NEW transport job log once after terminal completion. Root must require unique ordered indices1..62, contiguous offsets, exact chunk byte lengths/SHA256, final complete marker, receipt identity, 和 the reconstructed raw1004760-byte SHA256/Git identity. Only then may Root create the exact binary Git blob with base64 encoding 和 attach a new immutable path. Any incomplete stream is unqualified; no automatic retry is granted.

No compiler, checker, accepted-source rebuild, original source binding, original consumed job-log endpoint, native claim or held9a continuation is used by this packet.
