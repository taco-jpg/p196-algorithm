# Exact accepted history-domain object transport

## Fixed original authority

The sole object is P196.Original196ModElevenHistoryDomain, source 9a24550d2de2a7721d012966a395d3d244a88d6b. Its complete original receipt e54c8bae590c1fc51a758b833af62016b989a28c reports one compiler invocation and successful compiler, official same-object checker and four imported audits. Root adoption d8c7d330a1d0df08f1d9ff63a17e85133ebe15d9 qualifies this source and explicitly preserves the separate 52ce rejection.

Transport binds the actual successful continuation run 53176243701, head 0bc8c479a7bc681b369ef940bf08f0fe892bf572, and compile artifact 18416622122. The older zero-entry run identifier retained inside the receipt is not the artifact origin.

- Exact outer ZIP: 54,848 bytes; SHA256 ae4848ae70f5873e016e8baa978d919fcff84c2939189efe01237b0434c8b27c.
- Sole ZIP member: target001-compile.tar.gz; 54,686 bytes; SHA256 1ccf89c4694f2609815da686b659d013a611001e5174e2b3fd7b3e5074084937; Git blob 80128209aa7f2ca79108c96132e46b2827dd49dc.
- Sole extracted TAR file: object/P196/Original196ModElevenHistoryDomain.olean; 121,080 bytes; SHA256 67cdbb190bb8283c5b455a4a121b1d54abc6e601a50dbbea1cd81aaefec58228; Git blob 45136df57102fed7aa13504d2e114cbf6627c5a8.

The original qualification is unchanged. This transport adds no proof or checker credit.

## Root review and unique activation

Static publication is inert. Root independently reviews the complete packet, changes only manifest status and distinct_root_review, and uses the typed renderer to produce exactly eight ACTIVATE fields. Required frozen status is ROOT_FROZEN_FOR_ONE_TRANSPORT.

The workflow triggers only on the new prefix's ACTIVATE.json path. The runtime requires a first-attempt main push, exact full frozen manifest bytes, exact controller/workflow hashes, exact event parent, and a commit containing only the one newly added ACTIVATE file. There is no dispatch, scheduled trigger or retry route.

## Fixed transport and resource limits

At most four GET requests are allowed: current activation commit metadata; exact original artifact metadata; exact original artifact ZIP; and at most one signed storage redirect. The signed request receives no Authorization header. Automatic redirects are disabled. Any denial, unexpected status, changed identity, expired artifact, timeout or resource violation stops the original transport. There are no retries, alternate credentials, original job-log reads, compiler invocations, checker invocations or source entries.

Existing limits remain literal: 180 seconds wall time, 60 CPU seconds, 512 MiB address space, 20 seconds per HTTP request, 1 MiB metadata, 4 MiB bounded gzip output, at most 16 TAR headers, 16,384-byte output chunks and at most 64 chunks. Filesystem output is disabled.

The ZIP is hashed before parsing. The package is hashed before bounded gzip decoding. The gzip stream must finish exactly with no trailing bytes or unconsumed data. The TAR must contain exactly the original five distinct regular members: source, compile receipt, compile stdout, compile stderr and object. Only the unique exact object member is read; its raw length, SHA256 and Git blob hash are checked before any object emission. No archive is extracted to the filesystem, and no other TAR member's content is read.

## New-log receipt and custody

The successful transport emits eight object chunks: seven of 16,384 bytes and a last chunk of 6,392 bytes. Each chunk has its exact offset, length and SHA256. Begin, complete receipt and final completion frames bind the whole object and complete original artifact metadata.

Root reads this new transport job's original log once, reconstructs all chunks without omissions or normalization, independently verifies all three whole-object identities, creates the same exact Git blob using base64, publishes its immutable path, and performs a supported full byte readback. The original accepted source, original receipt, held source-entry files and previous job logs remain unchanged. No transport result is claimed by this prepared packet.
