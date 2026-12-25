# Head/Forward original-success byte intake

Status: disabled, source-only, pending independent control review and root activation.

This separate reader authenticates the already acquired original Head/Forward carrier from run 51772527231, attempt 1. It checks the outer and inner hashes, every regular member's CRC and SHA256, and the exact original export manifest. It then binds the original six successful stage records, the two source/audit/object identities, the 213 accepted-source records, the 215-node source graph, and the original recorded runtime postchecks.

All archive members remain data. The reader invokes no Lean, Lake, checker, runtime hydrator, importer, replay, or ledger writer. The completed Head workflow remains unchanged. The proposed new workflow performs two metadata GETs and one separately authorized download of the same original artifact. That hosted read is counted separately from Uniform's existing single connector acquisition.

The fixed output scope is 22 losslessly framed files: the original run, export and gate pins; three original import receipts; six logs; two sources, two full-type audits and two objects; two provider metadata records; the archive inventory and the data-only audit report. Object sizes, archive modes, run/export hashes and total original member count remain unknown in preparation and are learned only from the authenticated carrier.

Old object import roots and runtime binary archives were omitted by the original native export recipe. Their original metadata and preservation receipts remain explicit; this reader does not claim a fresh binary check of those omitted roots. Existing standalone trace/key nulls remain null. The two new object byte streams can be reconstructed from the existing chunk protocol and retained as exact Git blobs without another proof run.

The 32 MiB archive/member, 512 MiB expanded-byte, 20,000-member, 1 MiB per-log and 16 MiB total framed-payload limits are fail-closed bounds. The data process is bounded to 300 seconds; the job budget is ten minutes. These are reader bounds and do not alter the original native limits.

The original Library and local-transfer custody remains pending. This proposal performs no provider request, reader execution, native process, activation, or ref mutation. Root owns the live route, lease, current-main administrative-hook checks, final review binding and one-time activation.
