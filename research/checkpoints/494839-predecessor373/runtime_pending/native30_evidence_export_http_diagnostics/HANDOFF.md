# Native30 evidence exporter: measured HTTP diagnostics repair

SOURCE_ONLY / UNINVOKED. Root alone stages and activates.

The original exporter failed at its first native-run metadata GET with HTTP403. Its failure artifact stores the sanitized transport events, but the current connector exposes that ZIP only as a file reference. The original failure remains preserved; the HTTP403 cause is not yet asserted.

The successor changes exactly two source regions: it reads a bounded JSON message from that same HTTPError response and includes the existing sanitized transport events in the failure summary. No extra request, token, permission, retry, wait, compiler invocation, or native source selection is added.

Source: 4e6a5575a3fcc18b21ce96c8ec4e2a88caf04892
Bytes: 24536
SHA256: 593224d1b7205f17eba252c7ab02d89a4b79bba3f658faf73a1232c3745e62f3
Original script: e04eb114b090ff813ff118705ef1f6b3aea7fc4a
Unchanged workflow: 9e7e1df4d75c5bce5f27d14f5ac417b7badf6b04

The full inverse restores the original script byte-for-byte. The root should inspect the next measured rate/permission headers and JSON message before deciding any subsequent recovery action; no mathematical outcome is inferred from this export failure.
