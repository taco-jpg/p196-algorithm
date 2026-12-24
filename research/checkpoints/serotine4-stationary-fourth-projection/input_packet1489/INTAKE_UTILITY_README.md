# Exact 1489 packet byte intake

`reassemble_intake.py` consumes the original `PARTS.json`, `ARCHIVE_INDEX.json`, and forty binary files `parts/part-000.bin` through `parts/part-039.bin`. The existing packet publication is commit `82d1a788dd2afdbd8e9e712bfbafe062fc6b366c`. This utility is solely a transfer reader. It does not authorize or invoke any compiler, kernel checker, verifier controller, lease, or publication.

## Use

Requires Python 3 on POSIX with `O_NOFOLLOW`, directory descriptors, and `O_DIRECTORY`.

```sh
python reassemble_intake.py /absolute/path/to/packet --verify-only --report /absolute/path/to/new-observation.json
python reassemble_intake.py /absolute/path/to/packet --destination /absolute/path/to/new-input-directory --report /absolute/path/to/new-extraction-observation.json
```

Only the two manifests and `parts/` are required. Reassembly holds approximately 20 MiB in memory. Verification-only mode streams all archive members without creating a source/object tree. Destination mode first completes every byte/binding check, then creates a previously nonexistent directory. Existing destinations and reports are never overwritten. An extraction I/O failure can leave a partial new directory; the failed report explicitly marks that possibility. Successful extraction retains exact file bytes and read-only modes. Reports are outside the indexed payload.

## Checks

- Exact SHA256 pins bind both manifests, the 20,921,650-byte whole archive, the embedded input packet, and original 132-module intake.
- Every part name, offset, size, SHA256, and Git blob identifier is checked. Missing/extra parts entries and non-regular or symlink files fail.
- Raw tar headers require precisely 295 indexed regular members in order, exact sizes/hashes/metadata, and zero padding. Extra, duplicate, directory, symlink, hard-link, special, PAX/GNU extension, absolute, traversal, and file/parent-collision entries fail. No extraction API follows archive paths.
- All 132 module records equal the pinned intake. Each source/object path, size, and hash matches. These are reused byte bindings, not new acceptances.
- The six exact source-only candidates, original order, and 21 endpoint names remain bound. No new target object is permitted. Four historical raw-receipt gaps remain disclosed.
- Extraction uses a new directory, directory descriptors, `O_NOFOLLOW`, and exclusive file creation. No source mutation or native verification scope is introduced.

## Actual observation

The real existing archive was split without alteration into its forty published byte ranges under `/home/agent/p196-r4-input-intake1489-test01`. This copied only the 20,921,650 transfer bytes. Verification-only execution exited 0, checking all 40 parts, 295 members, 132 old pair bindings, and six sources. The successful report is `INTAKE_OBSERVED_REAL_PARTS_02.json`.

The first draft reached the intake checks but expected numeric zero for `missing`; the exact schema uses `[]`. The original source remains at `utility_history/reassemble_intake_1345562f.py`, with failed observation `INTAKE_OBSERVED_REAL_PARTS.json`. Only this schema assertion changed before the successful second run. No packet input changed. Full extraction has not been executed, avoiding duplication of the 58 MB source/object tree. These observations are not Lean receipts.

The initial workspace README write returned a tool error and left an empty file; the cause was not reported. This note and exact handoff copies are preserved in RAM. The root agent owns publication. No other agent's files were removed.
