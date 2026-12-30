# Reuse exact retained evidence without copying it into Git again

This is an opt-in workflow for **new** checkpoint evidence that is already
byte-identical to a regular file in a retained, reviewed Git tag. It complements
[evidence packing](EVIDENCE_PACK.md), which handles new bulky bytes not retained
in Git. Keep all existing historical paths and manifests unchanged. Git already
stores identical blob bytes once; this workflow reduces duplicate *tracked paths*
and checkout materialization for future runs, not historical Git storage.

Use an existing approved custody tag resolving to the exact original commit.
The parent tag must be retained remotely and in any independent custody copy.
Fetch that exact tag through the ordinary approved Git workflow in advance.
The helper itself never contacts the network, creates tags, deletes files, or
rewrites history. The audit fails if the tag, commit or blob is unavailable.

After a run finishes, declare a JSON array in an external requests file:
```json
[
  {"path":"run/output.bin","source_path":"prior-reviewed-path/output.bin","role":"result"},
  {"path":"run/stderr.txt","source_path":"prior-reviewed-path/stderr.txt","role":"compiler-stderr"}
]
```

Set INPUT_ROOT, REQUESTS, TAG and COMMIT to the reviewed completed run directory,
request list, full retained tag ref, and 40-character producing commit.
Use exact commands/toolchain and review the output before staging it.
The plan writes JSON to stdout and verifies that each *actual completed run*
file matches the pinned prior Git source in Git blob, SHA-256, byte count and
mode. A declared empty log must actually exist and be empty; it is not evidence
that a process ran. Distinct logical output paths remain distinct records even
when all point to one blob.

```sh
python3 tools/git_evidence_reuse.py --repo . plan \
  --input-root "$INPUT_ROOT" --requests "$REQUESTS" \
  --source-ref "$TAG" --source-commit "$COMMIT" \
  --command 'exact reproduction command' --toolchain 'exact pinned toolchain' \
  > "$NEW_MANIFEST"
python3 tools/git_evidence_reuse.py --repo . verify "$NEW_MANIFEST"
python3 tools/git_evidence_reuse.py --repo . restore "$NEW_MANIFEST" "$FRESH_EXTERNAL_DIR"
```

An independent reviewer should compare every reconstructed path against the
run before using the manifest as the new checkpoint's only retained reference.
Only then stage the new JSON manifest and separate original run-specific
receipts. Do not stage redundant copies of these new payloads. If any output
does not match the pinned path or if old evidence is absent, keep the new bytes
and use the normal evidence packaging workflow. Do not replace old required
working-tree inputs or immutable sources, and do not classify a new theorem,
solver result, or compiler run as verified merely because payload bytes match.

The checkpoint audit recognizes schema `p196-git-evidence-reuse-v1` only.
It verifies every regular blob from its immutable tag/commit/path and all
declared identities; other manifest checks remain unchanged. A producer must
include an exact offline fetch list for every referenced tag, toolchain,
and required input. Review tags before use and do not release the source ref
until all consumers are durably preserved. Nothing is auto-deleted.

Offline regression: `python3 -B -m unittest discover -s tools -p test_git_evidence_reuse.py`.
