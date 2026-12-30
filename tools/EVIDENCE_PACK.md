# Keep future large evidence out of Git

Use [evidence_pack.py](evidence_pack.py) for **new, public, reviewed** computation outputs.
Keep code, reviewed audit receipts and the small manifest in Git. Keep the byte payload
in an approved immutable release of `taco-jpg/p196-algorithm` and retain an independently
verified offline copy. Existing paths, frozen evidence, tags, verification inputs and
historical receipts stay intact. This tool never uploads, creates releases or changes refs.

## Try an offline round trip

Run from this repository's root with Python 3 and Git. Choose a location outside
every checkout with room for the package and restored bytes. The example makes only
synthetic files in a fresh temporary directory.

```bash
set -eu
demo=$(mktemp -d)
mkdir "$demo/input"
printf 'P196\000\377\r\n' > "$demo/input/result.bin"
printf 'Synthetic example, 8 bytes\n' > "$demo/input/audit.txt"
python3 tools/evidence_pack.py pack "$demo/package" --root "$demo/input" \
  --source-ref HEAD --release-tag example-v1 \
  --command "printf 'P196\\000\\377\\r\\n' > result.bin" --toolchain "Bash $BASH_VERSION" \
  --receipt audit.txt result.bin
manifest="$demo/package/manifest.json"
objects="$demo/package/objects"
python3 tools/evidence_pack.py check "$manifest"
python3 tools/evidence_pack.py verify "$manifest" --objects "$objects"
python3 tools/evidence_pack.py restore "$manifest" "$demo/restored" --objects "$objects"
diff -r "$demo/input" "$demo/restored"
```

`pack` resolves the supplied Git ref in the checkout containing the tool, streams the selected
regular files and verifies the package before making it visible. `check` checks only the schema
and embedded receipt bytes. `verify` reads every chunk and checks the complete file in order.
`restore` also reconstructs the original relative paths, including the receipts, under a
**new** directory. A missing or invalid byte fails the operation and leaves no completed output.
Permissions and timestamps are outside the format. Every successful command prints a compact
JSON record with the exact manifest SHA-256, source commit and `payload_verified` flag.

## Preserve a real run

1. Record the full producing ref (for example `refs/heads/main`) while it still resolves to
   the producing commit. Use `HEAD` for a detached checkout and record its original ref in the
   audit receipt. Check the resolved commit against the run. Include exact reproduction commands,
   tool versions, inputs, predicate, bounds, outcome and any limitations. Keep the source commit
   reachable through reviewed project history. Use a stable snapshot of completed files.
2. Pass paths relative to `--root`, repeat `--receipt` for each small receipt and list one or
   more artifacts. A receipt is 1 to 65,536 bytes. Treat larger logs as artifacts. Avoid secrets
   in paths, commands, files and receipts. Base64 encodes the original receipt bytes in plain view.
   To preserve a real zero-byte output or failure marker, repeat `--empty-marker path` instead
   of treating it as a receipt. The packer requires the exact path to exist as a regular empty
   file and records its SHA-256, size zero and empty chunk list. No release asset is needed for
   those bytes. A missing output is not an empty marker: document that separately in the
   mandatory nonempty observation receipt. An empty `.json` from an interrupted run is raw
   failure evidence, not valid JSON, a successful launch or a proof receipt. Do not fabricate
   an empty file or remove a historical path. Restoration recreates each declared marker.
3. Review the generated manifest and compare restored bytes to the originals. Only stage the
   manifest as `docs/audit/evidence/<name>.json` and small review records in Git. Never stage
   the objects directory. Preserve previous manifests and their Git identities for later runs.
4. For separately authorized publication, use a unique release tag and attach **every** file in
   `objects/` under its exact name to the project's draft before publishing it as an
   [immutable release](https://docs.github.com/en/code-security/concepts/supply-chain-security/immutable-releases).
   If the project has no approved immutable release available, retain the local package and
   originals. Leave repository settings alone.
5. Take the manifest from a reviewed Git commit and confirm its digest independently. A manifest
   supplied alongside untrusted bytes can be replaced with them. Restore from a second checkout
   and compare every file with the original. Save the command's JSON output with the reviewed
   manifest commit, release tag, reviewer and comparison result as a separate audit record.

```bash
python3 tools/evidence_pack.py restore "$manifest" "$new_directory" --github
```

Set `manifest` to the reviewed file and `new_directory` to a fresh external destination.
Only `--github` permits network access. It checks the project's public GitHub API for the exact
published immutable tag and retrieves its digest-named assets. No credentials or manifest URLs
are needed. An independent offline restore uses `--objects` as above. Keep both copies and
periodically repeat restoration. A hash match checks byte identity. Reproduce the computation
and run the relevant project verification gates separately.

## Format and limits

`p196-evidence-v1` is a UTF-8 JSON manifest up to 2 MiB. It records the repository,
`source_ref`, full `source_commit`, `release_tag`, `command`, `toolchain`, `files` and
`receipts`. Each path has its original byte count and lowercase SHA-256. Receipts carry
`base64`. File `chunks` list the byte count and SHA-256 of each successive raw slice.
The corresponding asset is `sha256-<digest>`. Equal slices share one stored object within
the package. An empty file uses no chunks. The packer splits at 1 GiB and limits each
package to 1,000 distinct assets to fit [GitHub release limits](https://docs.github.com/en/repositories/releasing-projects-on-github/about-releases).
Split larger collections across separately reviewed packages.

Run `python3 -B -m unittest discover -s tools -p 'test_evidence_pack.py'` for offline
regression tests. These simulate GitHub responses and do not attest to a live release.
