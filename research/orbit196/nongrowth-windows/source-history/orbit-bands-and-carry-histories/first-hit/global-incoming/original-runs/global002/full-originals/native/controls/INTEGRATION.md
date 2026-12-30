# IncomingEntryFrontier physical recovery

This packet prepares an exact 195-provider donor for Root's unchanged native
driver. The helper is source-only until Root executes it. Fixture results use
tiny invented archives and byte strings; they do not restore a real provider or
establish any new Lean result.

## Fixed inputs

| Input | Exact Git blob | Purpose |
|---|---|---|
| declared-parent-map.json | 8d0d63d65410c68c20f52a265157e32aa1639550 | Original 185 historical + 10 additional providers, complete authorities and original null IDs |
| declared-native-inputs.json | c306638ac26a843a51703ad211ac594d85e1b896 | Root's single five-endpoint target, exact runtime and unchanged policy |
| current244-inputs.json | 106586664b0192c58c02f60c3126403727172056 | Optional exact complete-pair/import comparison |
| driver | 26cba655829a0c4b45ae26cd4f9b99f78fc19b7a | Unchanged native driver, used later by Root |

The recovery spec binds all three complete input files by Git blob, SHA256 and
byte count. The current244 comparison selects exactly 92 complete matching
pairs; 103 providers keep their historical selection. Other-context conflicts
remain recorded. Matching one object, a module name, or a prefix is insufficient.

## Root invocation

Place the exact helper, spec and three input files in an owned plan directory.
Use the published spec SHA256 shown by the final index. GH_TOKEN is read from
the environment; do not place a credential in an argument or file.

```bash
python3 recover_incoming195.py \
  --spec recovery-spec.json \
  --spec-sha256 5444352c4c51296771941c41f818ca96dc631a3d7bdc48713e2a3e2290e49c7c \
  --declared-map declared-parent-map.json \
  --target-template declared-native-inputs.json \
  --current-provider-config current244-inputs.json \
  --output "$RUNNER_TEMP/incoming195-donor" \
  --root-authorized-restoration
```

An optional `--cache-dir /absolute/cache` may contain unchanged files whose
filenames are their exact SHA256. Every cached archive or literal transport is
verified before use. Cache files are read only; an invalid cache entry fails
instead of falling back to another provider. Omitting the current-provider
configuration disables the optional 92-pair reuse and uses all original routes.

The native018 donor is artifact18133671674 from run52494783436, exact ZIP size
284210231 bytes and SHA256
11fd4fbeb94fba074138674df76769af48fe22046aec32e8b4fc22a1cc6043b1.
The original archive catalog retains 14 exact historical ZIP/tar routes. Their
complete byte sizes and hashes are bound to the original hosted download receipt
16162133c229d4e9873530a84397f9a628bf1146. No archive-size estimate is used.

## Output and unchanged-driver integration

The output directory must be new. The helper writes:

- `declared/`: exact original input bytes and recovery spec, preserving null IDs.
- `parents/sources/`: 195 original source files.
- `parents/lib/`: 195 original object files.
- `evidence/physical-bindings.json`: all 390 original-to-physical identity joins.
- `evidence/declared-to-bound-delta.json`: exactly the primary null Git ID fields
  that became bound from verified original bytes.
- `evidence/donor-tree.json`: the full leaf dictionary and directory Git trees.
- `evidence/materialization.json`: physical-recovery report, with all 195 rows.
- `bound-donor-inputs.json`: complete bound configuration before parent_reuse.
- `bound-native-inputs.json`: complete bound configuration with exact parent_reuse.
- `evidence/completion.json`: final Root integration pointers.

All 390 parent files must be independent regular files with mode0444. The
logical Git tree uses mode100644. The original source SHA256/size, object
SHA256/size, ordered imports, every original locator and native_authority remain
unchanged. Exactly 140 source and 152 object primary Git IDs were originally null;
their new values are additive physical bindings. Historical locator mirrors keep
their original nulls because they describe the original declarations.

Root must require a zero helper exit and matching completion/report/config pins
before continuing. Set `P196_PARENT_REUSE` to the new donor root, put the exact
bound-native-inputs bytes at the unchanged driver's sibling
`native162-inputs.json`, and run in the isolated global runner. Root's unchanged
bootstrap prepares the pinned runtime separately. The driver then uses:

```bash
python3 native162-driver.py materialize
python3 native162-driver.py target global-incoming-entry-frontier
python3 native162-driver.py summary
```

The driver filename may differ, but its exact bytes must match26cba655. Its BASE
remains RUNNER_TEMP/p196-2fda-native162. Do not mix that directory with a current
244/246-parent run. Every one of the 195 rows is in the recovered donor, so the
driver never invokes the unsupported historical archive_member locators.

There is no configuration/report hash cycle: bound-donor-inputs is fixed first;
the report pins it; bound-native-inputs then adds parent_reuse pointing to both.
The helper's PASSED report means complete physical recovery, not a new native
acceptance. The target remains unexecuted by this packet.

## Request and archive behavior

Downloads are GET-only, bounded by time, request count and byte count, with no
automatic retries. Authorization is attached only to the initial request to the
fixed repository's api.github.com URL. Every redirect is followed with a fresh
anonymous request, including redirects back to GitHub. Redirect destinations
must use HTTPS and an explicit GitHub/object-storage host class; credentials,
IP literals and unsafe schemes are rejected. Signed URLs, query strings,
headers, response error bodies and exception strings are not included in output.

The entire original archive must pass its SHA256 and exact-size checks before a
selected member is read. ZIP and tar names are normalized conservatively; unsafe
paths, duplicate normalized members, selected links/special files, encrypted ZIP
members, and exceeded bounds fail. Only selected regular members are copied to
module-derived destinations. Tar iteration may read skipped container blocks;
unselected files are never emitted. Existing gzip/base64 literal transports are
decoded with bounded output and exact whole identities; nothing is recompressed
or re-encoded. A failure preserves partial evidence and stops the native step.

## Preparation verification

Run only the synthetic fixtures during source review:

```bash
python3 -m unittest -v test_recovery195
```

The tests prohibit real network connections. They cover exact/null hash binding,
ZIP and tar selection, traversal/duplicate/link rejection, size/hash failures,
bounded gzip decoding, token-free redirects, request limits, exact reuse with a
conflicting fixture retained, readonly independent files, the complete donor
contract, CLI preservation and a sanitized partial-failure receipt.

Official interface references: [GitHub artifact download](https://docs.github.com/en/rest/actions/artifacts#download-an-artifact),
[GitHub repository contents](https://docs.github.com/en/rest/repos/contents#get-repository-content),
and [Python urllib.request](https://docs.python.org/3/library/urllib.request.html).
