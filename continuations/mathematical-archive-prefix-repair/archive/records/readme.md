# Nongrowth windows: fixed successor and conditional-return archives

This is the preservation proposal for the exact nongrowth checkpoints 442–451 and conditional-return checkpoints V73–V85. It contains historical source, full inputs, reproductions, reviews, preliminary failures, superseded work, native-history records and every overwritten metadata version in these fixed cuts. It does not promote any new canonical Lean module.

## Exact boundary

| Field | Value |
| --- | --- |
| Canonical base commit | `8b7d4f07aee9e3fb35537fd13106c3bdfa8795fb` |
| Canonical base tree | `02484ae979963f2e9c7dd66855fd5f8266f1778a` |
| Nongrowth source interval | `140af446937bebd35ed3d5620233180c30d38dd3` through `c978b76eed214733bd032e4d521ce6ad92b59449`, ten first-parent commits |
| Conditional-return source interval | `58baa6f5f03c5905f30408926657dd72b16f61da` through `ba2285038c298e07dcf35f888a5dbe855ce257cd`, thirteen first-parent commits |
| Source changes | 4,097 path versions, 4,067 distinct paths, 33 replacements, no deletions |
| Unique changed after-bodies | 2,921 bodies, 491,715,396 bytes |
| Exact current-body reuse | 44 changed after-bodies |
| New literal archive payloads | 2,877 bodies, 489,798,943 bytes |
| Added navigation | This README and [ORIGIN_MAP.json](ORIGIN_MAP.json) |
| Proposed physical delta | 2,879 additions, no modifications or deletions |
| Proposed tracked files | 32,172 + 2,879 = 35,051 |
| Active Lean additions | 0 |
| Exact package contexts | 68 complete snapshots, 4,314 member bindings |

The origin map additionally binds sixteen unchanged prior package bodies and three overwritten boundary bodies to their existing canonical locations. Its 2,940 body rows and 4,392 source commit/path aliases preserve that context without another physical copy. Existing duplicate bytes elsewhere in the canonical repository are retained.

## Mathematical routes

The zero-branch successor families are grouped under [high-seventeen/zero-branch](../../high-seventeen/zero-branch/), distinguishing the raw original-sixty-three statements from actual original-thirteen wrappers. Their exact source statements retain the SAME witnesses, guards, returned conditions, free reflected carries and width boundaries. The q-fourteen six-following branch does not gain the explicit following-guard premise of the separate q-fourteen eleven-following branch. The q-sixteen following result does not gain strict following room. The actual wrappers do not gain a new global caller.

The [scalar two-layer guard audit](../../scalar-two-layer-guards/verification-history/full-imported-contracts/source-history-442-451/) preserves the nine complete original contracts, their ordered applications and the unresolved current runtime/object qualification.

| Conditional-return family | Subject route |
| --- | --- |
| Three Following Actual And Carry Obstructions | [Archive](../../high-seventeen/three-following-and-carry-obstructions/) |
| Three Upstream Four Rows And Actual Successors | [Archive](../../high-seventeen/three-upstream-four-rows-and-actual-successors/) |
| Three Older Actual And Nine Corridor | [Archive](../../high-seventeen/three-older-rows-and-nine-corridor/) |
| Fourteen Six Return And Guard Filter | [Archive](../../high-seventeen/fourteen-six-return-and-guard-filter/) |
| Six Nine Nongrowing Return And Actual Guards | [Archive](../../high-seventeen/six-nine-nongrowing-return/) |
| Whole Future Lowword And Reused Obstructions | [Archive](../../high-seventeen/whole-future-lowword-and-reused-obstructions/) |
| Nine And Two Exclusions With Whole Future | [Archive](../../high-seventeen/nine-two-exclusions-and-free-port-continuation/) |
| Free Reflected AAnd Thirteen Predecessor Profiles | [Archive](../../high-seventeen/free-reflected-a-and-predecessor-profiles/) |
| Eleven Earlier Profiles And Selected Clock Adapter | [Archive](../../high-seventeen/eleven-earlier-profiles-and-selected-clock/) |
| Previous Fourteen And Actual Selected Clock | [Archive](../../high-seventeen/previous-fourteen-and-selected-clock/) |
| Zero KAnd Replay Proof Repair | [Archive](../../high-seventeen/zero-k-and-replay-proof-repair/) |
| Reviewed Replay Repair And Return Binding | [Archive](../../high-seventeen/replay-repair-and-return-binding/) |
| Original Seed Prefixes And Current Obstruction | [Archive](../../high-seventeen/original-seed-prefixes-and-current-obstruction/) |

The last family preserves selected-seed return binding, literal-prefix equivalence and the original global earlier-history residual separately. A necessary-condition bridge or an equivalence of open obligations does not supply a universal seed, a complement contradiction, or an original first-hit closure. P196 remains undecided in the preserved source reports.

## Identity, attribution and historical status

Every payload is byte-exact. Only destination labels change, and original `.lean` filenames become inert `.lean.txt` snapshots. Original module names, namespaces, full public statements, proofs, directives, imports and recorded outcomes remain unchanged. Author and reviewer identifiers remain in the original payloads and origin-map attribution; destination paths use mathematical subjects and review roles.

The SHA256 values in the origin map are explicitly sourced from authenticated publisher manifests, complete reads in this intake lane, or exact previously accepted archive records. This proposal does not claim a fresh hash of the entire 491,715,396-byte original corpus. The later physical transaction must independently rehash every selected body.

Source-only, partial, superseded, failed and locally refuted material remains qualified. An original native admission stays bound to its exact original identity and original operational context. It grants no current canonical compilation, replay, imported audit or whole-project acceptance. Historical attempt costs, replay limits and failures are preserved.

One copied status disagreement is intentional preservation: V85 `STATUS.json` reports `SOURCE_ONLY_UNCOMPILED_AUTHOR_AND_INDEPENDENT_CLOSED` at `/entries/globalEarlierHistory/status`, while `/global_boundary/earlierHistory/status` still reports `SOURCE_ONLY_UNCOMPILED_AUTHOR_CLOSED_INDEPENDENT_ACTIVE`. Its README agrees with the closed entry. Both literal status fields remain unchanged. Older `PREPARED_NOT_YET_CAS` publication text likewise remains historical even though the fixed source commits are physically published.

## Restore an exact original package view

Physical deduplication can place an exact dependency or repeated checker body under another subject. Use `complete_package_contexts` in [ORIGIN_MAP.json](ORIGIN_MAP.json), rather than running archived files directly from their new paths. Each context identifies one original commit, original root path, exact Git tree and every relative member. The code below reconstructs that complete package in a new directory outside the canonical repository, checks all byte counts and both hashes, then checks its complete raw Git tree. It executes none of the archived programs.

Save this code as `reconstruct_context.py` outside the repository, then run:

```text
python3 reconstruct_context.py /path/to/canonical /path/to/ORIGIN_MAP.json CONTEXT_INDEX /path/to/new-empty-context
```

The destination must not already exist. Failure retains only a clearly reported partial output for inspection. Reconstruction does not compile Lean, run a checker, fetch an original, or establish the imported dependency closure of an entire historical repository. The original absolute prefix is recorded in the map; the output directory represents that package root.

```python
#!/usr/bin/env python3
"""Reconstruct one exact archived package. No preserved program is executed."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import stat
import sys

def stop(message):
    raise SystemExit(message)

def relative_path(text):
    p = PurePosixPath(text)
    if not text or p.is_absolute() or "\\" in text or "\x00" in text:
        stop("Rejected path")
    if any(x in ("", ".", "..") for x in text.split("/")):
        stop("Rejected path component")
    return p

def source_path(root, text):
    p = relative_path(text)
    cur = root
    for component in p.parts:
        cur = cur / component
        if cur.is_symlink():
            stop("Symlink source rejected")
    resolved = cur.resolve(strict=True)
    try:
        resolved.relative_to(root)
    except ValueError:
        stop("Source escaped canonical root")
    if not stat.S_ISREG(resolved.stat().st_mode):
        stop("Nonregular source rejected")
    return resolved

def identity(data):
    return (
        len(data),
        hashlib.sha256(data).hexdigest(),
        hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest(),
    )

def raw_tree(directory):
    entries = []
    for child in directory.iterdir():
        if child.is_symlink():
            stop("Symlink output rejected")
        if child.is_dir():
            mode, sha, key = b"40000", raw_tree(child), child.name.encode("utf-8") + b"/"
        elif child.is_file():
            mode, sha, key = b"100644", identity(child.read_bytes())[2], child.name.encode("utf-8")
        else:
            stop("Nonregular output rejected")
        entries.append((key, mode + b" " + child.name.encode("utf-8") + b"\0" + bytes.fromhex(sha)))
    body = b"".join(value for _, value in sorted(entries))
    return hashlib.sha1(b"tree " + str(len(body)).encode("ascii") + b"\0" + body).hexdigest()

def main():
    if len(sys.argv) != 5:
        stop("Usage: reconstruct_context.py CANONICAL_ROOT ORIGIN_MAP CONTEXT_INDEX EMPTY_DESTINATION")
    root = Path(sys.argv[1]).resolve(strict=True)
    origin = json.loads(Path(sys.argv[2]).read_text(encoding="utf-8"))
    if origin["schema"] != "p196.nongrowth.fixed442451-7385.origin-map.v1":
        stop("Wrong origin-map schema")
    context = origin["complete_package_contexts"][int(sys.argv[3])]
    if context["complete"] is not True:
        stop("Incomplete context rejected")
    requested = Path(sys.argv[4])
    parent = requested.parent.resolve(strict=True)
    if requested.name in ("", ".", ".."):
        stop("Invalid destination")
    dest = parent / requested.name
    try:
        dest.relative_to(root)
        stop("Destination must be outside the canonical repository")
    except ValueError:
        pass
    if dest.exists() or dest.is_symlink():
        stop("Destination must not exist")
    rows = origin["bodies"]
    planned = []
    seen = set()
    for rel, index in context["members"]:
        p = relative_path(rel)
        if str(p) in seen:
            stop("Duplicate context path")
        seen.add(str(p))
        row = rows[index]
        if row[3] != "100644" or not isinstance(row[1], int) or row[1] < 0:
            stop("Unsupported typed body")
        planned.append((p, row, source_path(root, row[4])))
    dest.mkdir()
    try:
        for rel, row, src in planned:
            with src.open("rb") as stream:
                data = stream.read(row[1] + 1)
            if identity(data) != (row[1], row[2], row[0]):
                stop("Whole body identity mismatch: " + row[4])
            target = dest.joinpath(*rel.parts)
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as stream:
                stream.write(data)
            target.chmod(0o644)
        actual = raw_tree(dest)
        if actual != context["root_git_tree"]:
            stop("Reconstructed raw tree mismatch")
    except BaseException:
        print("FAILED: partial output retained for inspection; no success is claimed.", file=sys.stderr)
        raise
    print(json.dumps({"status": "EXACT_ARCHIVED_PACKAGE_RECONSTRUCTED",
                      "context": context["index"], "tree": actual,
                      "files": len(planned), "executed_preserved_programs": 0}))
if __name__ == "__main__":
    main()
```

## Integration obligation

Register this fixed preservation cut in the existing [formalization backlog](../../../../../docs/FORMALIZATION_BACKLOG.md) and derive final catalog entries from the final census. Do not create a second authoritative backlog. Later canonical promotion must separately bind exact modules, imports and status, followed by fresh compilation, replay and required imported audits.

The projected 35,051 tracked files exceed the currently observed 32,768 tracked-file boundary by 2,283. This source proposal changes no verification capacity or predicate. A separate explicit reviewed capacity amendment and the final exact census remain required before runtime binding. The final materialized commit, final actual body hashes, current native acceptance, final candidate controls and authority are unbound here.
