#!/usr/bin/env python3
"""Review a committed PR tree against its base offline. Findings are advisory.

Run python3 tools/check_repository_hygiene.py --base HEAD^1 on a PR merge,
or supply the exact local base commit. Uncommitted files are ignored. Review
new copies of identical blobs >=512 KiB and unaccompanied checkpoint payloads.
Prefer a canonical link or a documented evidence manifest. Preserve historical
receipts and explain required duplicates. Reuse a publication workflow where
possible. Run tools/check_references.py --check for the full reference audit
and tools/audit_checkpoints.py --check for historical and local manifest pins.

The early review covers changed Markdown/HTML paths and links to removed paths
in ancestor READMEs. Fragments and historical mappings use the full audit.
It samples local files maps and the release manifest envelope, never archives
or remote assets. Text reads are limited to 2 MiB per file and 16 MiB total.
Local SHA-256 checks read up to another 16 MiB. The canonical audits still apply.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import hashlib
import io
import json
import os
import posixpath as path
import re
import subprocess
from urllib.parse import unquote, urlsplit

from check_references import destinations, html_references


LARGE = 512 * 1024
MAX_TEXT = 2 * 1024 * 1024
BUDGET = 16 * 1024 * 1024
DOCS = (".md", ".markdown", ".htm", ".html")
MANIFESTS = {"manifest.json", "source_manifest.json"}
PACKS = "docs/audit/evidence/"
ROOT_PREFIXES = ("calculation/", "lean/", "reports/", "results/", "docs/", "tools/", "reproduction/")
# Only numbered siblings of the one-off publication/repair jobs used here.
FAMILY = re.compile(
    r"\.github/workflows/(research-[a-f0-9]+-(?:checkpoint|[\w-]+-(?:publication|repair)))"
    r"\d+(-publication)?\.ya?ml"
)


def git(*args, data=None):
    return subprocess.check_output(["git", "--no-replace-objects", *args], input=data,
                                   env=dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL=""))


def tree(ref):
    commit = git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}").strip()
    files = {}
    for record in git("ls-tree", "-rz", "--full-tree", commit).split(b"\0"):
        if record:
            meta, name = record.split(b"\t", 1)
            mode, _, oid = meta.split()
            if mode.startswith(b"100"):  # Never follow symlinks or submodules.
                files[os.fsdecode(name)] = oid
    return files


def sizes(oids):
    if not oids:
        return {}
    raw = git("cat-file", "--batch-check", data=b"".join(oid + b"\n" for oid in sorted(oids)))
    return {oid: int(size) for oid, _, size in map(bytes.split, raw.splitlines())}


def blobs(lengths, limit):
    """Batch by opaque Git IDs, never interpolating filenames or reading worktree paths."""
    remaining = BUDGET
    selected = []
    for oid, size in sorted(lengths.items(), key=lambda pair: pair[1]):
        if size > min(limit, remaining):
            break
        selected.append(oid)
        remaining -= size
    if selected:
        raw = io.BytesIO(git("cat-file", "--batch", data=b"".join(oid + b"\n" for oid in selected)))
        for oid in selected:
            if raw.readline().split() != [oid, b"blob", str(lengths[oid]).encode()]:
                raise ValueError("Git blob unavailable for review")
            yield oid, raw.read(lengths[oid])
            if raw.read(1) != b"\n":
                raise ValueError("Incomplete Git blob")


def missing_links(source, text, known, removed=None):
    links = (html_references(text).links if source.lower().endswith((".htm", ".html"))
             else destinations(text))
    for line, url, _ in links:
        try:
            parts = urlsplit(url)
        except ValueError:
            if removed is None:
                yield source, line, "Malformed link " + url
            continue
        if parts.scheme or parts.netloc or not parts.path:
            continue
        target = re.sub(r"\\([() ])", r"\1", unquote(parts.path))
        resolved = path.normpath(target[1:] if target.startswith("/") else path.join(path.dirname(source), target))
        if resolved not in known and (removed is None or resolved in removed):
            yield source, line, "Missing local link target " + resolved + ". Check the path after moves."


def large_files(before, current, changed):
    counts = Counter(before.values())
    lengths = sizes({current[p] for p in changed})
    copies = defaultdict(list)
    contexts = set()
    for name, oid in current.items():
        if lengths.get(oid, 0) >= LARGE:
            copies[oid].append(name)
        if path.basename(name).lower() in MANIFESTS | {"readme.md"}:
            contexts.add(path.dirname(name))
    for oid, names in copies.items():
        extra = len(names) - max(1, counts[oid])
        if extra > 0:
            original, *others = sorted(names, key=lambda p: (p in changed, p))
            yield others[-1], 1, (f"Extra copies of {original} add {extra * lengths[oid]} checkout bytes. "
                                  "Link to the original or document why the copies are needed.")
        if counts[oid]:
            continue
        for name in names:
            if "/" not in name:
                yield name, 1, "Large root file. Consider a topic directory and evidence manifest."
            for prefix in ("research/checkpoints/", "reports/research/"):
                if name.startswith(prefix):
                    parent = path.dirname(name)
                    while parent.startswith(prefix) and parent not in contexts:
                        parent = path.dirname(parent)
                    if not parent.startswith(prefix):
                        yield name, 1, "Large payload without a nearby README or manifest. Record provenance."


def evidence(current, changed, touched, manifests, content):
    pins = []
    for name in sorted(manifests):
        data = content.get(current[name])
        if data is None:
            continue
        try:
            value = json.loads(data)
        except (ValueError, RecursionError):
            if name in changed:
                yield name, 1, "Unreadable evidence JSON. Check the manifest."
            continue
        if name.startswith(PACKS):
            if not (isinstance(value, dict) and value.get("schema") == "p196-evidence-v1"
                    and value.get("repository") == "taco-jpg/p196-algorithm"
                    and isinstance(value.get("source_commit"), str)
                    and re.fullmatch(r"(?!0{40})[0-9a-f]{40}", value["source_commit"])
                    and all(isinstance(value.get(k), str) and value[k].strip()
                            for k in ("command", "toolchain", "source_ref", "release_tag"))
                    and all(isinstance(value.get(k), list) and value[k] for k in ("receipts", "files"))):
                yield name, 1, "Incomplete release evidence. Run tools/evidence_pack.py check MANIFEST."
            continue
        if not isinstance(value, dict) or value.get("source_commit") or value.get("verified_source_commit"):
            continue  # Pinned historical sources belong to audit_checkpoints.py.
        files = value.get("files")
        if not isinstance(files, dict):
            continue
        for key, pin in files.items():
            if not isinstance(pin, dict) or "sha256" not in pin:
                continue
            target = key if key.startswith(ROOT_PREFIXES) else path.join(path.dirname(name), key)
            target = path.normpath(target)
            if name not in changed and target not in touched:
                continue
            if target not in current:
                yield name, 1, "Missing local manifest target " + target + ". Review the original pin."
            else:
                pins.append((name, target, pin))
    payload_sizes = sizes({current[target] for _, target, _ in pins})
    hashes = {oid: hashlib.sha256(data).hexdigest() for oid, data in blobs(payload_sizes, BUDGET)}
    for name, target, pin in pins:
        oid = current[target]
        if pin.get("bytes", payload_sizes[oid]) != payload_sizes[oid] or (
                oid in hashes and hashes[oid] != pin["sha256"]):
            yield name, 1, "Local manifest bytes or SHA-256 differ for " + target + ". Review provenance."
        elif oid not in hashes:
            yield name, 1, "Digest outside the review budget for " + target + ". Run the checkpoint audit."


def review(base):
    before, current = tree(base), tree("HEAD")
    changed = {p for p, oid in current.items() if before.get(p) != oid}
    deleted = before.keys() - current.keys()
    touched = changed | deleted
    if not touched:
        return
    yield from large_files(before, current, changed)
    known = set(current) | {"."}
    families = defaultdict(list)
    manifests = set()
    for name in current:
        if match := FAMILY.fullmatch(name):
            families[match.groups()].append(name)
        if name.startswith(PACKS):
            if name in changed and name.endswith(".json"):
                manifests.add(name)
        elif path.basename(name).lower() in MANIFESTS:
            manifests.add(name)  # Payload edits can stale an untouched manifest.
        parent = path.dirname(name)
        while parent and parent not in known:
            known.add(parent)
            parent = path.dirname(parent)

    # Check inbound navigation after moves without scanning every historical page.
    removed = set(deleted)
    readmes = set()
    for name in deleted:
        while name:
            name = path.dirname(name)
            readmes.add(path.join(name, "README.md"))
            if name and name not in known:
                removed.add(name)
    incoming = (readmes & current.keys()) - changed
    texts = manifests | incoming | {p for p in changed if p.lower().endswith(DOCS) or FAMILY.fullmatch(p)}
    content = dict(blobs(sizes({current[p] for p in texts}), MAX_TEXT))
    for name in sorted((texts & changed) | incoming):
        data = content.get(current[name])
        if data is None:
            yield name, 1, "Outside the text review budget. Run the canonical audits."
        elif name.lower().endswith(DOCS):
            yield from missing_links(name, data.decode(errors="replace"), known,
                                     removed if name in incoming else None)
        elif match := FAMILY.fullmatch(name):
            siblings = [p for p in families[match.groups()] if p != name]
            if (name not in before and siblings and b"contents: write" in data
                    and re.search(rb"branches:\s*(?:\[\s*|-\s*)['\"]?(?:research|maintenance)/", data)):
                yield name, 1, "Numbered branch-specific publisher. Consider reusing " + siblings[0]
    yield from evidence(current, changed, touched, manifests, content)


def escape(text, *, filename=False):
    text = text.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
    return text.replace(":", "%3A").replace(",", "%2C") if filename else text


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", required=True, help="local base commit, e.g. HEAD^1 on a PR merge")
    args = parser.parse_args()
    total = 0
    for total, (name, line, message) in enumerate(review(args.base), 1):
        if total <= 30:
            if os.environ.get("GITHUB_ACTIONS") == "true":
                print(f"::warning file={escape(name, filename=True)},line={line}::{escape(message[:1000])}")
            else:
                print(f"{name!r}:{line}: {message!r}")
    print(f"Repository hygiene found {total} advisory issue(s), up to 30 shown. No proof checks run.")


if __name__ == "__main__":
    main()
