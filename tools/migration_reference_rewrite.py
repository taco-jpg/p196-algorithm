#!/usr/bin/env python3
"""Conservatively rewrite live references in a final physical migration.

Dry-run is the default. Exact input/output blobs, reversible byte hunks and
diffs are emitted as a separate delta. Immutable evidence, public Lean names,
historical Git references, and the union/preservation manifests are untouched.
"""
from __future__ import annotations
import argparse
from collections import Counter
import difflib
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import posixpath
import re
import subprocess
import tempfile
from urllib.parse import parse_qs, quote, unquote

from check_references import prose_only
from physical_migration import DEFAULT_MANIFEST, PhysicalMigration, git_blob, repository_path, restore_edits

REPOSITORY = "taco-jpg/p196-algorithm"
TEXT_EXTENSIONS = {".md", ".markdown", ".rst", ".html", ".htm", ".tex", ".bib",
    ".py", ".sh", ".bash", ".js", ".mjs", ".ts", ".tsx", ".jsx", ".c", ".cpp",
    ".cc", ".h", ".hpp", ".rs", ".go", ".yml", ".yaml", ".toml", ".ini", ".cfg"}
FROZEN_SEGMENTS = {"history", "histories", "archive", "archives", "checkpoint",
    "checkpoints", "snapshot", "snapshots", "frozen", "releases"}
GUARD_TOOLS = {"physical_migration.py", "migration_reference_rewrite.py", "audit_preservation.py",
    "audit_organization_snapshot.py", "check_lean_evidence.py", "check_composed_evidence.py"}
URL = re.compile(r"https?://[^\s<>\"'`]+")
TOKEN = re.compile(r"(?<![A-Za-z0-9_./:\\-])(?:[A-Za-z0-9_.%+@~-]+/)*[A-Za-z0-9_.%+@~-][A-Za-z0-9_.%+@~(),-]*")
HISTORY_GIT = re.compile(r"\bgit\b[^\n]{0,120}\b(?:show|cat-file|archive|ls-tree|log|blame|diff|checkout|restore)\b")
HASH = re.compile(r"(?<![0-9A-Fa-f])[0-9a-fA-F]{40}(?:[0-9a-fA-F]{24})?(?![0-9A-Fa-f])")


class MoveTable:
    def __init__(self, moves):
        if isinstance(moves, dict) and "moves" in moves:
            moves = moves["moves"]
        elif isinstance(moves, dict):
            moves = [{"old_path": old, "new_path": new} if isinstance(new, str)
                     else dict(new, old_path=old) for old, new in moves.items()]
        self.rows, self.destinations = {}, {}
        for row in moves:
            old, new = repository_path(row["old_path"]), repository_path(row["new_path"])
            if old in self.rows or new in self.destinations:
                raise ValueError("Ambiguous physical migration path correspondence")
            self.rows[old], self.destinations[new] = row, old
        for old, row in self.rows.items():
            new = row["new_path"]
            if new != old and new in self.rows and self.rows[new]["new_path"] != new:
                raise ValueError("Overlapping old/new path identities require manual reference review: " + new)
        self.directory_moves, self.reference_paths, self._known_files = {}, frozenset(), None
        self.directory_conflicts = set()

    def resolve(self, old):
        return self.rows.get(old, {}).get("new_path", self.directory_moves.get(old, old))

    def has_mapping(self, old):
        return old in self.rows or old in self.directory_moves

    def bind_known(self, paths):
        """Infer a directory move only from an exact common-prefix bijection."""
        files = paths if isinstance(paths, frozenset) else frozenset(paths)
        if files is self._known_files or files == self._known_files:
            return
        candidates, references = {}, set(files)
        for old in files:
            parts = old.split("/")
            new = self.rows.get(old, {}).get("new_path", old)
            for split in range(1, len(parts)):
                directory, suffix = "/".join(parts[:split]), "/".join(parts[split:])
                references.add(directory)
                candidate = new[:-(len(suffix) + 1)] if new.endswith("/" + suffix) else None
                if directory not in candidates:
                    candidates[directory] = candidate
                elif candidates[directory] != candidate:
                    candidates[directory] = None
        inferred = {old: new for old, new in candidates.items() if new and old != new}
        self.directory_conflicts = {name for old, new in inferred.items() if new in inferred for name in (old, new)}
        self.directory_moves = {old: new for old, new in inferred.items() if old not in self.directory_conflicts}
        self.reference_paths, self._known_files = frozenset(references), files


def skip_reason(source, destination, row=None):
    row = row or {}
    if row.get("immutable") or row.get("reference_policy") in {"historical", "immutable", "frozen"}:
        return "explicit immutable or historical reference policy"
    for name in (source, destination):
        path, lower = PurePosixPath(name), name.lower()
        basename = path.name.lower()
        if path.suffix.lower() == ".lean" or ".lean." in basename:
            return "Lean sources and saved module identities have their own migration owner"
        if any(part.lower() in FROZEN_SEGMENTS for part in path.parts[:-1]):
            return "historical, checkpoint, snapshot or archive payload"
        if any(token in basename for token in ("manifest", "receipt", "preservation", "original-tree", "physical_migration")):
            return "hash-bound manifest, receipt or preservation record"
        if lower.startswith("docs/catalog/"):
            return "generated catalog output"
        if basename.startswith("test_") or basename.endswith(("_test.py", ".test.js", ".test.ts")) or "tests" in path.parts:
            return "test fixtures require separate semantic review"
        if path.parts[0] == "tools" and basename in GUARD_TOOLS:
            return "verification guard with intentional historical path contracts"
        if path.suffix.lower() not in TEXT_EXTENSIONS and path.name not in {"Makefile", "Dockerfile"}:
            return "data, binary, log, frozen text or unsupported format"
    return None


def overlaps(start, end, spans):
    return any(start < right and left < end for left, right in spans)


def reviewed_historical_spans(text, original, row):
    """Protect only individually declared, unchanged and hash-bound text blocks."""
    blocks = row.get("historical_reference_blocks", [])
    if not isinstance(blocks, list):
        raise ValueError("historical_reference_blocks must be a list")
    spans = []
    for block in blocks:
        if not isinstance(block, dict):
            raise ValueError("Invalid historical reference block")
        value, expected, reason = block.get("text"), block.get("sha256"), block.get("reason")
        if (not isinstance(value, str) or not value or not isinstance(reason, str) or not reason.strip()
                or not isinstance(expected, str) or hashlib.sha256(value.encode("utf-8")).hexdigest() != expected):
            raise ValueError("Historical reference block has an invalid exact identity or reason")
        count = original.count(value)
        if not count or text.count(value) != count:
            raise ValueError("Historical reference block changed, disappeared, or was duplicated")
        spans.extend(match.span() for match in re.finditer(re.escape(value), text))
    return spans


def historical_reference_blocks(text):
    """Bound explicit hash-linked historical prose without freezing live sections."""
    historical = re.compile(r"\b(?:historical|history|frozen|original|retained|snapshot|provenance)\b", re.I)
    headings = list(re.finditer(r"(?m)^ {0,3}(#{1,6})[ \t]+([^\n]+)", text))
    spans = []
    for index, heading in enumerate(headings):
        if not historical.search(heading.group(2)):
            continue
        end = len(text)
        for following in headings[index + 1:]:
            if len(following.group(1)) <= len(heading.group(1)):
                end = following.start()
                break
        if HASH.search(text[heading.start():end]):
            spans.append((heading.start(), end))
    for paragraph in re.finditer(r"(?ms)(?:^|(?<=\n\n))[^\n].*?(?=\n[ \t]*\n|\Z)", text):
        block = paragraph.group()
        if historical.search(block) and HASH.search(block):
            spans.append(paragraph.span())
    return spans


def protected_spans(text):
    spans, lines, offset, continuation = historical_reference_blocks(text), [], 0, False
    for line in text.splitlines(keepends=True):
        start, end = offset, offset + len(line)
        lines.append((start, end, line))
        guarded = bool(HISTORY_GIT.search(line) or HASH.search(line) or re.match(r"\s*#\s*include\b", line))
        if guarded or continuation:
            spans.append((start, end))
            continuation = line.rstrip().endswith("\\")
        else:
            continuation = False
        offset = end
    fence = None
    for start, end, line in lines:
        match = re.match(r"^ {0,3}(`{3,}|~{3,})", line)
        if match:
            token = match.group(1)
            if fence is None:
                fence = (start, token[0], len(token))
            elif token[0] == fence[1] and len(token) >= fence[2]:
                if overlaps(fence[0], end, spans):
                    spans.append((fence[0], end))
                fence = None
    if fence and overlaps(fence[0], len(text), spans):
        spans.append((fence[0], len(text)))
    return spans


def markdown_targets(text):
    """Yield (start,end,kind,label,occurrence) without parsing code as prose."""
    clean, hits = prose_only(text), []
    for match in re.finditer(r"^ {0,3}\[((?!\^)[^\]\n]+)\]:\s*(?:<([^>\n]+)>|(\S+))", clean, re.M):
        group = 2 if match.group(2) is not None else 3
        hits.append((*match.span(group), "reference", match.group(1)))
    for match in re.finditer(r"(?<!\\)(!?\[[^\]\n]*\])\(", clean):
        start, cursor, depth = match.end(), match.end(), 1
        while cursor < len(clean) and depth:
            char = clean[cursor]
            if char == "\\":
                cursor += 2
                continue
            if char == "(": depth += 1
            elif char == ")": depth -= 1
            cursor += 1
        if depth: continue
        end = cursor - 1
        while start < end and clean[start].isspace(): start += 1
        while end > start and clean[end - 1].isspace(): end -= 1
        if start < end and clean[start] == "<":
            close = clean.find(">", start + 1, end)
            if close != -1: hits.append((start + 1, close, "inline", match.group(1)))
        else:
            title = re.search(r"\s+[\"']", clean[start:end])
            if title: end = start + title.start()
            if end > start: hits.append((start, end, "inline", match.group(1)))
    counts = Counter()
    for start, end, kind, label in sorted(set(hits)):
        ordinal = counts[kind, label]
        counts[kind, label] += 1
        yield start, end, kind, label, ordinal


def split_suffix(value):
    match = re.search(r"[?#]", value)
    return (value[:match.start()], value[match.start():]) if match else (value, "")


def rewrite_live_url(url, table):
    repository = re.escape(REPOSITORY)
    patterns = (rf"^(https?://github\.com/{repository}/(?:blob|tree|raw)/main/)([^?#]*)(.*)$",
                rf"^(https?://raw\.githubusercontent\.com/{repository}/main/)([^?#]*)(.*)$")
    for pattern in patterns:
        match = re.match(pattern, url)
        if match:
            old = unquote(match.group(2))
            trailing = "/" if old.endswith("/") and old.rstrip("/") in table.directory_moves else ""
            if trailing: old = old.rstrip("/")
            if table.has_mapping(old):
                return match.group(1) + quote(table.resolve(old), safe="/-._~") + trailing + match.group(3)
    match = re.match(rf"^(https?://api\.github\.com/repos/{repository}/contents/)([^?#]*)(\?[^#]*)(.*)$", url)
    if match and parse_qs(match.group(3)[1:]).get("ref") == ["main"]:
        old = unquote(match.group(2))
        if table.has_mapping(old):
            return match.group(1) + quote(table.resolve(old), safe="/-._~") + match.group(3) + match.group(4)
    return url


def rewrite_markdown_target(target, source, destination, table, known_paths):
    if re.match(r"^[A-Za-z][A-Za-z0-9+.-]*:", target):
        return rewrite_live_url(target, table)
    if target.startswith(("#", "//", "/")): return target
    raw, suffix = split_suffix(target)
    decoded = unquote(re.sub(r"\\([()<> ])", r"\1", raw))
    if not decoded: return target
    old = posixpath.normpath(posixpath.join(posixpath.dirname(source), decoded))
    if old.startswith("../") or old == ".." or old not in known_paths: return target
    relative = posixpath.relpath(table.resolve(old), posixpath.dirname(destination) or ".")
    if decoded.startswith("./") and not relative.startswith("."): relative = "./" + relative
    if decoded.endswith("/") and not relative.endswith("/"): relative += "/"
    return quote(relative, safe="/-._~()") + suffix


def rewrite_bytes(data, source_path, destination_path, moves, known_paths=(), *, original_bytes=None):
    """Return (bytes,hunks), using original document coordinates exactly.

    Supply original_bytes for previously edited documents: baseline link labels
    and occurrence counts distinguish untouched, already repaired and deliberately
    retargeted links. plan_rewrites always supplies the exact baseline blob.
    """
    repository_path(source_path); repository_path(destination_path)
    table = moves if isinstance(moves, MoveTable) else MoveTable(moves)
    if skip_reason(source_path, destination_path, table.rows.get(source_path)) or b"\0" in data:
        return data, []
    text = data.decode("utf-8")
    original = (data if original_bytes is None else original_bytes).decode("utf-8")
    known_input = known_paths if isinstance(known_paths, frozenset) else frozenset(known_paths)
    table.bind_known(known_input | table.rows.keys())
    known = table.reference_paths
    guarded = protected_spans(text) + reviewed_historical_spans(text, original, table.rows.get(source_path, {}))
    occupied, replacements = list(guarded), []

    def add(start, end, replacement, kind):
        if replacement == text[start:end] or overlaps(start, end, guarded): return
        for left, right, existing, _ in replacements:
            if start == left and end == right and replacement == existing: return
            if start < right and left < end:
                raise ValueError("Overlapping reference rewrites in " + source_path)
        replacements.append((start, end, replacement, kind))

    if PurePosixPath(source_path).suffix.lower() in {".md", ".markdown"}:
        before_targets, current_targets = list(markdown_targets(original)), list(markdown_targets(text))
        if source_path != destination_path and not known_input and any(
                not original[a:b].startswith(("#", "/"))
                and not re.match(r"^[A-Za-z][A-Za-z0-9+.-]*:", original[a:b])
                for a, b, _, _, _ in before_targets):
            raise ValueError("Moved Markdown documents require the complete baseline known_paths set")
        old_counts = Counter((kind, label) for _, _, kind, label, _ in before_targets)
        new_counts = Counter((kind, label) for _, _, kind, label, _ in current_targets)
        targets = {(kind, label, ordinal): original[start:end]
                   for start, end, kind, label, ordinal in before_targets}
        for start, end, kind, label, ordinal in current_targets:
            occupied.append((start, end))
            target = text[start:end]
            previous = targets.get((kind, label, ordinal))
            if previous is None or old_counts[kind, label] != new_counts[kind, label]: continue
            desired = rewrite_markdown_target(previous, source_path, destination_path, table, known)
            if target == desired: continue
            if target == previous: add(start, end, desired, "markdown-destination")
            # Owner-retargeted/new links are preserved, not guessed from old coordinates.

    for match in URL.finditer(text):
        start, end = match.span(); value = match.group()
        while value and value[-1] in ".,;": value, end = value[:-1], end - 1
        while value.endswith(")") and value.count(")") > value.count("("):
            value, end = value[:-1], end - 1
        occupied.append((start, end))
        if not overlaps(start, end, [(a, b) for a, b, _, _ in replacements]):
            add(start, end, rewrite_live_url(value, table), "live-main-url")
    for match in TOKEN.finditer(text):
        start, end = match.span()
        if overlaps(start, end, occupied): continue
        token = match.group(); prefix = "./" if token.startswith("./") else ""
        raw = token[len(prefix):]; candidate = unquote(raw)
        while not table.has_mapping(candidate) and raw and raw[-1] in ".,;)":
            raw, end = raw[:-1], end - 1; candidate = unquote(raw)
        if not table.has_mapping(candidate): continue
        new = table.resolve(candidate)
        if any(char.isspace() for char in new): continue
        add(start, end, prefix + (quote(new, safe="/-._~") if "%" in raw else new), "explicit-repository-path")
    parts, cursor, hunks = [], 0, []
    for start, end, replacement, kind in sorted(replacements):
        parts.extend((text[cursor:start], replacement))
        hunks.append({"offset": len(text[:start].encode("utf-8")), "old": text[start:end], "new": replacement, "kind": kind})
        cursor = end
    parts.append(text[cursor:]); after = "".join(parts).encode("utf-8")
    if hunks and restore_edits(after, hunks) != data:
        raise ValueError("Reference delta cannot recover exact original bytes")
    return after, hunks


def plan_rewrites(root, manifest):
    """Produce a reviewable delta; every old identity must match the base tree."""
    root = Path(root).resolve()
    migration = PhysicalMigration(root, manifest)
    manifest = migration.document
    table = MoveTable(manifest["moves"])
    baseline = migration.baseline_entries()
    table.bind_known(frozenset(baseline))
    result = {"schema_version": 1, "operation": "physical-migration-reference-delta",
        "base_commit": manifest["base_commit"],
        "source_manifest_canonical_sha256": hashlib.sha256(json.dumps(manifest, sort_keys=True, separators=(",", ":")).encode()).hexdigest(),
        "applied": False, "changes": [], "skipped": [], "errors": [],
        "manual_directory_review": sorted(table.directory_conflicts)}
    for old, row in migration.moves.items():
        entry = baseline.get(old)
        if not entry or row["old_blob"] != entry["git_blob_sha1"] or row["old_mode"] != entry["git_mode"]:
            result["errors"].append("Migration original path/blob/mode does not match its baseline: " + old)
    for current, edit in migration.edits.items():
        old = migration.original_path(current)
        entry = baseline.get(old)
        if not entry or edit["old_blob"] != entry["git_blob_sha1"]:
            result["errors"].append("Edited original path/blob does not match its baseline: " + old)
    if result["errors"]:
        return result
    for old, entry in sorted(baseline.items()):
        new = table.resolve(old)
        row, edit = table.rows.get(old, {}), migration.edits.get(new, {})
        reason = skip_reason(old, new, row) or skip_reason(old, new, edit)
        if reason:
            result["skipped"].append({"old_path": old, "new_path": new, "reason": reason})
            continue
        try:
            path = root / new
            if not path.is_file() or path.is_symlink() or not path.resolve().is_relative_to(root):
                raise ValueError("Final candidate is missing or replaced by a link: " + new)
            ancestor = path.parent
            while ancestor != root:
                if ancestor.is_symlink(): raise ValueError("Final candidate traverses a symlink: " + new)
                ancestor = ancestor.parent
            data = path.read_bytes()
            expected = row.get("new_blob", edit.get("new_blob", entry["git_blob_sha1"]))
            if git_blob(data) != expected:
                raise ValueError("Candidate bytes differ from the supplied union binding: " + new)
            if b"\0" in data:
                result["skipped"].append({"old_path": old, "new_path": new, "reason": "binary payload"})
                continue
            if git_blob(data) == entry["git_blob_sha1"]:
                original = data
            else:
                original = subprocess.run(["git", "cat-file", "blob", entry["git_blob_sha1"]],
                    cwd=root, capture_output=True, check=True).stdout
                if git_blob(original) != entry["git_blob_sha1"]:
                    raise ValueError("Recovered original source has the wrong identity: " + old)
            after, hunks = rewrite_bytes(data, old, new, table, baseline.keys(), original_bytes=original)
            if after == data: continue
            result["changes"].append({"old_path": old, "path": new,
                "old_blob": entry["git_blob_sha1"], "input_blob": git_blob(data),
                "new_blob": git_blob(after), "output_blob": git_blob(after),
                "reason": "Repair exact live path references in original document coordinates; preserve mathematical names.",
                "content_edits": hunks,
                "diff": "".join(difflib.unified_diff(data.decode().splitlines(keepends=True),
                    after.decode().splitlines(keepends=True), fromfile=new, tofile=new))})
        except UnicodeDecodeError:
            result["skipped"].append({"old_path": old, "new_path": new, "reason": "non-UTF-8 payload"})
        except (OSError, ValueError, subprocess.CalledProcessError) as error:
            result["errors"].append(str(error))
    return result


def apply_hunks(before, hunks):
    parts, cursor = [], 0
    for hunk in hunks:
        offset, old, new = hunk["offset"], hunk["old"].encode(), hunk["new"].encode()
        if offset < cursor or before[offset:offset + len(old)] != old:
            raise ValueError("Delta does not match the current candidate bytes")
        parts.extend((before[cursor:offset], new)); cursor = offset + len(old)
    parts.append(before[cursor:])
    return b"".join(parts)


def apply_plan(root, plan):
    """Apply exact byte leases; record partial writes and never update the union."""
    if plan.get("errors"):
        raise ValueError("Refusing to apply a reference plan containing errors")
    root, prepared = Path(root).resolve(), []
    for change in plan["changes"]:
        if skip_reason(change["old_path"], change["path"], change):
            raise ValueError("Reference delta attempts to write a protected payload: " + change["path"])
        path = root / repository_path(change["path"])
        if path.is_symlink() or not path.resolve().is_relative_to(root):
            raise ValueError("Reference target was replaced by a link")
        ancestor = path.parent
        while ancestor != root:
            if ancestor.is_symlink(): raise ValueError("Reference target traverses a link")
            ancestor = ancestor.parent
        before = path.read_bytes()
        if git_blob(before) != change["input_blob"]:
            raise ValueError("Reference target changed after planning: " + change["path"])
        after = apply_hunks(before, change["content_edits"])
        if (git_blob(after) != change["new_blob"] or change.get("output_blob", change["new_blob"]) != change["new_blob"]
                or restore_edits(after, change["content_edits"]) != before):
            raise ValueError("Reference delta has an inconsistent output identity")
        prepared.append((path, after, path.stat().st_mode, change))
    plan["applied_paths"] = []
    for path, after, mode, change in prepared:
        if path.is_symlink() or git_blob(path.read_bytes()) != change["input_blob"]:
            raise ValueError("Reference target changed during application: " + change["path"])
        descriptor, temporary = tempfile.mkstemp(prefix=".reference-rewrite-", dir=path.parent)
        try:
            with os.fdopen(descriptor, "wb") as stream: stream.write(after)
            os.chmod(temporary, mode); os.replace(temporary, path)
            plan["applied_paths"].append(change["path"])
        finally:
            if os.path.exists(temporary): os.unlink(temporary)
    plan["applied"] = True
    plan["union_manifest_update_required"] = bool(prepared)
    return plan


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--manifest", default=DEFAULT_MANIFEST)
    parser.add_argument("--output", type=Path, required=True, help="Separate review/recovery delta outside the repository")
    parser.add_argument("--write", action="store_true", help="Apply the exact proposed delta after preflight")
    args = parser.parse_args()
    if args.output.resolve().is_relative_to(args.root.resolve()):
        parser.error("--output must be outside the repository; preserve the union manifest and source files")
    from physical_migration import migration_document
    manifest = migration_document((args.root / args.manifest).read_bytes())
    plan = plan_rewrites(args.root, manifest)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(plan, indent=2, ensure_ascii=False) + "\n")
    if args.write and not plan["errors"]:
        try: apply_plan(args.root, plan)
        except (OSError, ValueError) as error: plan["errors"].append(str(error))
        finally: args.output.write_text(json.dumps(plan, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({"changed_files": len(plan["changes"]), "skipped_files": len(plan["skipped"]),
        "errors": len(plan["errors"]), "applied": plan["applied"], "delta": str(args.output)}, sort_keys=True))
    return 1 if plan["errors"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
