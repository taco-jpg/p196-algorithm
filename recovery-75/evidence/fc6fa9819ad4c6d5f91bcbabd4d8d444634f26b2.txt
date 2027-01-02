#!/usr/bin/env python3
"""Implementation helpers for the sole tools/check_references.py audit CLI.

No third-party dependencies and no network access. --check fails for broken active
links, undefined TeX citations/references, and missing explicit repository paths.
Historical omissions are retained in a small, explained exceptions ledger; they
are reported, never counted as a successful resolution. External URLs join the existing dated citation receipts; no network request
is made by this helper.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
import csv
import hashlib
from html import unescape
import io
import json
import os
from pathlib import Path
import posixpath
import re
import subprocess
import stat
from urllib.parse import unquote, urlsplit
import zipfile

from physical_migration import load_migration, git_blob
from historical_origins import HistoricalOrigins, HistoricalGit, measure_current

ROOT = Path(__file__).resolve().parents[1]
DATA = Path("docs/audit")
ARCHIVE_CONTEXTS = Path("docs/ARCHIVE_REFERENCE_CONTEXTS.json")
ARCHIVE_MEMBER_ALIASES = Path("docs/ARCHIVE_MEMBER_ALIASES.json")
OUTPUTS = {
    str(DATA / "reference_audit.json"),
    str(DATA / "external_links.tsv"),
    str(DATA / "checkpoint_inventory.tsv"),
}
EXTENSIONS = {".md", ".markdown", ".tex", ".html", ".htm", ".bib", ".txt"}
PATH_PREFIX = re.compile(r"^(?:\.{1,2}/)*(?:lean|calculation|reports|results|docs|tools|sprint|research|reproduction|archive|archives|chain_hunt_2026-11-11)/")
PLAIN_PATH_RE = re.compile(r"(?<![A-Za-z0-9_:/])((?:\.{1,2}/)*(?:lean|calculation|reports|results|docs|tools|sprint|research|reproduction|archive|archives|chain_hunt_2026-11-11)/[^\s`<>\"'{}\[\]|\\*=]+)")
URL_RE = re.compile(r"https?://[^\s<>\[\]`\"{}\\]+")
FENCE_RE = re.compile(r"(?ms)^ {0,3}(`{3,}|~{3,})[^\n]*\n.*?^ {0,3}\1[^\n]*(?:\n|$)")
CODE_RE = re.compile(r"(?<!`)(`+)([^`\n]+)\1(?!`)")


def tracked_and_new() -> list[str]:
    # The public checker is also used on isolated temporary-document fixtures.
    # Real repository worktrees always have a .git directory or worktree file.
    if not (ROOT / ".git").exists():
        return sorted(path.relative_to(ROOT).as_posix() for path in ROOT.rglob("*") if path.is_file())
    raw = subprocess.check_output(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"], cwd=ROOT
    )
    removed = set(subprocess.check_output(["git", "ls-files", "--deleted", "-z"], cwd=ROOT).decode().split("\0"))
    return sorted({p for p in raw.decode().split("\0") if p and p not in removed})


def blank(match: re.Match) -> str:
    return re.sub(r"[^\n]", " ", match.group())


def prose(text: str, inline: bool = True) -> str:
    return _prose_parser(text, inline=inline)


def text_anchors(text: str, extension: str) -> set[str]:
    if extension in {".md", ".markdown"}:
        return _heading_parser(text)
    if extension == ".txt":
        # GitHub's plain-text source viewer has line anchors, not Markdown headings.
        return set()
    return _html_parser(text).anchors


def anchors(path: Path) -> set[str]:
    return text_anchors(path.read_text(errors="replace"), path.suffix.lower())


def markdown_links(text: str):
    for line, target, syntax in _destination_parser(text):
        yield line, {"inline": "markdown-link", "reference": "markdown-reference", "html": "html-attribute"}.get(syntax, syntax), target


def inline_paths(text: str):
    clean = prose(text, inline=False)
    for match in CODE_RE.finditer(clean):
        target = match.group(2).strip()
        if not PATH_PREFIX.match(target):
            continue
        # These are mathematical patterns or command lines, not literal file names.
        if any(c in target for c in " \t{}*<>|\\") or "..." in target or "NN" in target:
            continue
        prefix = clean[max(0, match.start() - 20):match.start()]
        kind = "git-ref" if re.search(r"\bbranch\s*:?\s*$", prefix, re.I) else "source-path"
        yield clean.count("\n", 0, match.start()) + 1, kind, target


def plain_text_references(text: str, source: str, known_paths: set[Path]):
    """Read explicit references in textual records, without treating array math as links."""
    seen = set()
    for line, kind, target in markdown_links(text):
        try:
            parts = urlsplit(target)
        except ValueError:
            # Keep malformed URI evidence for the normal resolver to reject.
            parts = None
        path = parts.path if parts is not None else ""
        candidates = [ROOT / Path(source).parent / path, ROOT / path]
        path_syntax = (parts is None or bool(parts.scheme) or target.startswith(("//", "#", "/", "./", "../"))
                       or bool(PATH_PREFIX.match(path)) or path.endswith("/")
                       or bool(re.search(r"\.[A-Za-z][A-Za-z0-9_-]*$", path))
                       or any(Path(os.path.abspath(p)) in known_paths for p in candidates if path))
        # Plain numerical records contain expressions such as q[R](x) and
        # q[R](1-b). They have no URI/path syntax and are not navigation.
        if not path_syntax:
            continue
        seen.add((line, target))
        yield line, kind, target
    for line, kind, target in inline_paths(text):
        if (line, target) not in seen:
            seen.add((line, target))
            yield line, kind, target
    clean = URL_RE.sub(blank, prose(text, inline=False))
    for match in PLAIN_PATH_RE.finditer(clean):
        target = match.group(1).rstrip(".,;:")
        for closing, opening in ((")", "("), ("]", "[")):
            while target.endswith(closing) and target.count(closing) > target.count(opening):
                target = target[:-1]
        # grep-style saved output uses filename:diagnostic. Prefer an actual
        # complete filename, otherwise recognize its existing filename prefix.
        def present(path):
            return any(Path(os.path.abspath(p)) in known_paths
                       for p in (ROOT / Path(source).parent / path, ROOT / path))
        if ":" in target and not present(target):
            prefix = target.split(":", 1)[0]
            if present(prefix):
                target = prefix
        if any(c in target for c in "{}*<>|\\$=") or "..." in target or "NN" in target:
            continue
        line = clean.count("\n", 0, match.start()) + 1
        if (line, target) not in seen:
            seen.add((line, target))
            prefix = clean[max(0, match.start() - 24):match.start()]
            kind = "git-ref" if re.search(r"\bbranch\s*:?\s*$", prefix, re.I) else "source-path"
            yield line, kind, target


def tex_links(text: str):
    clean = re.sub(r"(?m)(?<!\\)%.*$", blank, text)
    for match in re.finditer(r"\\(includegraphics|input|include|bibliography)(?:\[[^]]*\])?\{([^}]+)\}", clean):
        for target in match.group(2).split(","):
            yield clean.count("\n", 0, match.start()) + 1, "tex-" + match.group(1), target.strip()
    for match in re.finditer(r"\\(?:href|url)\{([^}]+)\}", clean):
        yield clean.count("\n", 0, match.start()) + 1, "tex-url", match.group(1)


def load_dispositions(migration=None) -> dict:
    mapped = migration.resolve if migration is not None else lambda p: p
    path = ROOT / mapped("docs/REFERENCE_DISPOSITIONS.json")
    value = json.loads(path.read_text()) if path.exists() else {}
    rows = value.get("references", [])
    result = {}
    for row in rows:
        result[f"{mapped(row['source'])}::{row['initial_reference']}"] = row
        # These two maintained guides explicitly discuss the original source
        # references. No other document receives a blanket path exemption.
        for central in ("docs/REFERENCE_AUDIT.md", "docs/CHECKPOINTS.md"):
            result[f"{mapped(central)}::{row['initial_reference']}"] = row
    return result


def load_archive_reference_contexts(files: list[str], document_texts: dict) -> tuple[dict, dict]:
    """Bind exact archived candidate copies to identical current navigation pages.

    This changes only the reference-resolution base for individually pinned
    Markdown members. It supplies no path exception or mathematical acceptance.
    Validated archive bytes are reused by the ordinary ZIP reader below.
    """
    def fail(detail):
        raise ValueError("Invalid archive reference context: " + detail)

    def unique_object(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                fail("duplicate JSON key " + repr(key))
            result[key] = value
        return result

    def safe_path(value):
        if (not isinstance(value, str) or not value or value != value.strip()
                or any(char in value for char in "\\\x00\r\n!?#%:")
                or any(part in {"", ".", ".."} for part in value.split("/"))):
            fail("noncanonical relative path " + repr(value))
        return value

    file_set = set(files)

    def current_file(relative):
        path = ROOT / relative
        if (relative not in file_set or not path.is_file() or path.is_symlink()
                or not path.resolve().is_relative_to(ROOT)):
            fail("missing or unsafe current file " + relative)
        return path

    ledger = ROOT / ARCHIVE_CONTEXTS
    if not ledger.exists() and str(ARCHIVE_CONTEXTS) not in file_set:
        return {}, {}
    value = json.loads(current_file(str(ARCHIVE_CONTEXTS)).read_text(encoding="utf-8"),
                       object_pairs_hook=unique_object)
    if (not isinstance(value, dict) or set(value) != {"schema_version", "contexts"}
            or type(value["schema_version"]) is not int or value["schema_version"] != 1
            or not isinstance(value["contexts"], list)):
        fail("expected schema_version1 and a contexts list")
    fields = {"id", "archive_path", "archive_sha256", "member_path", "member_sha256",
              "context_document", "context_sha256", "reason"}
    result, archive_bytes, seen_ids, seen_keys = {}, {}, set(), set()
    for row in value["contexts"]:
        if not isinstance(row, dict) or set(row) != fields or not all(isinstance(v, str) for v in row.values()):
            fail("unexpected or missing binding fields")
        if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*", row["id"]) or not row["reason"].strip():
            fail("binding requires an identifier and explanation")
        archive, member, context = (safe_path(row[k]) for k in ("archive_path", "member_path", "context_document"))
        key = (archive, member)
        folded_key = (archive.casefold(), member.casefold())
        if row["id"] in seen_ids or folded_key in seen_keys:
            fail("duplicate binding " + row["id"])
        seen_ids.add(row["id"])
        seen_keys.add(folded_key)
        if (not archive.endswith(".zip") or Path(member).suffix.lower() not in {".md", ".markdown"}
                or Path(context).suffix.lower() not in {".md", ".markdown"}):
            fail("binding must name a ZIP Markdown member and a current Markdown document")
        for field in ("archive_sha256", "member_sha256", "context_sha256"):
            if not re.fullmatch(r"[0-9a-f]{64}", row[field]):
                fail("invalid SHA-256 in " + field)
        archive_path = current_file(archive)
        if archive not in archive_bytes:
            archive_bytes[archive] = archive_path.read_bytes()
        raw_archive = archive_bytes[archive]
        if hashlib.sha256(raw_archive).hexdigest() != row["archive_sha256"]:
            fail("archive hash mismatch for " + archive)
        try:
            with zipfile.ZipFile(io.BytesIO(raw_archive)) as package:
                matches = [info for info in package.infolist() if info.filename.casefold() == member.casefold()]
                if (len(matches) != 1 or matches[0].filename != member or matches[0].is_dir()
                        or (matches[0].external_attr >> 16) & 0o170000 not in {0, 0o100000}):
                    fail("missing or ambiguous regular Markdown member " + member)
                raw_member = package.read(matches[0])
        except (zipfile.BadZipFile, RuntimeError, NotImplementedError) as error:
            fail("unreadable archive member: " + str(error))
        if hashlib.sha256(raw_member).hexdigest() != row["member_sha256"]:
            fail("member hash mismatch for " + member)
        raw_context = current_file(context).read_bytes()
        if hashlib.sha256(raw_context).hexdigest() != row["context_sha256"]:
            fail("context document hash mismatch for " + context)
        if raw_member != raw_context:
            fail("archive member and context document bytes differ")
        try:
            context_text = raw_context.decode("utf-8")
        except UnicodeDecodeError:
            fail("context document is not UTF-8")
        if document_texts.get(context) != context_text:
            fail("context document differs from the current audit snapshot")
        result[key] = dict(row)
    return result, archive_bytes


def load_archive_member_aliases(files: list[str], archive_bytes: dict, contexts: dict) -> dict:
    """Bind one exact source occurrence to a real snapshot in the same ZIP.

    This never supplies a current-repository path or a missing-target exception.
    The source, archive, observation receipt and snapshot are independently
    pinned. Large snapshot members are hashed incrementally, without retention.
    """
    def fail(detail):
        raise ValueError("Invalid archive member alias: " + detail)

    def unique_object(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                fail("duplicate JSON key " + repr(key))
            result[key] = value
        return result

    def safe_path(value):
        if (not isinstance(value, str) or not value or value != value.strip()
                or any(char in value for char in "\\\x00\r\n!?#%:")
                or any(part in {"", ".", ".."} for part in value.split("/"))):
            fail("noncanonical relative path " + repr(value))
        return value

    file_set = set(files)

    def current_file(relative):
        path = ROOT / relative
        if (relative not in file_set or not path.is_file() or path.is_symlink()
                or not path.resolve().is_relative_to(ROOT)):
            fail("missing or unsafe current file " + relative)
        return path

    ledger = ROOT / ARCHIVE_MEMBER_ALIASES
    if not ledger.exists() and str(ARCHIVE_MEMBER_ALIASES) not in file_set:
        return {}
    value = json.loads(current_file(str(ARCHIVE_MEMBER_ALIASES)).read_text(encoding="utf-8"),
                       object_pairs_hook=unique_object)
    if (not isinstance(value, dict) or set(value) != {"schema_version", "aliases"}
            or type(value["schema_version"]) is not int or value["schema_version"] != 1
            or not isinstance(value["aliases"], list)):
        fail("expected schema_version1 and an aliases list")
    strings = {"id", "archive_path", "archive_sha256", "member_path", "member_sha256",
               "logical_base", "kind", "target", "snapshot_member_path", "snapshot_sha256",
               "observation_member_path", "observation_sha256", "reason"}
    integers = {"member_bytes", "line", "occurrences", "snapshot_bytes"}
    result, ids, keys = {}, {row["id"] for row in contexts.values()}, set()
    for row in value["aliases"]:
        if (not isinstance(row, dict) or set(row) != strings | integers
                or any(not isinstance(row[k], str) for k in strings)
                or any(type(row[k]) is not int or row[k] < 1 for k in integers)):
            fail("unexpected, missing or incorrectly typed alias fields")
        if (not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*", row["id"])
                or not row["reason"].strip() or row["id"] in ids):
            fail("invalid or duplicate alias identifier")
        ids.add(row["id"])
        archive, member, target, snapshot, observation = (
            safe_path(row[k]) for k in ("archive_path", "member_path", "target",
                                       "snapshot_member_path", "observation_member_path"))
        if (not archive.endswith(".zip") or Path(member).suffix.lower() not in {".md", ".markdown"}
                or row["logical_base"] != "." or row["kind"] != "source-path" or row["occurrences"] != 1
                or snapshot != "preservation/snapshots/before/" + target
                or (archive, member) in contexts):
            fail("alias must name one repository-root source-path occurrence and its same-ZIP before snapshot")
        key = (archive, member, row["line"], row["kind"], target)
        folded = (archive.casefold(), member.casefold(), row["line"], row["kind"], target.casefold())
        if folded in keys:
            fail("duplicate alias occurrence")
        keys.add(folded)
        for field in ("archive_sha256", "member_sha256", "snapshot_sha256", "observation_sha256"):
            if not re.fullmatch(r"[0-9a-f]{64}", row[field]):
                fail("invalid SHA-256 in " + field)
        archive_path = current_file(archive)
        if archive not in archive_bytes:
            archive_bytes[archive] = archive_path.read_bytes()
        raw_archive = archive_bytes[archive]
        if hashlib.sha256(raw_archive).hexdigest() != row["archive_sha256"]:
            fail("archive hash mismatch for " + archive)
        try:
            with zipfile.ZipFile(io.BytesIO(raw_archive)) as package:
                def regular(name):
                    matches = [info for info in package.infolist() if info.filename.casefold() == name.casefold()]
                    if (len(matches) != 1 or matches[0].filename != name or matches[0].is_dir()
                            or (matches[0].external_attr >> 16) & 0o170000 not in {0, 0o100000}):
                        fail("missing or ambiguous regular member " + name)
                    return matches[0]

                source_info, snapshot_info, observation_info = (regular(name) for name in (member, snapshot, observation))
                if source_info.file_size != row["member_bytes"] or snapshot_info.file_size != row["snapshot_bytes"]:
                    fail("bound member size mismatch")
                raw_source = package.read(source_info)
                if hashlib.sha256(raw_source).hexdigest() != row["member_sha256"]:
                    fail("source member hash mismatch")
                text = raw_source.decode("utf-8")
                occurrences = [item for item in list(markdown_links(text)) + list(inline_paths(text))
                               if item == (row["line"], row["kind"], target)]
                if len(occurrences) != row["occurrences"]:
                    fail("bound source occurrence missing or ambiguous")
                observed_bytes = package.read(observation_info)
                if hashlib.sha256(observed_bytes).hexdigest() != row["observation_sha256"]:
                    fail("observation member hash mismatch")
                observed = json.loads(observed_bytes.decode("utf-8"), object_pairs_hook=unique_object)
                if (not isinstance(observed, dict) or type(observed.get("bytes")) is not int
                        or observed.get("bytes") != row["snapshot_bytes"]
                        or observed.get("sha256") != row["snapshot_sha256"]):
                    fail("observation does not bind this exact snapshot")
                digest, size = hashlib.sha256(), 0
                with package.open(snapshot_info) as stream:
                    while chunk := stream.read(1024 * 1024):
                        digest.update(chunk)
                        size += len(chunk)
                if size != row["snapshot_bytes"] or digest.hexdigest() != row["snapshot_sha256"]:
                    fail("snapshot member hash or size mismatch")
        except (zipfile.BadZipFile, RuntimeError, NotImplementedError, UnicodeDecodeError) as error:
            fail("unreadable bound archive member: " + str(error))
        result[key] = dict(row)
    return result


def load_online_checks(root: Path, migration=None) -> dict:
    """Join existing dated receipts; this function performs no network access."""
    result = {}
    sources = (
        (DATA / "external_link_checks.json", "checks", "checked_date"),
        (Path("docs/GITHUB_REFERENCE_AUDIT.json"), "references", "audit_date"),
        (DATA / "external_citations.json", "checks", "checked_on"),
    )
    for relative, collection, fallback_date in sources:
        if migration is not None:
            relative = Path(migration.resolve(str(relative)))
        path = root / relative
        if not path.exists():
            continue
        document = json.loads(path.read_text())
        records = document.get(collection, [])
        # The expanded historical audit used a URL-keyed map; the canonical
        # dated list and the earlier ten-record receipt both use a list.
        if isinstance(records, dict):
            records = [dict(row, url=row.get("url", url)) for url, row in records.items()]
        for recorded in records:
            row = dict(recorded)
            url = row["url"]
            status = row.get("status", row.get("error", "recorded"))
            if url.lower().endswith(".pdf") and status == 200 and "pdf" not in row.get("content_type", "").lower():
                status = "redirect-is-not-cited-pdf"
            row.update(
                status=status,
                checked_date=row.get("checked_date") or row.get("supplemental_audit_date") or row.get("checked_on") or document.get(fallback_date),
                evidence_path=str(relative),
            )
            if url in result:
                row["earlier_check"] = result[url]
            result[url] = row
    return result


def audit(root: Path, destination_parser, heading_parser, prose_parser, html_parser, bare_url_parser, progress=False) -> dict:
    global ROOT, _destination_parser, _heading_parser, _prose_parser, _html_parser, _bare_url_parser
    ROOT = root.resolve()
    _destination_parser, _heading_parser, _prose_parser = destination_parser, heading_parser, prose_parser
    _html_parser = html_parser
    _bare_url_parser = bare_url_parser
    files = tracked_and_new()
    migration = load_migration(ROOT)
    migration_errors = migration.validate()
    if migration_errors:
        raise ValueError("Invalid physical migration: " + "; ".join(migration_errors))
    from source_coverage import document_moves
    moves = document_moves(ROOT, migration)
    relocation_aliases = migration.path_aliases()
    former = {new: old for old, new in moves.items()}
    historical_sources = {
        row["new_path"]: old for old, row in migration.moves.items()
        if row.get("reference_policy") == "historical"
        and row["old_blob"] == row["new_blob"]
    }
    origin_index = (HistoricalOrigins(migration.document)
                    if migration.present and "historical_origins" in migration.document else None)
    qualified_sources = origin_index.sets() if origin_index is not None else {}
    historical_git = HistoricalGit(ROOT, origin_index) if origin_index is not None else None
    qualified_text_cache, qualified_current_cache = {}, {}
    baseline_files = migration.baseline_entries() if migration.present else {}
    baseline_paths = set(baseline_files)
    for name in baseline_files:
        baseline_paths.update(str(parent) for parent in Path(name).parents)
    # Use the Git inventory for path membership. Repeated filesystem stat/resolve
    # calls made whole-tree audits needlessly slow on remote workspaces.
    known_paths = {ROOT}
    for name in files:
        path = ROOT / name
        known_paths.add(path)
        for parent in path.parents:
            if parent == ROOT.parent:
                break
            known_paths.add(parent)
    current_outputs = {migration.resolve(p) for p in OUTPUTS}
    candidates = [p for p in files if Path(p).suffix.lower() in EXTENSIONS and p not in current_outputs]
    # Read each document once. This preserves the upstream checker improvement
    # for remote filesystems and also avoids rereading documents for anchors.
    def read_document(name):
        raw = (ROOT / name).read_bytes()
        if name in qualified_sources:
            # Every origin of one canonical row has the same full byte tuple.
            origin = qualified_sources[name][0]
            mode = "100755" if (ROOT / name).stat().st_mode & stat.S_IXUSR else "100644"
            if (git_blob(raw), mode, len(raw), hashlib.sha256(raw).hexdigest()) != (
                    origin["source_blob"], origin["source_mode"],
                    origin["bytes"], origin["sha256"]):
                raise ValueError("Historical document changed before reference inspection: " + name)
        if Path(name).suffix.lower() == ".txt":
            if b"\0" in raw:
                return None, "binary-content-nul-byte"
            try:
                return raw.decode("utf-8"), None
            except UnicodeDecodeError:
                return None, "non-utf8-plain-text"
        return raw.decode("utf-8", errors="replace"), None
    with ThreadPoolExecutor(max_workers=16) as pool:
        decoded = dict(zip(candidates, pool.map(read_document, candidates)))
    document_texts = {name: body for name, (body, reason) in decoded.items() if reason is None}
    skipped_prose_files = [{"path": name, "reason": reason} for name, (_, reason) in decoded.items() if reason is not None]
    docs = list(document_texts)
    dispositions = load_dispositions(migration)
    archive_contexts, context_archive_bytes = load_archive_reference_contexts(files, document_texts)
    archive_aliases = load_archive_member_aliases(files, context_archive_bytes, archive_contexts)
    online_checks = load_online_checks(ROOT, migration)
    archive_members = defaultdict(list)
    archive_documents = []
    archive_contents = {}
    for name in files:
        if name.endswith(".zip"):
            try:
                archive_input = io.BytesIO(context_archive_bytes[name]) if name in context_archive_bytes else ROOT / name
                with zipfile.ZipFile(archive_input) as package:
                    names = {member for member in package.namelist() if not member.endswith("/")}
                    archive_contents[name] = names
                    for member in package.namelist():
                        if not member.endswith("/"):
                            bits = member.split("/")
                            for j in range(len(bits) - 1):
                                archive_members["/".join(bits[j:])].append(f"{name}!{member}")
                            if Path(member).suffix.lower() in {".md", ".markdown"}:
                                archive_documents.append((name, member, package.read(member).decode("utf-8", errors="replace")))
            except zipfile.BadZipFile:
                pass
    records = []
    external = defaultdict(set)
    anchor_cache = {}
    line_cache = {}
    historical_text_cache = {}
    known_files = {ROOT / name for name in files}
    checkpoints = []

    def attach_origin(row, origin):
        row["historical_origin"] = dict(origin)
        row["original_source"] = origin["source_path"]
        row["snapshot_commit"] = origin["source_commit"]
        row["reference_context_scope"] = (
            "exact immutable source commit/path; historical provenance only")

    class OriginalPaths:
        def __init__(self, commit):
            self.commit = commit

        def __contains__(self, path):
            if not path.is_relative_to(ROOT):
                return False
            name = path.relative_to(ROOT).as_posix()
            return historical_git.entry(self.commit, name) is not None

    def historical_text(commit, name, entry):
        key = (commit, name)
        if key in qualified_text_cache:
            return qualified_text_cache[key]
        body = historical_git.read_blob(entry).decode("utf-8", errors="replace")
        if len(qualified_text_cache) >= 64:
            qualified_text_cache.clear()
        if len(body) <= 1024 * 1024:
            qualified_text_cache[key] = body
        return body

    def resolve_qualified_historical(row, candidates, suffix, origin):
        """Resolve each original context separately, with exact current retention."""
        commit = origin["source_commit"]
        for candidate in candidates:
            if not candidate.is_relative_to(ROOT):
                continue
            original = candidate.relative_to(ROOT).as_posix()
            entry = historical_git.entry(commit, original)
            if entry is None:
                continue
            row.update(status="historical-migration-reference", snapshot_path=original,
                       detail="The exact original commit/path resolves this frozen reference; current source or native acceptance is not inferred.")
            fragment = unquote(suffix)
            if entry["kind"] == "tree":
                if fragment:
                    row.update(status="missing-anchor",
                               detail="A historical directory has no file anchor.")
                records.append(row)
                return
            current = origin_index.resolve(original, source_commit=commit)
            if current is None:
                current = migration.resolve(original)
            if ROOT / current not in known_files:
                row.update(status="missing-path",
                           detail="The exact historical target has no retained physical destination.")
                records.append(row)
                return
            if current not in qualified_current_cache:
                if len(qualified_current_cache) >= 2048:
                    qualified_current_cache.clear()
                qualified_current_cache[current] = measure_current(ROOT, current)
            now = qualified_current_cache[current]
            if (now["git_blob_sha1"], now["mode"], now["bytes"]) != (
                    entry["blob"], entry["mode"], entry["bytes"]):
                row.update(status="missing-path",
                           detail="The available current target is a different original version.")
                records.append(row)
                return
            row["resolved"] = current
            row["historical_target_identity"] = {
                "source_commit": commit, "source_path": original,
                "source_blob": entry["blob"], "source_mode": entry["mode"],
                "bytes": entry["bytes"]}
            row["retained_current_identity"] = dict(now)
            if fragment:
                body = historical_text(commit, original, entry)
                if re.fullmatch(r"L\d+(?:-L?\d+)?", fragment):
                    numbers = [int(n) for n in re.findall(r"\d+", fragment)]
                    if (min(numbers) < 1 or max(numbers) > len(body.splitlines())
                            or (len(numbers) == 2 and numbers[0] > numbers[1])):
                        row.update(status="missing-line-anchor",
                                   detail="The line anchor is outside the exact original target.")
                elif Path(original).suffix.lower() in {".md", ".markdown", ".html", ".htm", ".txt"}:
                    if fragment not in text_anchors(body, Path(original).suffix.lower()):
                        row.update(status="missing-anchor",
                                   detail="The anchor is absent from the exact original target.")
                else:
                    row.update(status="missing-anchor",
                               detail="The exact historical target has no supported heading anchor.")
            records.append(row)
            return
        row.update(status="unresolved-literal-path" if row["kind"] == "source-path" else "missing-path",
                   detail="No target exists in this exact original commit/path context.")
        records.append(row)

    def resolve_historical(row, candidates, suffix):
        """Resolve an explicitly frozen document in its exact original context.

        This status is provenance, not a working link in the current document.
        Ordinary live documents never receive this fallback.
        """
        if row["source"] not in historical_sources:
            return False
        for candidate in candidates:
            if not candidate.is_relative_to(ROOT):
                continue
            original = candidate.relative_to(ROOT).as_posix()
            if original not in baseline_paths:
                continue
            row.update(status="historical-migration-reference",
                       original_source=historical_sources[row["source"]],
                       snapshot_commit=migration.document["base_commit"], snapshot_path=original,
                       detail="This byte-identical frozen document retains its original reference context. This is historical provenance, not a claim that the old link opens a current path.")
            if original in baseline_files:
                current = migration.resolve(original)
                if ROOT / current not in known_files:
                    row.update(status="missing-path", detail="The historical target has no retained physical destination.")
                    records.append(row)
                    return True
                row["resolved"] = current
                fragment = unquote(suffix)
                if fragment:
                    if original not in historical_text_cache:
                        historical_text_cache[original] = migration.read_before(original).decode("utf-8", errors="replace")
                    body = historical_text_cache[original]
                if fragment and re.fullmatch(r"L\d+(?:-L?\d+)?", fragment):
                    numbers = [int(n) for n in re.findall(r"\d+", fragment)]
                    if min(numbers) < 1 or max(numbers) > len(body.splitlines()):
                        row.update(status="missing-line-anchor", detail="The original source line anchor is out of range.")
                elif fragment and Path(original).suffix.lower() in {".md", ".markdown", ".html", ".htm", ".txt"}:
                    if fragment not in text_anchors(body, Path(original).suffix.lower()):
                        row.update(status="missing-anchor", detail="The fragment does not exist in the original frozen target.")
            records.append(row)
            return True
        return False

    def resolve(source: str, line: int, kind: str, target: str, reference_context=None, *, historical_context=None):
        row = {"source": source, "line": line, "kind": "archived-" + kind if reference_context else kind, "target": target}
        if historical_context is not None:
            if reference_context is not None or historical_context not in qualified_sources.get(source, ()):
                raise ValueError("Reference context is not an exact selected historical origin")
            attach_origin(row, historical_context)
        if reference_context:
            row["reference_context"] = dict(reference_context)
            row["reference_context_scope"] = "current repository navigation only; no source or native acceptance"
        if kind == "git-ref":
            row.update(status="historical-git-ref", detail="This is a recorded branch name, not a path in the current working tree; remote ref retention is not checked here.")
            records.append(row)
            return
        target = unescape(target)
        try:
            parts = urlsplit(target)
        except ValueError as error:
            row.update(status="malformed-url", detail=str(error))
            records.append(row)
            return
        if parts.scheme == "file":
            row.update(status="nonportable-file-uri", detail="A file URI refers to a machine-local path, not portable repository navigation.")
            records.append(row)
            return
        live_repo_path = None
        if parts.netloc.lower() in {"github.com", "www.github.com"}:
            match = re.match(r"^/taco-jpg/p196-algorithm/(?:blob|tree)/(?:main|HEAD)/(.*)$", parts.path)
            if match:
                live_repo_path = match.group(1)
        elif parts.netloc.lower() == "raw.githubusercontent.com":
            match = re.match(r"^/taco-jpg/p196-algorithm/(?:main|HEAD)/(.*)$", parts.path)
            if match:
                live_repo_path = match.group(1)
        if (parts.scheme or target.startswith("//")) and live_repo_path is None:
            row["status"] = "external-unchecked" if parts.scheme in {"http", "https"} or target.startswith("//") else "non-file-uri"
            if row["status"] == "external-unchecked":
                external[target].add(source)
                if target in online_checks:
                    row.update(status="external-recorded", recorded_online_status=online_checks[target]["status"], checked_date=online_checks[target].get("checked_date"))
            records.append(row)
            return
        pathpart = re.sub(r"\\([ !\"#$%&'()*+,\-./:;<=>?@[\]^_`{|}~])", r"\1", unquote(parts.path))
        suffix = parts.fragment
        context_source = (historical_context["source_path"] if historical_context is not None
                          else reference_context["context_document"] if reference_context
                          else historical_sources.get(source, source))
        if live_repo_path is not None:
            candidates = [ROOT / unquote(live_repo_path)]
        elif not pathpart:
            candidates = [ROOT / context_source]
        elif pathpart.startswith("/"):
            candidates = [ROOT / pathpart.lstrip("/")]
        else:
            candidates = [ROOT / Path(context_source).parent / pathpart]
            if kind == "source-path":
                candidates.append(ROOT / pathpart)
                for parent in (ROOT / Path(context_source).parent).parents:
                    if parent == ROOT.parent:
                        break
                    candidates.append(parent / pathpart)
        if kind in {"tex-input", "tex-include", "tex-bibliography", "tex-includegraphics"}:
            extensions = {"tex-input": [".tex"], "tex-include": [".tex"], "tex-bibliography": [".bib"], "tex-includegraphics": [".pdf", ".png", ".jpg", ".eps"]}[kind]
            candidates += [Path(str(p) + extension) for p in candidates[:] for extension in extensions]
        normalized = [Path(os.path.abspath(p)) for p in candidates]
        if reference_context:
            # A context binding cannot authorize traversal or symlink escape.
            if not normalized[0].is_relative_to(ROOT) or not normalized[0].resolve().is_relative_to(ROOT):
                row.update(status="outside-repository", detail="The context-relative path leaves the repository checkout.")
                records.append(row)
                return
            normalized = [p for p in normalized if p.is_relative_to(ROOT) and p.resolve().is_relative_to(ROOT)]
        if all(not path.is_relative_to(ROOT) for path in normalized):
            row.update(status="outside-repository", detail="The path leaves the repository checkout.")
            records.append(row)
            return
        if historical_context is not None and live_repo_path is None:
            resolve_qualified_historical(row, normalized, suffix, historical_context)
            return
        if reference_context is None and historical_context is None and resolve_historical(row, normalized, suffix):
            return
        existing = next((p for p in normalized if p in known_paths and (reference_context is None or p.exists())), None)
        if (existing is None and reference_context is None
                and kind == "source-path" and live_repo_path is None):
            # An old literal citation may name a retained current document.
            # Clickable links and explicit archive contexts retain their existing rules.
            for candidate in normalized:
                if candidate.is_relative_to(ROOT):
                    prior_path = candidate.relative_to(ROOT).as_posix()
                    current = moves.get(prior_path) or relocation_aliases.get(prior_path)
                    if current and ROOT / current in known_files:
                        existing = ROOT / current
                        row["historical_path"] = candidate.relative_to(ROOT).as_posix()
                        break
        if existing is not None:
            try:
                row["resolved"] = existing.relative_to(ROOT).as_posix()
            except ValueError:
                row.update(status="outside-repository", detail="The path leaves the repository checkout.")
                records.append(row)
                return
            if reference_context and suffix and existing not in known_files:
                row.update(status="missing-anchor", detail="A context-relative fragment requires a real target file.")
            elif suffix and re.fullmatch(r"L\d+(?:-L?\d+)?", unquote(suffix)) and existing in known_files:
                if existing not in line_cache:
                    line_cache[existing] = len(existing.read_text(errors="replace").splitlines())
                numbers = [int(n) for n in re.findall(r"\d+", unquote(suffix))]
                row["status"] = "resolved" if min(numbers) >= 1 and max(numbers) <= line_cache[existing] else "missing-line-anchor"
                if reference_context and len(numbers) == 2 and numbers[0] > numbers[1]:
                    row["status"] = "missing-line-anchor"
            elif suffix and existing.suffix.lower() in {".md", ".markdown", ".html", ".htm", ".txt"}:
                if existing not in anchor_cache:
                    body = document_texts.get(existing.relative_to(ROOT).as_posix())
                    anchor_cache[existing] = text_anchors(body, existing.suffix.lower()) if body is not None else anchors(existing)
                if unquote(suffix) not in anchor_cache[existing]:
                    row.update(status="missing-anchor", detail="Destination exists, fragment was not found among headings/HTML IDs.")
                else:
                    row["status"] = "resolved"
            elif reference_context and suffix:
                row.update(status="missing-anchor", detail="The target has no supported heading or line fragment with this name.")
            else:
                row["status"] = "resolved"
        elif reference_context is None and kind == "source-path" and pathpart in archive_members:
            row.update(status="archive-member", resolved=sorted(set(archive_members[pathpart])), detail="Path is relative to an unpacked release, not the repository root.")
        elif reference_context is None and kind == "source-path" and source == migration.resolve("ARCHIVE.md"):
            row.update(status="historical-git-path", detail=f"Historical branch or archived path; see the tag/branch mapping in {migration.resolve('ARCHIVE.md')}. Remote tag existence is not checked here.")
        elif reference_context is None and (
                (key := f"{source}::{target}") in dispositions
                or (key := f"{former.get(source, source)}::{target}") in dispositions):
            disposition = dict(dispositions[key])
            if "resolved_path" in disposition:
                original = disposition["resolved_path"]
                disposition["resolved_path"] = moves.get(original, original)
            if disposition["disposition"] == "historical_output_not_committed":
                row.update(status="documented-unavailable", disposition_id=disposition["id"], detail=disposition["explanation"])
            elif disposition["disposition"] == "conditional_generated_output":
                evidence = disposition.get("supporting_files", [])
                valid = bool(evidence) and all(
                    ROOT / migration.resolve(item["path"]) in known_files
                    and hashlib.sha256((ROOT / migration.resolve(item["path"])).read_bytes()).hexdigest() == item.get("sha256")
                    for item in evidence)
                if valid:
                    row.update(status="conditional-output", disposition_id=disposition["id"],
                               evidence_paths=[migration.resolve(item["path"]) for item in evidence], detail=disposition["explanation"])
                else:
                    row.update(status="missing-path", disposition_id=disposition["id"],
                               detail="The conditional-output disposition requires unchanged, present producer/consumer evidence.")
            elif disposition.get("resolved_path") and ROOT / migration.resolve(disposition["resolved_path"]) in known_paths:
                row.update(status="historical-path-mapped", resolved=migration.resolve(disposition["resolved_path"]), disposition_id=disposition["id"], detail=disposition["explanation"])
            else:
                row.update(status="missing-path", disposition_id=disposition["id"], detail="Recorded disposition does not supply a present local target or an explicit historical-output exception.")
        else:
            row.update(status="unresolved-literal-path" if kind == "source-path" else "missing-path", detail="No matching file/directory in the documented resolution scope.")
        records.append(row)

    for index, source in enumerate(docs):
        if progress and index % 250 == 0:
            print(f"[references] checking {index}/{len(docs)} documents", flush=True)
        contexts = list(qualified_sources.get(source, ()))
        if not contexts:
            contexts = [None]
        elif source in historical_sources and not any(
                origin["source_commit"] == migration.document["base_commit"]
                and origin["source_path"] == historical_sources[source] for origin in contexts):
            contexts.insert(0, None)
        for origin_context in contexts:
            text = document_texts[source]
            extension = Path(source).suffix.lower()
            if extension in {".md", ".markdown"}:
                refs = list(markdown_links(text)) + list(inline_paths(text))
            elif extension == ".txt":
                context = (origin_context["source_path"] if origin_context is not None
                           else historical_sources.get(source, source))
                visible = (OriginalPaths(origin_context["source_commit"]) if origin_context is not None
                           else known_paths | {ROOT / p for p in baseline_paths}
                           if source in historical_sources else known_paths)
                refs = list(plain_text_references(text, context, visible))
            elif extension in {".html", ".htm"}:
                refs = [(line, syntax, target) for line, target, syntax in _html_parser(text).links]
            elif extension == ".tex":
                refs = list(tex_links(text))
                citations = set(re.findall(r"\\bibitem(?:\[[^]]*\])?\{([^}]+)\}", text))
                for _, kind, target in refs:
                    if kind == "tex-bibliography":
                        context = (origin_context["source_path"] if origin_context is not None
                           else historical_sources.get(source, source))
                        relative = posixpath.normpath(str(Path(context).parent / (target if target.endswith(".bib") else target + ".bib")))
                        bib = ROOT / relative
                        if origin_context is not None:
                            entry = (None if relative == ".." or relative.startswith("../")
                                     else historical_git.entry(origin_context["source_commit"], relative))
                            if entry is not None and entry["kind"] == "blob":
                                body = historical_text(origin_context["source_commit"], relative, entry)
                                citations.update(re.findall(r"@\w+\s*\{\s*([^,]+),", body))
                        elif source in historical_sources and relative in baseline_files:
                            body = migration.read_before(relative).decode("utf-8", errors="replace")
                            citations.update(re.findall(r"@\w+\s*\{\s*([^,]+),", body))
                        elif bib.exists():
                            citations.update(re.findall(r"@\w+\s*\{\s*([^,]+),", bib.read_text(errors="replace")))
                labels = set(re.findall(r"\\label\{([^}]+)\}", text))
                for match in re.finditer(r"\\(cite\w*|(?:c|C|eq|auto)?ref)(?:\[[^]]*\])*\{([^}]+)\}", text):
                    names = citations if match.group(1).startswith("cite") else labels
                    for target in match.group(2).split(","):
                        row = {"source": source, "line": text.count("\n", 0, match.start()) + 1, "kind": "tex-citation" if match.group(1).startswith("cite") else "tex-label", "target": target, "status": "resolved" if target in names else "undefined-tex-key"}
                        if origin_context is not None:
                            attach_origin(row, origin_context)
                        records.append(row)
            else:
                refs = []
            if extension in {".tex", ".bib"}:
                existing_refs = {(line, target) for line, _, target in refs}
                refs.extend((line, syntax, target) for line, target, syntax in _bare_url_parser(prose(text, inline=False))
                            if (line, target) not in existing_refs)
            for line, kind, target in refs:
                resolve(source, line, kind, target, historical_context=origin_context)
        for _, target, _ in _bare_url_parser(prose(text, inline=False)):
            external[target].add(source)
        stem = Path(source).stem.lower()
        explicit_snapshot = re.search(r"(?im)^.{0,40}\b(?:snapshot|checkpoint|status\s*20\d\d[-/]\d\d|repository base inspected)\b", text)
        if source == "docs/CURRENT_STATE.md" or re.search(r"checkpoint|^final|^status|^summary|^morning_report|^focus_swarm|^gap_map|^cell_ledger|^open_problems|^decimalstatus", stem) or explicit_snapshot:
            dates = sorted(set(re.findall(r"20\d\d[-/]\d\d[-/]\d\d", text[:5000])))
            labels = sorted(set(re.findall(r"\b(?:LEAN-VERIFIED|PAPER PROOF|COMPUTED|UNDECIDED|UNFORMALIZED|FAILED)\b", text)))
            checkpoints.append({"path": source, "dates_in_header": ", ".join(dates), "labels_in_document": ", ".join(labels), "role": "current-entry" if source in {migration.resolve("OPEN_PROBLEMS.md"), "docs/CURRENT_STATE.md"} else "historical-or-scoped", "note": "Labels are source claims, not fresh validation results."})
    for source in files:
        if source in document_texts:
            continue
        if re.search(r"checkpoint", Path(source).name, re.I):
            checkpoints.append({"path": source, "dates_in_header": "", "labels_in_document": "", "role": "checkpoint-data-or-tool", "note": "Retained evidence/tool; not an all-time certificate."})
    # Release documentation has its own unpacked path root. Validate those links
    # against the unchanged archive members, without extracting duplicate copies
    # into the active project or promoting archived sources to current modules.
    # Individually pinned candidate copies instead use their byte-identical
    # current page for navigation; unlisted members retain their release root.
    archived_text = {(archive, member): body for archive, member, body in archive_documents}
    for archive, member, body in archive_documents:
        source = archive + "!" + member
        reference_context = archive_contexts.get((archive, member))
        available = set(archive_contents[archive])
        for name in list(available):
            available.update(str(parent) for parent in Path(name).parents)
        for line, kind, target in list(markdown_links(body)) + list(inline_paths(body)):
            if reference_context:
                resolve(source, line, kind, target, reference_context=reference_context)
                continue
            if (alias := archive_aliases.get((archive, member, line, kind, target))) is not None:
                records.append({"source": source, "line": line, "kind": "archived-" + kind,
                                "target": target, "status": "archive-resolved",
                                "resolved": archive + "!" + alias["snapshot_member_path"],
                                "reference_context": dict(alias),
                                "reference_context_scope": "same unchanged ZIP snapshot only; no current source or native acceptance"})
                continue
            parts = urlsplit(unescape(target))
            if parts.scheme or target.startswith("//"):
                resolve(source, line, kind, target)
                continue
            pathpart = unquote(parts.path)
            candidates = [posixpath.normpath(posixpath.join(posixpath.dirname(member), pathpart))] if pathpart else [member]
            if kind == "source-path":
                candidates += [posixpath.normpath(posixpath.join(str(parent), pathpart)) for parent in Path(member).parents]
            found = next((name for name in candidates if name in available), None)
            row = {"source": source, "line": line, "kind": "archived-" + kind, "target": target}
            if found is None:
                row.update(status="missing-archive-path", detail="No matching path in the original unpacked release; archive bytes are preserved.")
            elif parts.fragment and (archive, found) in archived_text and unquote(parts.fragment) not in text_anchors(archived_text[archive, found], Path(found).suffix.lower()):
                row.update(status="missing-anchor", detail="Archived destination exists, but its local heading fragment does not.")
            else:
                row.update(status="archive-resolved", resolved=archive + "!" + found)
            records.append(row)
        for _, target, _ in _bare_url_parser(prose(body, inline=False)):
            external[target].add(source)
    counts = dict(sorted(Counter(row["status"] for row in records).items()))
    failures = [row for row in records if row["status"] in {"missing-path", "missing-archive-path", "missing-anchor", "missing-line-anchor", "outside-repository", "undefined-tex-key", "nonportable-file-uri", "malformed-url", "unresolved-literal-path"}]
    return {"schema_version": 1, "scope": "All tracked and nonignored Markdown, TeX, HTML, BibTeX and UTF-8 plain-text (.txt) records, including the research guides and audit report, plus Markdown documents inside retained ZIP releases. Live-main URLs for this repository are checked against the current local tree; immutable Git URLs retain their exact historical identity.", "network_validation": "This command performs no network requests. The GitHub ledger, earlier external_link_checks.json and later direct external_citations.json retain dated observations. Later direct HTTP observations supersede earlier tool-retrieval limitations; an HTML redirect is not certified as a PDF.", "document_count": len(docs), "skipped_prose_files": skipped_prose_files, "plain_text_reference_scope": "Explicit path/URI links and quoted or bare repository-root paths in UTF-8 .txt records; numerical bracket expressions are not hyperlinks. Binary/non-UTF-8 records are listed separately. CSV and other data formats are not parsed as prose.", "document_types": dict(sorted(Counter(Path(p).suffix.lower() for p in docs).items())), "archived_document_count": len(archive_documents), "archived_documents": [archive + "!" + member for archive, member, _ in archive_documents], "reference_count": len(records), "status_counts": counts, "active_failure_count": len(failures), "references": records, "external_urls": [{"url": k, "sources": sorted(v), "status": online_checks.get(k, {}).get("status", "external-unchecked"), "checked_date": online_checks[k].get("checked_date", "") if k in online_checks else ""} for k, v in sorted(external.items())], "checkpoints": sorted(checkpoints, key=lambda row: row["path"])}


def render_tsv(rows: list[dict], fields: list[str]) -> str:
    buffer = io.StringIO()
    writer = csv.DictWriter(buffer, fields, delimiter="\t", lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return buffer.getvalue()


def write_outputs(result: dict):
    migration = load_migration(ROOT)
    def output(name):
        path = ROOT / migration.resolve(str(DATA / name))
        path.parent.mkdir(parents=True, exist_ok=True)
        return path
    output("reference_audit.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    external = [{"url": row["url"], "status": row["status"], "checked_date": row["checked_date"], "sources": "; ".join(row["sources"])} for row in result["external_urls"]]
    output("external_links.tsv").write_text(render_tsv(external, ["url", "status", "checked_date", "sources"]))
    output("checkpoint_inventory.tsv").write_text(render_tsv(result["checkpoints"], ["path", "dates_in_header", "labels_in_document", "role", "note"]))
