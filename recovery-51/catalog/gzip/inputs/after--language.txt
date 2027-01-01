#!/usr/bin/env python3
"""Reject accidental Chinese substitutions in maintained English documentation.

Usage: python3 tools/check_documentation_language.py --check

Scan every tracked Markdown, reStructuredText, AsciiDoc, TeX, HTML and plain-text
document, workflow YAML, and the exact maintained JSON inputs/outputs listed
below. JSON strings are decoded so escaped Unicode cannot bypass the check.
Files ending in .lean.txt are preserved Lean source snapshots, not prose files.
Mathematical Unicode is allowed. This is a focused CJK regression guard, not an
English grammar checker or a proof verifier.

The JSON boundary is path-based: every decoded string in selected metadata is
checked. Arbitrary audit/source maps can contain hash-bound original_content,
original, replacement or content payloads and are not silently reinterpreted as
editable prose. Raw logs and compressed archives also retain their original
bytes. No documentation folder is excluded, and no inline suppressions exist.

Raw Lean registries are proof inputs and remain byte-exact. Their English
presentation uses docs/registry_english.json: an exact original-string SHA-256
binds each replacement of a project title, scope or origin.status. The helper
returns a copy; it cannot change modules, roots, endpoints or verification policy.
The checker validates this effective presentation and rejects unreviewed CJK.

An exact frozen document may be listed in the checked exceptions manifest only
with its SHA-256, a reason and a tracked English companion. Missing, changed,
duplicate or unnecessary exceptions fail; directory/glob exceptions cannot pass.
Embedded historical registry deltas additionally require exact JSON pointers,
original-string hashes and a hash-bound English reading. Only the listed values
are exempted; every other string and every JSON key remains checked.
"""
from __future__ import annotations

import argparse
import copy
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
from typing import Iterable

from registry_fragments import decode_registry, parse_fragment
from catalog_source_payload import SOURCE_PATH, read_source_catalog


ROOT = Path(__file__).resolve().parents[1]
EXCEPTION_MANIFEST = "docs/audit/documentation_language_exceptions.json"
REGISTRY_ENGLISH = "docs/registry_english.json"
VERIFICATION_EVIDENCE = "docs/verification_evidence.json"
EVIDENCE_ENGLISH = "docs/verification_evidence_english.json"
DOCUMENT_SUFFIXES = frozenset({
    ".md", ".markdown", ".mdx", ".rst", ".adoc", ".asciidoc", ".tex",
    ".html", ".htm", ".txt",
})
# These are maintained prose sources and rendered catalog records, rather than
# frozen manifests containing hash-bound original/replacement source payloads.
JSON_DOCUMENTS = frozenset({
    "lean/registry.json",
    "docs/consolidation.json",
    VERIFICATION_EVIDENCE,
    EVIDENCE_ENGLISH,
    "docs/archive_verification_evidence.json",
    "docs/audit/history/archive-verification/preflight-2026-12-23.json",
    "docs/REFERENCE_DISPOSITIONS.json",
    EXCEPTION_MANIFEST,
    REGISTRY_ENGLISH,
})
JSON_DOCUMENT_DIRECTORIES = ("lean/registry.d/", "docs/catalog/")
CJK = re.compile(
    "[\u3007\u3400-\u4dbf\u4e00-\u9fff\uf900-\ufaff"
    "\U00020000-\U0002ffff\U00030000-\U000323af]"
)
JSON_STRING = re.compile(r'"(?:[^"\\]|\\.)*"', re.DOTALL)


@dataclass(frozen=True)
class Finding:
    path: str
    line: int
    problem: str
    excerpt: str = ""

    def format(self) -> str:
        detail = f": {self.excerpt}" if self.excerpt else ""
        return f"{self.path}:{self.line}: {self.problem}{detail}"


def is_document(path: str) -> bool:
    """Keep the language-check boundary explicit and independent of git ignores."""
    if path.lower().endswith(".lean.txt"):
        return False
    suffix = PurePosixPath(path).suffix.lower()
    if suffix in DOCUMENT_SUFFIXES:
        return True
    if path.startswith(".github/workflows/") and suffix in {".yml", ".yaml"}:
        return True
    if path == SOURCE_PATH:
        return True
    return suffix == ".json" and (
        path in JSON_DOCUMENTS or path.startswith(JSON_DOCUMENT_DIRECTORIES)
    )


def tracked_paths(root: Path) -> list[str]:
    result = subprocess.run(
        ["git", "ls-files", "-z"], cwd=root, check=True,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    )
    return sorted(set(filter(None, result.stdout.decode("utf-8").split("\0"))))


def excerpt(text: str) -> str:
    """Show a short diagnostic around the first offending character."""
    match = CJK.search(text)
    start = max(0, match.start() - 70) if match else 0
    sample = text[start:start + 180].replace("\n", "\\n").replace("\r", "\\r").replace("\t", "\\t")
    return ("..." if start else "") + sample + ("..." if start + 180 < len(text) else "")


class _JSONPairs(list):
    """Preserve object order and duplicate keys when locating JSON strings."""


def _json_string_pointers(value: object, pointer: tuple = ()) -> Iterable[tuple | None]:
    if isinstance(value, _JSONPairs):
        for key, child in value:
            yield None  # Object keys can never receive a prose exception.
            yield from _json_string_pointers(child, pointer + (key,))
    elif isinstance(value, list):
        for index, child in enumerate(value):
            yield from _json_string_pointers(child, pointer + (index,))
    elif isinstance(value, str):
        yield pointer


def json_findings(path: str, text: str, allowed: dict[tuple, str] | None = None) -> Iterable[Finding]:
    """Report source line numbers for decoded JSON strings, including keys."""
    try:
        if allowed:
            value = json.loads(text, object_pairs_hook=_JSONPairs)
        else:
            json.loads(text)
    except json.JSONDecodeError as error:
        yield Finding(path, error.lineno, "invalid documentation JSON", error.msg)
        return
    line, previous = 1, 0
    pointers = _json_string_pointers(value) if allowed else None
    for token in JSON_STRING.finditer(text):
        pointer = next(pointers) if pointers is not None else None
        line += text.count("\n", previous, token.start())
        previous = token.start()
        decoded = json.loads(token.group())
        exempt = (allowed and pointer is not None and pointer in allowed
                  and hashlib.sha256(decoded.encode("utf-8")).hexdigest() == allowed[pointer])
        if CJK.search(decoded) and not exempt:
            yield Finding(path, line, "CJK text in English documentation", excerpt(decoded))


def is_registry_path(path: str) -> bool:
    """Only the canonical registry and its normalized subject fragments are registries."""
    if not isinstance(path, str):
        return False
    parsed = PurePosixPath(path)
    if (parsed.is_absolute() or ".." in parsed.parts or parsed.as_posix() != path
            or any(char in path for char in "*?[]")):
        return False
    return path == "lean/registry.json" or (
        parsed.parts[:2] == ("lean", "registry.d") and len(parsed.parts) >= 3
        and ".lake" not in parsed.parts[2:-1] and parsed.suffix == ".json"
    )


def registry_prose_pointer(path: str, pointer: object, fragment_project: str | None = None) -> bool:
    if not isinstance(pointer, list) or not pointer or not all(isinstance(part, str) and part for part in pointer):
        return False
    if path == "lean/registry.json":
        if len(pointer) < 3 or pointer[0] != "projects":
            return False
        field = pointer[2:]
    else:
        if len(pointer) < 2 or pointer[0] != fragment_project:
            return False
        field = pointer[1:]
    return field in (["title"], ["scope"], ["origin", "status"])


def registry_translations(root: Path) -> list[dict]:
    """Validate overlay structure globally; target values are checked on use."""
    path = root / REGISTRY_ENGLISH
    if not path.exists() and not path.is_symlink():
        return []  # Clean temporary fixtures and repositories need no overlay.
    if path.is_symlink():
        raise ValueError(REGISTRY_ENGLISH + ": overlay must not be a symlink")
    try:
        value = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeError, json.JSONDecodeError) as error:
        raise ValueError(f"{REGISTRY_ENGLISH}: cannot read registry presentation: {error}") from error
    if (not isinstance(value, dict) or set(value) != {"schema", "translations"}
            or type(value.get("schema")) is not int or value["schema"] != 1
            or not isinstance(value.get("translations"), list)):
        raise ValueError(REGISTRY_ENGLISH + ": expected schema 1 with only a translations list")
    seen = set()
    for row in value["translations"]:
        if not isinstance(row, dict) or set(row) != {"path", "pointer", "original_sha256", "english"}:
            raise ValueError(REGISTRY_ENGLISH + ": translation requires path, pointer, original_sha256 and english only")
        target = row["path"]
        if not is_registry_path(target):
            raise ValueError(f"{REGISTRY_ENGLISH}: unsafe or unknown registry path: {target!r}")
        source = root / target
        if (not source.is_file() or source.is_symlink()
                or not source.resolve().is_relative_to(root.resolve())):
            raise ValueError(f"{REGISTRY_ENGLISH}: unknown or unsafe registry target: {target}")
        parts = PurePosixPath(target).parts
        if any((root / Path(*parts[:index])).is_symlink() for index in range(1, len(parts))):
            raise ValueError(f"{REGISTRY_ENGLISH}: registry subject directory is a symlink: {target}")
        project = None
        if target != "lean/registry.json":
            try:
                project, _ = parse_fragment(source.read_text(encoding="utf-8"), target)
            except (OSError, UnicodeError, ValueError) as error:
                raise ValueError(f"{REGISTRY_ENGLISH}: invalid registry fragment: {target}: {error}") from error
        if not registry_prose_pointer(target, row["pointer"], project):
            raise ValueError(f"{REGISTRY_ENGLISH}: only project title, scope and origin.status may be translated: {target} {row['pointer']!r}")
        identity = target, tuple(row["pointer"])
        if identity in seen:
            raise ValueError(f"{REGISTRY_ENGLISH}: duplicate registry translation: {target} {row['pointer']!r}")
        seen.add(identity)
        if not isinstance(row["original_sha256"], str) or not re.fullmatch(r"[0-9a-f]{64}", row["original_sha256"]):
            raise ValueError(f"{REGISTRY_ENGLISH}: exact original-string SHA-256 required: {target} {row['pointer']!r}")
        english = row["english"]
        if not isinstance(english, str) or CJK.search(english) or not re.search(r"[A-Za-z]", english):
            raise ValueError(f"{REGISTRY_ENGLISH}: replacement must contain English prose and no CJK: {target} {row['pointer']!r}")
    return value["translations"]


def english_registry_document(root: Path, path: str, parsed_value: object) -> object:
    """Return a deep English presentation copy of one repository-relative registry.

    Overlay structure is validated globally. Every matching pointer must resolve
    to the exact original string, and only title/scope/origin.status may change.
    Missing or stale fields and any CJK left in the presentation raise ValueError.
    Neither parsed_value nor any repository file is modified.
    """
    if not is_registry_path(path):
        raise ValueError(f"Unsafe or unknown registry path: {path!r}")
    if not isinstance(parsed_value, dict):
        raise ValueError("Registry presentation requires a JSON object: " + path)
    if path != "lean/registry.json":
        parse_fragment(json.dumps(parsed_value, ensure_ascii=False), path)
    result = copy.deepcopy(parsed_value)
    for row in registry_translations(root):
        if row["path"] != path:
            continue
        pointer = row["pointer"]
        location = path + "#/" + "/".join(pointer)
        parent = result
        for key in pointer[:-1]:
            if not isinstance(parent, dict) or key not in parent:
                raise ValueError("Unknown registry presentation pointer: " + location)
            parent = parent[key]
        key = pointer[-1]
        if not isinstance(parent, dict) or key not in parent or not isinstance(parent[key], str):
            raise ValueError("Unknown or non-string registry presentation pointer: " + location)
        original = parent[key]
        if hashlib.sha256(original.encode("utf-8")).hexdigest() != row["original_sha256"]:
            raise ValueError("Stale registry presentation SHA-256: " + location)
        if not CJK.search(original):
            raise ValueError("Unnecessary registry translation; original is already free of CJK: " + location)
        parent[key] = row["english"]

    def check_strings(value: object, pointer: tuple[str, ...] = ()) -> None:
        if isinstance(value, dict):
            for key, child in value.items():
                if CJK.search(key):
                    raise ValueError("Untranslated CJK registry key: " + path + "#/" + "/".join(pointer + (key,)))
                check_strings(child, pointer + (key,))
        elif isinstance(value, list):
            for index, child in enumerate(value):
                check_strings(child, pointer + (str(index),))
        elif isinstance(value, str) and CJK.search(value):
            raise ValueError("Untranslated CJK registry presentation: " + path + "#/" + "/".join(pointer))

    check_strings(result)
    return result


def validate_exceptions(root: Path, selected: list[str], findings: list[Finding]) -> tuple[set[str], list[Finding]]:
    """Validate exact frozen bytes and clean companions before suppressing text."""
    errors, allowed = [], set()

    def fail(message: str) -> None:
        errors.append(Finding(EXCEPTION_MANIFEST, 1, "invalid documentation exception", message))

    manifest = root / EXCEPTION_MANIFEST
    if manifest.is_symlink():
        fail("The exceptions manifest must not be a symlink.")
        return allowed, errors
    try:
        document = json.loads(manifest.read_text(encoding="utf-8"))
    except (OSError, UnicodeError, json.JSONDecodeError) as error:
        fail(str(error))
        return allowed, errors
    if (not isinstance(document, dict) or not {"schema", "exceptions"} <= set(document)
            or set(document) - {"schema", "exceptions", "embedded_evidence"}
            or document.get("schema") != 1 or not isinstance(document.get("exceptions"), list)
            or not isinstance(document.get("embedded_evidence", []), list)):
        fail("Expected schema 1 with an exceptions list and an optional embedded_evidence list.")
        return allowed, errors
    rows = document["exceptions"]
    sources = [row.get("path") for row in rows if isinstance(row, dict) and isinstance(row.get("path"), str)]
    for row in rows:
        if not isinstance(row, dict) or set(row) != {"path", "sha256", "english_companion", "reason"}:
            fail("Each exception requires only path, sha256, english_companion and reason.")
            continue
        if not all(isinstance(row[key], str) for key in row):
            fail("Exception values must be strings.")
            continue
        source, companion = row["path"], row["english_companion"]
        if sources.count(source) != 1:
            fail("Duplicate exception: " + source)
            continue
        if not row["reason"].strip() or not re.fullmatch(r"[0-9a-f]{64}", row["sha256"]):
            fail("A nonempty reason and exact lowercase SHA-256 are required: " + source)
            continue
        valid_paths = True
        for name in (source, companion):
            path = PurePosixPath(name)
            if (path.is_absolute() or ".." in path.parts or path.as_posix() != name
                    or any(char in name for char in "*?[]")
                    or path.suffix.lower() not in DOCUMENT_SUFFIXES or name not in selected):
                fail("Expected an exact tracked document path, not a glob or directory: " + name)
                valid_paths = False
        if not valid_paths:
            continue
        if companion in sources or source == companion:
            fail("A companion cannot itself be an excepted document: " + companion)
            continue
        try:
            source_path, companion_path = root / source, root / companion
            if source_path.is_symlink() or companion_path.is_symlink():
                raise ValueError("Frozen sources and companions must not be symlinks.")
            original = source_path.read_bytes()
            if hashlib.sha256(original).hexdigest() != row["sha256"]:
                raise ValueError("Frozen source SHA-256 changed: " + source)
            if not CJK.search(original.decode("utf-8")):
                raise ValueError("Unnecessary exception; original has no CJK text: " + source)
            english = companion_path.read_text(encoding="utf-8")
            if CJK.search(english) or not re.search(r"[A-Za-z]", english):
                raise ValueError("Companion must contain English prose and no CJK text: " + companion)
            if any(finding.path == companion for finding in findings):
                raise ValueError("Companion did not pass the documentation scan: " + companion)
        except (OSError, UnicodeError, ValueError) as error:
            fail(str(error))
            continue
        allowed.add(source)
    return allowed, errors


def _historical_delta_pointer(pointer: object) -> bool:
    """Permit only historical old/current registry input strings, never receipts."""
    if (not isinstance(pointer, list) or len(pointer) < 2
            or pointer[-2] != "post_full_baseline_registry_delta"
            or pointer[-1] not in ("old", "current")):
        return False
    prefix = pointer[:-2]
    return prefix == ["historical_4901_snapshot", "current_source_identity"] or (
        len(prefix) == 3 and prefix[0] in (
            "historical_current_source_bindings", "historical_verified_extensions")
        and type(prefix[1]) is int and prefix[1] >= 0 and prefix[2] == "input_binding")


def _json_pointer(value: object, pointer: list) -> object:
    for key in pointer:
        if isinstance(value, dict) and isinstance(key, str) and key in value:
            value = value[key]
        elif isinstance(value, list) and type(key) is int and 0 <= key < len(value):
            value = value[key]
        else:
            raise ValueError("Unknown or non-string historical evidence pointer: " + repr(pointer))
    return value


def embedded_evidence_exceptions(root: Path, selected: list[str]) -> tuple[dict[str, dict[tuple, str]], list[Finding]]:
    """Validate frozen aggregate bytes, exact field values and English readings."""
    allowed, errors = {}, []
    try:
        manifest = root / EXCEPTION_MANIFEST
        if manifest.is_symlink():
            raise ValueError("The exceptions manifest must not be a symlink.")
        document = json.loads(manifest.read_text(encoding="utf-8"))
        rows = document.get("embedded_evidence", [])
        if not isinstance(rows, list):
            raise ValueError("embedded_evidence must be a list.")
        seen = set()
        for row in rows:
            if (not isinstance(row, dict) or set(row) != {
                    "path", "sha256", "english_companion", "english_sha256", "fields", "reason"}):
                raise ValueError("Embedded evidence requires exact source/companion hashes, fields and a reason.")
            source, companion = row["path"], row["english_companion"]
            if source != VERIFICATION_EVIDENCE or companion != EVIDENCE_ENGLISH:
                raise ValueError("Only the named historical verification aggregate and its English reading may be used.")
            if source in seen:
                raise ValueError("Duplicate embedded evidence source: " + source)
            seen.add(source)
            if not isinstance(row["reason"], str) or not row["reason"].strip():
                raise ValueError("Embedded evidence requires a nonempty reason.")
            values = []
            for name, digest in ((source, row["sha256"]), (companion, row["english_sha256"])):
                target = root / name
                if name not in selected or not target.is_file() or target.is_symlink():
                    raise ValueError("Expected an exact tracked nonsymlink evidence document: " + name)
                raw = target.read_bytes()
                if (not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{64}", digest)
                        or hashlib.sha256(raw).hexdigest() != digest):
                    raise ValueError("Embedded evidence or English companion SHA-256 changed: " + name)
                values.append(json.loads(raw.decode("utf-8")))
            original, english = values
            if (not isinstance(english, dict) or english.get("schema") != 1
                    or english.get("source") != source or english.get("source_sha256") != row["sha256"]):
                raise ValueError("English evidence reading must identify its exact original aggregate.")
            if CJK.search(json.dumps(english, ensure_ascii=False)):
                raise ValueError("English evidence reading contains CJK text.")
            if not isinstance(row["fields"], list) or not row["fields"]:
                raise ValueError("Embedded evidence requires a nonempty exact field list.")
            fields = {}
            for field in row["fields"]:
                if (not isinstance(field, dict) or set(field) != {
                        "pointer", "original_sha256", "english_pointer"}
                        or not _historical_delta_pointer(field["pointer"])):
                    raise ValueError("Only exact historical registry-delta old/current pointers may be excepted.")
                pointer = tuple(field["pointer"])
                if pointer in fields:
                    raise ValueError("Duplicate historical evidence pointer: " + repr(pointer))
                text = _json_pointer(original, field["pointer"])
                if (not isinstance(text, str) or not CJK.search(text)
                        or hashlib.sha256(text.encode("utf-8")).hexdigest() != field["original_sha256"]):
                    raise ValueError("Historical evidence string SHA-256 changed or exception is unnecessary: " + repr(pointer))
                if field["english_pointer"] != ["scope_readings", pointer[-1]]:
                    raise ValueError("English evidence pointer must identify the corresponding old/current scope.")
                reading = _json_pointer(english, field["english_pointer"])
                if not isinstance(reading, str) or not re.search(r"[A-Za-z]", reading):
                    raise ValueError("Historical evidence needs a nonempty English scope reading.")
                fields[pointer] = field["original_sha256"]
            allowed[source] = fields
    except (OSError, UnicodeError, ValueError, AttributeError) as error:
        errors.append(Finding(EXCEPTION_MANIFEST, 1, "invalid embedded evidence exception", str(error)))
        allowed = {}  # Fail closed: no partially validated field can be suppressed.
    return allowed, errors


def check(root: Path, paths: Iterable[str] | None = None) -> tuple[int, list[Finding]]:
    selected = sorted({path for path in (tracked_paths(root) if paths is None else paths)
                       if is_document(path)})
    embedded, findings = embedded_evidence_exceptions(root, selected)
    try:
        rows = registry_translations(root)
        for target in sorted({row["path"] for row in rows} - set(selected)):
            findings.append(Finding(REGISTRY_ENGLISH, 1, "untracked registry presentation target", target))
    except ValueError as error:
        findings.append(Finding(REGISTRY_ENGLISH, 1, "invalid registry presentation", str(error)))
    for name in selected:
        relative = PurePosixPath(name)
        if relative.is_absolute() or ".." in relative.parts:
            findings.append(Finding(name, 1, "unsafe documentation path"))
            continue
        path = root / name
        if path.is_symlink():
            findings.append(Finding(name, 1, "documentation symlink requires explicit review"))
            continue
        try:
            if name == SOURCE_PATH:
                text = read_source_catalog(path).decode("utf-8", errors="strict")
                findings.extend(json_findings(name, text, embedded.get(name)))
                continue
            with path.open(encoding="utf-8") as stream:
                if path.suffix.lower() == ".json":
                    text = stream.read()
                    if is_registry_path(name):
                        try:
                            english_registry_document(root, name, decode_registry(text, name))
                        except (ValueError, UnicodeError) as error:
                            findings.append(Finding(name, 1, "invalid registry presentation", str(error)))
                    else:
                        findings.extend(json_findings(name, text, embedded.get(name)))
                else:
                    for number, line in enumerate(stream, 1):
                        if CJK.search(line):
                            findings.append(Finding(name, number, "CJK text in English documentation", excerpt(line.rstrip("\n"))))
        except (OSError, UnicodeError, ValueError) as error:
            findings.append(Finding(name, 1, "cannot read documentation as UTF-8", str(error)))
    allowed, errors = validate_exceptions(root, selected, findings)
    findings = [finding for finding in findings if not (
        finding.path in allowed and finding.problem == "CJK text in English documentation")]
    return len(selected), findings + errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Check tracked documentation (the default).")
    parser.add_argument("--root", type=Path, default=ROOT, help="Repository root; defaults to this script's repository.")
    args = parser.parse_args(argv)
    try:
        count, findings = check(args.root.resolve())
    except (OSError, UnicodeError, subprocess.CalledProcessError) as error:
        print(f"FAIL: cannot enumerate tracked documentation: {error}")
        return 1
    for finding in findings:
        print(finding.format())
    if findings:
        print(f"FAIL: {len(findings)} findings in {count} tracked documentation and metadata files.")
        return 1
    print(f"PASS: CJK check passed for {count} tracked documentation and metadata files; "
          "declared frozen originals and English companions validated.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
