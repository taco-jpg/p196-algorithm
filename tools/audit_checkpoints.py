#!/usr/bin/env python3
"""Validate retained checkpoint manifest files and resolve frozen-source provenance.

Checks byte counts, file digests and declared result paths without rerunning
scientific searches. Historical absolute paths are mapped only to a retained
same-name file whose digest matches. --verify-generated also runs the existing,
small deterministic three-cell witness checker (it writes no generated files).
"""

from __future__ import annotations

import argparse
import base64
import binascii
from collections import Counter
import csv
import gzip
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import tarfile
import zipfile
import zlib

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "docs/audit"
GENERATED_MANIFEST = "calculation/decimal_frontier/lattice_kinks/three-cell-boolean-classification/manifest.json"
# Exact pre-repair source retained in Git; this is not a compilation receipt.
COMPACT21_RECOVERY_SOURCE = "ac6c154bdc8d5c9a4dafc08ffba9e34579f28476"
STRICT_PACKET_SCHEMAS = {
    "p196-labelled21-query-source-manifest-v1",
    "p196-labelled21-query-assignments-publication-v1",
    "p196-canonical-positive-sample-provenance-publication-v1",
}


def _digest(value, width):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{" + str(width) + "}", value) is not None


def _safe_relative(value):
    return (isinstance(value, str) and bool(value) and "\\" not in value and "\0" not in value
            and not Path(value).is_absolute() and ".." not in Path(value).parts
            and Path(value).as_posix() == value and value != ".")


def _nonnegative_integer(value):
    return isinstance(value, int) and not isinstance(value, bool) and value >= 0



# These immutable deliveries describe earlier outputs. Pin both the manifest
# bytes and the exact retained output source; ordinary manifests still check
# today's files. Historical transport identity never establishes compilation.
HISTORICAL_TRANSPORT_BINDINGS = {
    "reports/research/AAECPrefixThreeReportIntake01/manifest.json": {
        "manifest_sha256": "42b0394efc6424fa440e8c76885e64707b9a4c5fc28f847510632ccc3046c9cb",
        "manifest_git_blob_sha1": "fcfe7691ba6eaf3d7cfe63da6a985a99d9f5f523",
        "output_commit": "2e2c3125be9db7d813c7f10d55c2db8d5907b38f",
        "retained_paths": {
            "docs/audit/preservation_changes.json":
                "docs/audit/history/preservation_changes_12feb351.json",
        },
        "preservation_ledger": {
            "path": "docs/audit/preservation_changes.json",
            "sha256": "dc7afcb64402dfd6c63608be52cd084f54cd440c070ddee9a057b9fe0de9c76d",
            "git_blob_sha1": "12feb351ec1c4d869b6039fb001d85411dc5c83a",
            "bytes": 176348,
        },
    },
    "docs/audit/history/reference_closure_430_manifest.json": {
        "manifest_sha256": "0f63e86ab8672739a392f3557762142d770e14a8adc930940f69d6b5fa833501",
        "manifest_git_blob_sha1": "d55c792fcd71b33bd28554cf39aeb197c7aa0afd",
        "output_commit": "ea713112f7766907e748751b1c599da42edd0c15",
        "retained_paths": {
            "docs/audit/external_citations.json": "docs/audit/history/reference_citations_430.json"
        }
    },
    "docs/audit/ebec_proof_delivery_manifest.json": {
        "manifest_sha256": "908a001cfd476c35e4c5d2ad1cf09c51c252611adc5cabb7679d53011f294d48",
        "manifest_git_blob_sha1": "26495363d337bc84e1e2440fbe29481d5f6905a5",
        "output_commit": "39e7ef50f24e0034472ea72c41fae81991c9eba7",
        "retained_paths": {},
    },
    "docs/audit/history/reference_closure_399_manifest.json": {
        "manifest_sha256": "288fdbc5ee0deda81a8875bdbc94534d416c0157bbac7593c2a2720f987c5376",
        "manifest_git_blob_sha1": "6f860737736e9d4180f068f0b27f8e3783870630",
        "output_commit": "39e7ef50f24e0034472ea72c41fae81991c9eba7",
        "retained_paths": {
            "docs/audit/external_citations.json": "docs/audit/history/reference_citations_399.json",
        },
    },
}


# These prose files gained current-status navigation after their immutable
# checkpoint manifests. Only their exact original Git bytes may satisfy those
# older documentation entries; every mathematical/data entry still checks the
# current retained payload. This is provenance, never compilation evidence.
HISTORICAL_CHECKPOINT_DOCUMENTS = {
    "research/checkpoints/f86-spatial-three-charge-20261224/source_manifest.json": {
        "manifest_sha256": "d680b0264dced378b2b7146430d44f816d38e298f6c68fd407dd9f7f96621932",
        "manifest_git_blob_sha1": "9efad97d63ad5887979b054463e93c0feefa0c05",
        "source_commit": "8f7276c5772cedfd5fdc7e7c0b9b9198bd08eaa7",
        "documents": {
            "README.md": {
                "sha256": "8bb504dcf3faaf0b9870202ab5dd3eb5b0888b86e53e26058140c69d1432b2da",
                "git_blob_sha1": "afebede62f1c2f233e2efc7380aee7aa61ef9ddf",
                "bytes": 797
            },
            "DERIVATION.md": {
                "sha256": "e1709bbaf609acce015dbf376a321bc3b16718bddfbb92e979e2b9c2680c75b1",
                "git_blob_sha1": "1df89ab1d965d43149aa2f281c51988005781b78",
                "bytes": 1635
            }
        }
    },
    "research/checkpoints/f86-spatial-three-left-charge-20261224/source_manifest.json": {
        "manifest_sha256": "a4361009c1869cd5e0295241811c5fe743c663c379c9d3b4c8bf1480bf165e1c",
        "manifest_git_blob_sha1": "83e06de3a8b5cd2b4eba3ccea48833b5375729de",
        "source_commit": "8f7276c5772cedfd5fdc7e7c0b9b9198bd08eaa7",
        "documents": {
            "README.md": {
                "sha256": "7a38efe897b5193456ce65bf708cd800dc8bb2b04a685d3364cbd47e6ee83065",
                "git_blob_sha1": "fa644cd9283b1fa4a6cad6fb28f0a27e1a1ca452",
                "bytes": 781
            },
            "DERIVATION.md": {
                "sha256": "1b0163c4756fc0409a90931de6cb29fc6b7979913bf843292c9b018763d96786",
                "git_blob_sha1": "5b555cb145df78128b586bceff283b526a895369",
                "bytes": 1345
            }
        }
    },
    "research/checkpoints/f86-spatial-three-right-root-eight-20261224/source_manifest.json": {
        "manifest_sha256": "1478728bc20bb942fefe14c100d16693e64eff2b3b5bc65278369202063dec0a",
        "manifest_git_blob_sha1": "5759c6b83ccef48134852b1b9e1d0b38424574dd",
        "source_commit": "9ff57c54751da220f1d2b1bac9e7774ccca7d0e6",
        "documents": {
            "README.md": {
                "sha256": "aa0d401eba624330a88e40e73a3923cec37c29b2ccab0086742ee5efedb2f2b5",
                "git_blob_sha1": "4c1e51557e9dc1b1c955a4bea56a760b920e0807",
                "bytes": 773
            },
            "GLUING_CHECK.md": {
                "sha256": "fabb8af921034930769703bae2c9e741b0429d29e7cade4a5f9be11e1ad1d41e",
                "git_blob_sha1": "7cbe3f8e27b51eb27b113c7ced8d6c4d4efb2e1f",
                "bytes": 928
            }
        }
    },
    "research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/MANIFEST.json": {
        "manifest_sha256": "bf19512992ed9ddc077c837b4165b80c2709c966e942a303729451347cefcf55",
        "manifest_git_blob_sha1": "c0686d583f2c3116f4e42def012df21a80491f83",
        "source_commit": "f53d96cfc8711d27bf2c3088667bcd0af26a66ed",
        "documents": {
            "README.md": {
                "sha256": "ecb093a0bb9a76d9105254049843f514a43a29435e9b9351b15bb440a6d7663f",
                "git_blob_sha1": "cdea0d2989cd4a80a6b23ce6fa9017a73f8faaf1",
                "bytes": 1018
            }
        }
    },
    "research/checkpoints/f86-spatial-three-right24-interface-20261224/source_manifest.json": {
        "manifest_sha256": "6e36157a6d13703a77e09ab165efb39a18e8e5c11e89d2aba751c74d8db5dd45",
        "manifest_git_blob_sha1": "7e9416734139ba5462bbf65eb2e29bca9cd6baed",
        "source_commit": "e879d8e8ca113534f8f0ad56649d1719d42c3b74",
        "documents": {
            "README.md": {
                "sha256": "943b45c7f90d4d0a89c21038c65fa86d66d7de96a9adc93c1bdf95dab0b66ec4",
                "git_blob_sha1": "3402e68237990027c49518c09acbf89ec3e2563f",
                "bytes": 713
            }
        }
    }
}


class DocumentationTranslationProvenance:
    """Bind English reading copies to exact old prose, never proof acceptance."""

    PATH = "docs/audit/documentation_translation_provenance.json"
    MAX_ARCHIVE_BYTES = 32 * 1024 ** 2
    MAX_EXPANDED_BYTES = 128 * 1024 ** 2
    MAX_DOCUMENT_BYTES = 16 * 1024 ** 2
    MAX_DOCUMENTS = 8192
    DOCUMENT_ROLES = frozenset({"file", "source", "transported-file",
                               "retained-checkpoint-file", "additive-compatibility-map",
                               "historical-checkpoint-document"})

    def __init__(self, root):
        self.root = Path(root).resolve()
        self.documents, self.originals = {}, {}
        self.report = {"path": self.PATH, "status": "absent",
                       "compiler_acceptance_claimed": False,
                       "canonical_acceptance_claimed": False}
        try:
            if not self._path(self.PATH).exists():
                return
            value = json.loads(self._read(self.PATH), object_pairs_hook=self._unique_object)
            self._need(isinstance(value, dict) and type(value.get("schema_version")) is int
                       and value["schema_version"] == 1 and _digest(value.get("source_commit"), 40),
                       "Invalid documentation translation provenance schema or source commit")
            archive, documents = value.get("archive"), value.get("documents")
            self._need(isinstance(archive, dict) and _safe_relative(archive.get("path"))
                       and archive["path"].startswith("docs/audit/")
                       and archive["path"].endswith((".tar.gz", ".tgz"))
                       and _digest(archive.get("sha256"), 64)
                       and _nonnegative_integer(archive.get("bytes"))
                       and 0 < archive["bytes"] <= self.MAX_ARCHIVE_BYTES,
                       "Invalid documentation archive identity")
            self._need(isinstance(documents, dict) and 0 < len(documents) <= self.MAX_DOCUMENTS,
                       "Empty or oversized documentation provenance map")
            for name, document in documents.items():
                self._need(_safe_relative(name) and name.endswith(".md")
                           and isinstance(document, dict) and document.get("archive_member") == name
                           and _safe_relative(document.get("current_path", name))
                           and document.get("current_path", name).endswith(".md"),
                           "Unsafe or non-Markdown documentation identity")
                original, current, manifests = (document.get(key) for key in ("original", "current", "manifests"))
                self._need(self._identity(original, git_blob=True) and self._identity(current)
                           and original["sha256"] != current["sha256"]
                           and isinstance(manifests, dict)
                           and all(_safe_relative(path) and path.endswith(".json")
                                   and isinstance(pin, dict) and _digest(pin.get("sha256"), 64)
                                   and _digest(pin.get("git_blob_sha1"), 40)
                                   for path, pin in manifests.items()),
                           "Malformed original/current document or manifest identity: " + name)
            packed = self._read(archive["path"], self.MAX_ARCHIVE_BYTES)
            self._need(len(packed) == archive["bytes"]
                       and hashlib.sha256(packed).hexdigest() == archive["sha256"],
                       "Documentation archive identity differs")
            originals, expanded = {}, 0
            with tarfile.open(fileobj=io.BytesIO(packed), mode="r:gz") as retained:
                for member in retained:
                    self._need(len(originals) < self.MAX_DOCUMENTS and _safe_relative(member.name)
                               and member.name in documents and member.name not in originals
                               and member.isfile() and not member.issparse()
                               and 0 <= member.size <= self.MAX_DOCUMENT_BYTES,
                               "Unsafe, duplicate, unexpected or oversized documentation archive member")
                    expanded += member.size
                    self._need(expanded <= self.MAX_EXPANDED_BYTES,
                               "Expanded documentation archive exceeds its audit bound")
                    stream = retained.extractfile(member)
                    self._need(stream is not None, "Documentation archive member cannot be read")
                    with stream:
                        raw = stream.read(member.size + 1)
                    self._need(len(raw) == member.size
                               and self._matches(raw, documents[member.name]["original"], git_blob=True),
                               "Original documentation identity differs: " + member.name)
                    originals[member.name] = raw
            self._need(set(originals) == set(documents), "Documentation archive omits a declared original")
            manifests_seen = {}
            current_documents = {}
            for name, document in documents.items():
                current_name = document.get("current_path", name)
                self._need(current_name not in current_documents, "Duplicate current documentation path")
                self._need(self._matches(self._read(current_name, self.MAX_DOCUMENT_BYTES), document["current"]),
                           "English documentation identity differs: " + name)
                current_documents[current_name] = document
                for manifest, pin in document["manifests"].items():
                    self._need(manifest not in manifests_seen or manifests_seen[manifest] == pin,
                               "Conflicting documentation manifest bindings: " + manifest)
                    if manifest not in manifests_seen:
                        self._need(self._manifest_matches(manifest, pin),
                                   "Original documentation manifest identity differs: " + manifest)
                        manifests_seen[manifest] = pin
            self.documents, self.originals = current_documents, originals
            self.archive, self.source_commit = archive, value["source_commit"]
            self.report.update(status="verified-archive-provenance", archived_document_count=len(documents),
                               bound_manifest_count=len(manifests_seen), archive_path=archive["path"],
                               archive_sha256=archive["sha256"], recorded_source_commit=self.source_commit)
        except (OSError, ValueError, TypeError, KeyError, UnicodeError, tarfile.TarError,
                EOFError, zlib.error) as error:
            self.report.update(status="failed", error=str(error))

    @staticmethod
    def _need(condition, message):
        if not condition:
            raise ValueError(message)

    @staticmethod
    def _unique_object(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError("Duplicate documentation provenance key: " + key)
            result[key] = value
        return result

    @classmethod
    def _identity(cls, value, *, git_blob=False):
        return (isinstance(value, dict) and _digest(value.get("sha256"), 64)
                and _nonnegative_integer(value.get("bytes"))
                and value["bytes"] <= cls.MAX_DOCUMENT_BYTES
                and (not git_blob or _digest(value.get("git_blob_sha1"), 40)))

    @staticmethod
    def _matches(raw, pin, *, git_blob=False):
        return (len(raw) == pin["bytes"] and hashlib.sha256(raw).hexdigest() == pin["sha256"]
                and (not git_blob or hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
                     == pin["git_blob_sha1"]))

    def _path(self, name):
        self._need(_safe_relative(name), "Unsafe documentation provenance path")
        path = self.root / name
        self._need(path.resolve().is_relative_to(self.root)
                   and not any((self.root / parent).is_symlink()
                               for parent in [Path(name), *Path(name).parents]),
                   "Symlinked or escaping documentation provenance path: " + name)
        return path

    def _read(self, name, limit=16 * 1024 ** 2):
        path = self._path(name)
        self._need(path.is_file() and path.stat().st_size <= limit,
                   "Missing or oversized documentation provenance file: " + name)
        with path.open("rb") as handle:
            raw = handle.read(limit + 1)
        self._need(len(raw) <= limit, "Documentation provenance read exceeds its audit bound")
        return raw

    def _manifest_matches(self, name, pin):
        raw = self._read(name)
        return (hashlib.sha256(raw).hexdigest() == pin["sha256"]
                and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
                == pin["git_blob_sha1"])

    def historical_bytes(self, row, path, raw):
        """Record exact old Markdown identity without relabeling current bytes."""
        if (self.report["status"] != "verified-archive-provenance"
                or row.get("role") not in self.DOCUMENT_ROLES
                or row.get("status") not in {"digest-mismatch", "size-mismatch"}
                or not _digest(row.get("expected_sha256"), 64)):
            return None
        try:
            candidate = Path(path)
            relative = candidate.resolve().relative_to(self.root).as_posix()
            document = self.documents.get(relative)
            self._need(document is not None and relative.endswith(".md")
                       and self._path(relative) == candidate.resolve()
                       and not any(parent.is_symlink() for parent in [candidate, *candidate.parents]),
                       "Unbound or symlinked documentation target")
            self._need(self._matches(raw, document["current"])
                       and self._read(relative, self.MAX_DOCUMENT_BYTES) == raw,
                       "English documentation changed after provenance validation")
            manifest = row["manifest"]
            self._need(manifest in document["manifests"]
                       and self._manifest_matches(manifest, document["manifests"][manifest]),
                       "Unbound or changed original documentation manifest")
            original = document["original"]
            self._need(row["expected_sha256"] == original["sha256"]
                       and ("expected_bytes" not in row or
                            (type(row["expected_bytes"]) is int and row["expected_bytes"] == original["bytes"]))
                       and ("expected_git_blob_sha1" not in row
                            or row["expected_git_blob_sha1"] == original["git_blob_sha1"]),
                       "Declared documentation identity does not match the archived original")
        except (OSError, ValueError, KeyError, TypeError):
            return None
        row.update(status="verified-historical-documentation", resolved_path=relative,
                   provenance_path=self.PATH, recorded_source_commit=self.source_commit,
                   archive_path=self.archive["path"], archive_sha256=self.archive["sha256"],
                   archive_member=document["archive_member"], snapshot_sha256=original["sha256"],
                   snapshot_bytes=original["bytes"], snapshot_git_blob_sha1=original["git_blob_sha1"],
                   compiler_acceptance_claimed=False, canonical_acceptance_claimed=False,
                   detail="Exact retained original Markdown satisfies this unchanged manifest; the English reading copy has a separately bound current identity. This is documentation provenance only.")
        return self.originals[document["archive_member"]]


def inspect_historical_checkpoint_documents(name, value, check):
    """Keep immutable checkpoint prose hashes alongside corrected current docs."""
    binding = HISTORICAL_CHECKPOINT_DOCUMENTS.get(name)
    if binding is None:
        return None
    raw = (ROOT / name).read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    files = value.get("files") if isinstance(value, dict) else None
    documents = binding.get("documents")
    valid = (hashlib.sha256(raw).hexdigest() == binding.get("manifest_sha256")
             and blob == binding.get("manifest_git_blob_sha1")
             and json.loads(raw) == value
             and _digest(binding.get("source_commit"), 40)
             and isinstance(files, dict) and bool(files)
             and all(_safe_relative(path) and isinstance(row, dict)
                     and _digest(row.get("sha256"), 64)
                     and _nonnegative_integer(row.get("bytes"))
                     for path, row in files.items())
             and isinstance(documents, dict) and bool(documents)
             and set(documents) <= set(files)
             and all(_safe_relative(path) and path.endswith(".md")
                     and isinstance(row, dict)
                     and _digest(row.get("git_blob_sha1"), 40)
                     and row.get("sha256") == files[path]["sha256"]
                     and type(row.get("bytes")) is int
                     and row["bytes"] == files[path]["bytes"]
                     for path, row in documents.items()))
    if not valid:
        return {"path": name, "schema": "pinned historical checkpoint documentation",
                "status": "needs-schema-review",
                "errors": ["Pinned manifest or explicit document identities differ"],
                "compiler_acceptance_claimed": False}
    for path, row in files.items():
        document = documents.get(path)
        check(name, path, row["sha256"], row["bytes"],
              snapshot=binding["source_commit"] if document else None,
              expected_git_blob=document["git_blob_sha1"] if document else None,
              role="historical-checkpoint-document" if document else "file")
    return {"path": name, "schema": "pinned historical checkpoint documentation and current payloads",
            "status": "inspected", "historical_document_count": len(documents),
            "compiler_acceptance_claimed": False}


def inspect_pinned_historical_transport(name, value, records, check=None):
    """Validate every original output against an explicit immutable source."""
    binding = HISTORICAL_TRANSPORT_BINDINGS.get(name)
    if binding is None:
        return None
    errors = []
    raw = (ROOT / name).read_bytes()
    raw_blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    if (hashlib.sha256(raw).hexdigest() != binding["manifest_sha256"]
            or raw_blob != binding["manifest_git_blob_sha1"]
            or json.loads(raw) != value):
        errors.append("Pinned historical transport manifest identity differs")
    declared, current_files = None, None
    ledger = binding.get("preservation_ledger")
    if ledger is not None:
        # This exact delivery pinned an earlier maintenance-ledger output.
        # Its retained copy supplies that historical identity, while every
        # other packet entry continues to check the current source/data bytes.
        files = value.get("files") if isinstance(value, dict) else None
        publication = value.get("publication_files") if isinstance(value, dict) else None
        history = value.get("preservation_ledger") if isinstance(value, dict) else None
        target = "docs/audit/preservation_changes.json"
        valid_ledger = (
            name == "reports/research/AAECPrefixThreeReportIntake01/manifest.json"
            and isinstance(value, dict) and value.get("schema") == "p196.prefix3_reports.no_ref_input.v1"
            and isinstance(ledger, dict) and ledger.get("path") == target
            and isinstance(files, dict) and bool(files)
            and all(isinstance(path, str) and isinstance(pin, dict)
                    and _digest(pin.get("sha256"), 64) and _nonnegative_integer(pin.get("bytes"))
                    for path, pin in files.items())
            and files.get(target) == {"sha256": ledger.get("sha256"), "bytes": ledger.get("bytes")}
            and isinstance(publication, dict) and publication.get(target) == {
                "sha256": ledger.get("sha256"), "bytes": ledger.get("bytes"),
                "git_blob": ledger.get("git_blob_sha1")}
            and _nonnegative_integer(publication[target].get("bytes"))
            and isinstance(history, dict) and history.get("path") == target
            and history.get("new_sha256") == ledger.get("sha256")
            and history.get("new_git_blob") == ledger.get("git_blob_sha1")
            and binding.get("retained_paths") == {
                target: "docs/audit/history/preservation_changes_12feb351.json"}
            and callable(check)
        )
        if valid_ledger:
            declared, current_files = [dict(ledger)], files
        else:
            errors.append("The exact historical preservation-ledger bindings are missing or inconsistent")
    elif isinstance(value, dict) and value.get("schema") == 1:
        if isinstance(value.get("files"), dict):
            declared = [dict(row, path=path) for path, row in value["files"].items()
                        if isinstance(row, dict)]
            if len(declared) != len(value["files"]):
                declared = None
        elif isinstance(value.get("entries"), list):
            declared = value["entries"]
    valid = (isinstance(declared, list) and bool(declared)
             and all(isinstance(row, dict) and _safe_relative(row.get("path"))
                     and _digest(row.get("sha256"), 64)
                     and _digest(row.get("git_blob_sha1"), 40)
                     and _nonnegative_integer(row.get("bytes"))
                     and ("blob" not in row or row["blob"] == row["git_blob_sha1"])
                     for row in declared)
             and len({row["path"] for row in declared}) == len(declared))
    retained = binding.get("retained_paths")
    if (not valid or not _digest(binding.get("output_commit"), 40)
            or not isinstance(retained, dict)
            or (valid and not set(retained) <= {row["path"] for row in declared})
            or any(not _safe_relative(path) or not _safe_relative(target)
                   for path, target in (retained.items() if isinstance(retained, dict) else []))):
        errors.append("Malformed pinned historical transport output identities")
    if errors:
        return {"path": name, "schema": "exact pinned historical transport",
                "status": "needs-schema-review", "errors": errors,
                "current_tree_identity_claimed": False, "compiler_acceptance_claimed": False}
    for target, pin in (current_files or {}).items():
        if target == ledger["path"]:
            # The current ledger has its own preservation gate; keep its
            # presence distinct from the historical delivery checked below.
            check(name, target, role="current-preservation-ledger")
        else:
            check(name, target, pin["sha256"], pin["bytes"])
    for item in declared:
        target = item["path"]
        row = {
            "manifest": name, "declared_path": target,
            "role": "historical-preservation-ledger" if ledger is not None else "historical-transport-output",
            "expected_sha256": item["sha256"], "expected_git_blob_sha1": item["git_blob_sha1"],
            "expected_bytes": item["bytes"], "resolved_path": "",
            "current_tree_identity_claimed": False, "compiler_acceptance_claimed": False,
        }
        body = None
        if target in retained:
            source = ROOT / retained[target]
            row["resolved_path"] = retained[target]
            regular = source.is_file() and not source.is_symlink()
            if ledger is not None:
                regular = (regular and source.resolve().is_relative_to(ROOT.resolve())
                           and not any((ROOT / parent).is_symlink()
                                       for parent in Path(retained[target]).parents))
            if regular:
                body = source.read_bytes()
            else:
                row.update(status="missing", detail="The exact named historical copy is unavailable.")
            accepted_status = "verified-historical-map"
        else:
            row.update(snapshot_commit=binding["output_commit"], snapshot_path=target)
            saved = subprocess.run(
                ["git", "show", binding["output_commit"] + ":" + target],
                cwd=ROOT, capture_output=True)
            if saved.returncode == 0:
                body = saved.stdout
            else:
                row.update(status="missing", detail=(
                    "The exact pinned historical output commit/path is unavailable; "
                    "fetch that revision before checking this historical delivery."))
            accepted_status = "verified-historical-git"
        if body is not None:
            row.update(bytes=len(body), actual_sha256=hashlib.sha256(body).hexdigest(),
                       actual_git_blob_sha1=hashlib.sha1(
                           b"blob " + str(len(body)).encode() + b"\0" + body).hexdigest())
            if (row["actual_sha256"] != item["sha256"]
                    or row["actual_git_blob_sha1"] != item["git_blob_sha1"]):
                row.update(status="digest-mismatch", detail="Historical output digest differs from the original delivery.")
            elif len(body) != item["bytes"]:
                row.update(status="size-mismatch", detail="Historical output byte count differs from the original delivery.")
            else:
                row.update(status=accepted_status, detail=(
                    "Exact original delivery bytes are retained; this historical transport check "
                    "does not assert today's output identity or compiler acceptance."))
        records.append(row)
    return {
        "path": name, "schema": ("exact pinned historical preservation ledger and current packet files"
                                   if ledger is not None else "exact pinned historical transport"),
        "status": "inspected-historical", "original_rows_checked": len(declared),
        "output_commit": binding["output_commit"], "retained_paths": retained,
        "current_packet_rows_checked": len(current_files or {}),
        "current_tree_identity_claimed": False, "compiler_acceptance_claimed": False,
    }


def inspect_historical_lean_manifest(name, value):
    """Check a historical schema and receipt without asserting today's identity."""
    if not (name.startswith("docs/audit/history/") and name.endswith("_lean_input_manifest.json")):
        return None
    errors = []
    value = value if isinstance(value, dict) else {}
    identities = value.get("input_git_blob_sha1")
    valid_map = (isinstance(identities, dict) and bool(identities)
                 and all(_safe_relative(path) and path.startswith("lean/")
                         and ".lake" not in Path(path).parts
                         and (path.endswith((".lean", ".json", ".toml"))
                              or Path(path).name == "lean-toolchain")
                         and _digest(digest, 40) for path, digest in identities.items()))
    if not valid_map:
        errors.append("Invalid historical mathematical input map")
    elif (not _nonnegative_integer(value.get("input_count")) or value.get("input_count") != len(identities)
          or value.get("inputs_fingerprint_sha256") != hashlib.sha256(
              json.dumps(identities, sort_keys=True, separators=(",", ":")).encode()).hexdigest()):
        errors.append("Historical mathematical input count or fingerprint differs")
    receipt_name = name.removesuffix("_lean_input_manifest.json") + "_lean_ci_verification.json"
    try:
        receipt = json.loads((ROOT / receipt_name).read_text())
    except (OSError, ValueError):
        receipt = {}
    receipt = receipt if isinstance(receipt, dict) else {}
    if not (receipt.get("schema") == value.get("schema") == 1
            and _digest(value.get("verified_ci_commit"), 40)
            and _digest(value.get("baseline_commit"), 40)
            and _digest(value.get("baseline_lean_git_tree"), 40)
            and value.get("verified_ci_commit") == receipt.get("audited_commit")
            and value.get("baseline_commit") == receipt.get("organization_baseline_commit")
            and value.get("verified_ci_run") == receipt.get("ci", {}).get("run_id")
            and value.get("baseline_lean_git_tree") == receipt.get("identity", {}).get("lean_tree_at_organization_baseline")):
        errors.append("Historical receipt/source binding is absent or inconsistent")
    if valid_map and receipt.get("counts", {}).get("active_lean_modules") != sum(
            p.startswith("lean/P196/") and p.endswith(".lean") for p in identities):
        errors.append("Historical receipt module count differs from the retained map")
    return {"path": name, "schema": "retained historical Lean input identities",
            "status": "needs-schema-review" if errors else "parsed-historical",
            "input_count": len(identities) if isinstance(identities, dict) else 0,
            "historical_receipt": receipt_name, "errors": errors,
            "note": "Checks the retained map fingerprint and original receipt correspondence. "
                    "It does not compare historical inputs with today's source or assert current compilation."}


# Original nested collector identities retain explicit local/external scope.
ARCHIVE17_TRANSPORT_PATH = "docs/audit/collected/archive_continuation_51571092675/accepted-17-transport-manifest.json"
ARCHIVE17_TRANSPORT_SHA256 = "c9cbe1856b37844c0786bae15585e62dffb62417582d9fa42f727fec2295bf12"
ARCHIVE17_TRANSPORT_GIT_BLOB = "d85034ab12fdfd6d0ff5a655c82158ed72a90d27"
ARCHIVE17_HISTORY_PATH = "docs/audit/history/historical_archive_ci_f022_20261224.tar.gz"
ARCHIVE17_HISTORY_SHA256 = "4af8275aad2bf8cf5f3bc924c71e32a03f3b60fadf3f541a4b418734245a0179"
ARCHIVE17_STATUS_PATH = "docs/audit/archive_parallel_continuation.json"
ARCHIVE17_ACCEPTED10_PATH = "docs/audit/history/archive_parallel_continuation_accepted10_20261224.json"


def _transport_identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def archive17_status_bindings(ten, seventeen):
    """Bind the old status to its exact retained copy and the new active status."""
    def rows(value):
        entries = value.get("entries", [])
        if not isinstance(entries, list) or not entries or any(not isinstance(x, dict) for x in entries):
            raise ValueError("Archive transition entries are malformed")
        paths = [x.get("path") for x in entries]
        if any(not _safe_relative(x) for x in paths) or len(set(paths)) != len(paths):
            raise ValueError("Archive transition paths are unsafe or duplicated")
        return {x["path"]: x for x in entries}
    old, new = rows(ten), rows(seventeen)
    if ARCHIVE17_STATUS_PATH not in old or not {ARCHIVE17_STATUS_PATH, ARCHIVE17_ACCEPTED10_PATH} <= set(new):
        raise ValueError("Archive transition omits old status, retained history, or current status")
    previous, retained, current = old[ARCHIVE17_STATUS_PATH], new[ARCHIVE17_ACCEPTED10_PATH], new[ARCHIVE17_STATUS_PATH]
    for item in (previous, retained, current):
        if not (_digest(item.get("sha256"), 64) and _digest(item.get("git_blob_sha1"), 40)
                and _nonnegative_integer(item.get("bytes"))):
            raise ValueError("Archive transition identity is malformed")
    fields = ("sha256", "git_blob_sha1", "bytes")
    if any(previous[k] != retained[k] for k in fields):
        raise ValueError("Retained accepted10 status differs from its original transport row")
    guard = seventeen.get("status_update_guard", {})
    if (seventeen.get("mode") != "additive-evidence-and-guarded-status-update"
            or guard.get("path") != ARCHIVE17_STATUS_PATH
            or guard.get("expected_before_sha256") != previous["sha256"]
            or guard.get("expected_before_git_blob_sha1") != previous["git_blob_sha1"]):
        raise ValueError("Archive17 status-update guard differs from accepted10")
    if all(current[k] == previous[k] for k in fields):
        raise ValueError("Archive17 current status was not advanced")
    return {"previous": previous, "retained": retained, "current": current}


def inspect_archive17_transport(name, value, inventory, records):
    if name != ARCHIVE17_TRANSPORT_PATH:
        return None
    errors, external = [], []
    raw = (ROOT / name).read_bytes()
    manifest_id = _transport_identity(raw)
    if (manifest_id["sha256"] != ARCHIVE17_TRANSPORT_SHA256
            or manifest_id["git_blob_sha1"] != ARCHIVE17_TRANSPORT_GIT_BLOB):
        return {"path": name, "schema": "pinned archive17 transport",
                "status": "needs-schema-review", "errors": ["Original collector manifest bytes changed"],
                "verification_claimed": False}

    def require(condition, message):
        if not condition:
            raise ValueError(message)

    def valid_identity(item):
        return (isinstance(item, dict) and _nonnegative_integer(item.get("bytes"))
                and _digest(item.get("sha256"), 64) and _digest(item.get("git_blob_sha1"), 40))

    def identity_key(item):
        require(valid_identity(item), "Malformed transported identity")
        return item["sha256"], item["git_blob_sha1"], item["bytes"]

    def record_bytes(item, label, body, location):
        observed = _transport_identity(body)
        ok = all(observed[k] == item[k] for k in ("sha256", "git_blob_sha1", "bytes"))
        records.append({"manifest": name, "declared_path": label, "role": "archive-transport-byte-identity",
                        "resolved_path": location, "expected_sha256": item["sha256"],
                        "expected_git_blob_sha1": item["git_blob_sha1"], "expected_bytes": item["bytes"],
                        "actual_sha256": observed["sha256"], "actual_git_blob_sha1": observed["git_blob_sha1"],
                        "bytes": observed["bytes"], "status": "verified-archive-transport" if ok else "digest-mismatch"})
        require(ok, "Transported bytes differ: " + label)
        return body

    def local(item, label, path):
        identity_key(item)
        require(_safe_relative(path), "Unsafe transported path: " + str(path))
        p = ROOT / path
        require(p.is_file() and not p.is_symlink(), "Missing transported file: " + path)
        return record_bytes(item, label, p.read_bytes(), path)

    def external_identity(item, label, artifact=None):
        identity_key(item)
        if artifact is not None:
            require(item["sha256"] == artifact.get("sha256") and item["bytes"] == artifact.get("bytes"),
                    "External diagnostic blob differs from original artifact metadata: " + label)
        external.append({"declared_identity": dict(item), "role": label,
                         "git_blob_url": "https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/" + item["git_blob_sha1"],
                         "payload_bytes_rehashed_here": False, "verification_claimed": False})

    def artifact(item, label):
        require(isinstance(item, dict) and _nonnegative_integer(item.get("id")) and item["id"] > 0
                and _nonnegative_integer(item.get("run")) and item["run"] > 0
                and _digest(item.get("head"), 40) and _digest(item.get("sha256"), 64)
                and _nonnegative_integer(item.get("bytes")) and item["bytes"] > 0
                and isinstance(item.get("name"), str), "Malformed original artifact: " + label)

    def decoded(body, label):
        result = json.loads(body)
        require(isinstance(result, dict), "Expected JSON object: " + label)
        return result

    try:
        require(isinstance(value, dict) and value.get("schema") == 1
                and value.get("source_contract_commit") == "f0226331937874c910faa84d6bf48c4f426e94a3"
                and value.get("full_archive_accepted") is False and value.get("proofs_launched") is False,
                "Transport scope or full-archive claim differs")
        accepted, additive = value["accepted_packages"], value["additive_packages"]
        require(isinstance(accepted, list) and accepted == sorted(set(accepted))
                and all(re.fullmatch(r"K[78]C[0-9]{3}", p) for p in accepted)
                and isinstance(additive, dict) and set(additive) <= set(accepted)
                and len(accepted) - len(additive) == value["frozen_publication_accepted_count"],
                "Accepted/additive package partition differs")
        canonical = value["canonical_package_files"]
        core = {"archive-preparation.json", "receipt.json", "verification.json", "verification.log"}
        require(isinstance(canonical, dict) and set(canonical) == set(accepted)
                and all(isinstance(x, dict) and set(x) == core for x in canonical.values()),
                "Canonical package identity set differs")
        desired = {identity_key(meta) for group in canonical.values() for meta in group.values()}
        by_identity = {}
        for path in inventory:
            if not path.startswith("docs/audit/collected/") or Path(path).name not in core:
                continue
            p = ROOT / path
            if p.is_file() and not p.is_symlink():
                body = p.read_bytes()
                key = identity_key(_transport_identity(body))
                if key in desired:
                    by_identity.setdefault(key, (body, path))
        history_raw = (ROOT / ARCHIVE17_HISTORY_PATH).read_bytes()
        require(hashlib.sha256(history_raw).hexdigest() == ARCHIVE17_HISTORY_SHA256,
                "Frozen original archive evidence container changed")
        with tarfile.open(fileobj=io.BytesIO(history_raw), mode="r:gz") as package:
            for member in package.getmembers():
                if not member.isfile() or Path(member.name).name not in core:
                    continue
                stream = package.extractfile(member)
                require(stream is not None, "Unreadable historical evidence member")
                body = stream.read()
                key = identity_key(_transport_identity(body))
                if key in desired:
                    by_identity.setdefault(key, (body, ARCHIVE17_HISTORY_PATH + "!" + member.name))

        base = str(Path(name).parent)
        aggregate = decoded(local(value["aggregate_validation"], "aggregate",
                                  base + "/accepted-17-aggregate.json"), "aggregate")
        selection = decoded(local(value["receipt_selection"], "receipt-selection",
                                  base + "/accepted-17-receipt-selection.json"), "receipt-selection")
        validation = decoded((ROOT / (base + "/accepted-17-validation.json")).read_bytes(), "validation")
        require(aggregate.get("status") == "failed" and aggregate.get("verified_packages") == accepted
                and aggregate.get("verified_archive_modules") == value["verified_archive_modules"]
                and aggregate.get("verified_final_theorems") == value["verified_final_theorems"],
                "Partial aggregate scope differs")
        require(validation.get("full_archive_acceptance") is False
                and validation.get("proofs_rerun_by_this_review") is False
                and validation.get("accepted_packages") == accepted
                and validation.get("expected_incomplete_errors") == aggregate.get("errors")
                and validation.get("receipt_validation_errors") == []
                and validation.get("collector_manifest_git_blob_sha1") == manifest_id["git_blob_sha1"],
                "Collector validation differs from original partial aggregate")
        selected, candidates = selection.get("selected_receipts", {}), selection.get("retained_candidates", [])
        require(selection.get("source_contract_commit") == value["source_contract_commit"]
                and selection.get("canonical_aggregate_return_code") == 1
                and selection.get("complete_acceptance_requires_unchanged_aggregate_pass") is True
                and selection.get("original_history_edited") is False
                and set(selected) == set(accepted) and len(candidates) == len(accepted),
                "Original receipt selection scope differs")
        fingerprints = aggregate["package_input_fingerprints"]
        for p in accepted:
            matches = [x for x in candidates if x.get("package") == p and x.get("selected") is True]
            require(len(matches) == 1 and matches[0].get("path") == selected[p]
                    and matches[0].get("receipt_sha256") == canonical[p]["receipt.json"]["sha256"]
                    and matches[0].get("input_fingerprint") == fingerprints[p],
                    "Selected package identity differs: " + p)
            bodies = {}
            for leaf, meta in canonical[p].items():
                key = identity_key(meta)
                require(key in by_identity, "Canonical original bytes are unavailable: " + p + "/" + leaf)
                body, location = by_identity[key]
                bodies[leaf] = record_bytes(meta, p + "/" + leaf, body, location)
            receipt = decoded(bodies["receipt.json"], p)
            require(receipt.get("selected_packages") == [p] and receipt.get("input_fingerprint") == fingerprints[p]
                    and receipt.get("status") == "passed" and receipt.get("return_code") == 0
                    and receipt.get("completion_marker_found") is True
                    and receipt.get("validation_errors") == []
                    and receipt.get("verification_report_sha256") == canonical[p]["verification.json"]["sha256"]
                    and receipt.get("verification_log_sha256") == canonical[p]["verification.log"]["sha256"],
                    "Retained package receipt differs: " + p)

        for p, item in additive.items():
            folder = "docs/audit/collected/archive_" + p + "_serial_51571092675"
            sidecar = decoded((ROOT / (folder + "/validation.json")).read_bytes(), p + " sidecar")
            require(sidecar.get("package") == p and sidecar.get("input_fingerprint") == fingerprints[p]
                    and sidecar.get("complete_archive_acceptance") is False
                    and sidecar.get("compiler_invoked_by_this_review") is False
                    and sidecar.get("collector_manifest_git_blob_sha1") == manifest_id["git_blob_sha1"],
                    "Package sidecar scope differs: " + p)
            for kind in ("canonical", "diagnostic", "progress"):
                expected = item[kind + "_artifact"]
                artifact(expected, p + "/" + kind)
                require(sidecar.get(kind + "_artifact") == expected, "Sidecar artifact differs: " + p + "/" + kind)
            require(item.get("source_input_fingerprint") == fingerprints[p]
                    and item.get("progress_payload_independently_downloaded") is False
                    and sidecar.get("progress_payload_independently_downloaded") is False,
                    "External progress scope differs: " + p)
            for key, subdir in (("canonical_files", "canonical"), ("diagnostic_summary_files", "diagnostics")):
                require(isinstance(item.get(key), dict) and bool(item[key]), "Missing local file map: " + p)
                for leaf, meta in item[key].items():
                    require(_safe_relative(leaf) and "/" not in leaf, "Unsafe archive filename")
                    local(meta, p + "/" + subdir + "/" + leaf, folder + "/" + subdir + "/" + leaf)
            require(all(item["canonical_files"].get(leaf) == canonical[p][leaf] for leaf in core),
                    "Additive canonical files differ from selected receipts: " + p)
            external_identity(item["independent_full_diagnostic_artifact"], p + "/full-diagnostics",
                              item["diagnostic_artifact"])

        failure = value["failed_K8C004"]
        require(failure.get("status") == "failed; no acceptance inferred" and "K8C004" not in accepted,
                "Original K8C004 failure was promoted")
        artifact(failure["artifact"], "failed K8C004")
        for leaf, meta in failure["files"].items():
            require(_safe_relative(leaf) and "/" not in leaf, "Unsafe failed-attempt member")
            local(meta, "failed K8C004/" + leaf, "docs/audit/collected/archive_K8C004_original_51531667591/canonical/" + leaf)
        original = failure["original_branch_source"]
        identity_key(original)
        require(_safe_relative(original.get("member")), "Unsafe original archive source member")
        with zipfile.ZipFile(ROOT / "calculation/math_v7.zip") as package:
            record_bytes(original, "original K8C004 source", package.read(original["member"]),
                         "calculation/math_v7.zip!" + original["member"])
        artifact(value["aggregate_artifact"], "aggregate artifact")
        external_identity(value["source_selection"], "original source selection")
        external_identity(value["source_observed_jobs"], "original observed jobs")
        prior = value["preserved_prior_queue_action"]
        require(prior.get("original_monitor_later_failed_closed") is True, "Original queue failure was erased")
        artifact(prior["artifact"], "prior queue action")
        for leaf, meta in prior["files"].items():
            require(_safe_relative(leaf) and "/" not in leaf, "Unsafe remote queue filename")
            external_identity(meta, "prior queue action/" + leaf)
    except (KeyError, TypeError, ValueError, OSError, tarfile.TarError, zipfile.BadZipFile) as error:
        errors.append(str(error))
    return {"path": name, "schema": "pinned archive17 local bytes and explicit external transport identities",
            "status": "needs-schema-review" if errors else "inspected-archive-transport", "errors": errors,
            "external_identity_records": external, "verification_claimed": False,
            "remote_payloads_rehashed_here": False,
            "note": "Local and retained-TAR bytes are checked. External Git/artifact identities remain explicitly external; original canonical package acceptance and incomplete whole-archive aggregate retain their scopes."}


def inspect_transport_manifest(name, value, inventory, check):
    """Check transport entries as exact files, including old mutable status."""
    if not (isinstance(value, dict) and isinstance(value.get("entries"), list)):
        return None
    declared = value["entries"]
    valid = (bool(declared) and value.get("schema") == 1
             and all(isinstance(row, dict) and _safe_relative(row.get("path"))
                     and _digest(row.get("sha256"), 64)
                     and _digest(row.get("git_blob_sha1"), 40)
                     and _nonnegative_integer(row.get("bytes")) for row in declared)
             and len({row["path"] for row in declared}) == len(declared))
    if not valid:
        return {"path": name, "schema": "transport file identities",
                "status": "needs-schema-review", "errors": ["Malformed or duplicate transport entries"]}
    for row in declared:
        target = row["path"]
        retained = None
        guard = value.get("status_update_guard", {})
        # Only this explicit historical status-update contract can resolve
        # its mutable status target through an exact retained history copy.
        if (value.get("mode") == "additive-evidence-and-guarded-status-update"
                and isinstance(guard, dict)
                and guard.get("path") == target == "docs/audit/archive_parallel_continuation.json"):
            current = ROOT / target
            raw = current.read_bytes() if current.is_file() else b""
            if len(raw) != row["bytes"] or hashlib.sha256(raw).hexdigest() != row["sha256"]:
                for candidate in inventory:
                    if not (candidate.startswith("docs/audit/history/archive_parallel_continuation_")
                            and candidate.endswith(".json")):
                        continue
                    saved = (ROOT / candidate).read_bytes()
                    blob = hashlib.sha1(b"blob " + str(len(saved)).encode() + b"\0" + saved).hexdigest()
                    if (len(saved) == row["bytes"] and hashlib.sha256(saved).hexdigest() == row["sha256"]
                            and blob == row["git_blob_sha1"]):
                        retained = candidate
                        break
        check(name, retained or target, row["sha256"], row["bytes"],
              historical=target if retained else None, role="transported-file",
              expected_git_blob=row["git_blob_sha1"])
    return {"path": name, "schema": "transport byte lengths, SHA-256 and Git blob identities",
            "status": "inspected", "note": "Transport integrity only; no compiler acceptance implied."}


def inspect_progress_manifest(name, value):
    """Validate retained progress metadata without treating it as proof acceptance."""
    if not (isinstance(value, dict) and value.get("role") ==
            "partial-build-progress; not a theorem or verification receipt"):
        return None
    errors = []
    binding, entries, payload, provenance = (value.get(key) for key in
                                             ("binding", "cache_files", "payload", "provenance"))
    if not (value.get("schema") == 1 and isinstance(binding, dict)
            and all(_digest(binding.get(key), 64) for key in
                    ("archive_sha256", "canonical_runner_sha256", "input_fingerprint",
                     "preparation_sha256", "staged_registry_sha256"))
            and binding.get("source_contract_commit") == "f0226331937874c910faa84d6bf48c4f426e94a3"
            and isinstance(binding.get("toolchain"), str)
            and isinstance(binding.get("selected_packages"), list)
            and len(binding["selected_packages"]) == 1
            and re.fullmatch(r"K[78]C[0-9]{3}", str(binding["selected_packages"][0]))
            and isinstance(entries, list) and bool(entries)
            and all(isinstance(row, dict) and _safe_relative(row.get("path"))
                    and _digest(row.get("sha256"), 64) and _nonnegative_integer(row.get("bytes"))
                    and _nonnegative_integer(row.get("mtime_ns"))
                    and _nonnegative_integer(row.get("mode")) and row["mode"] <= 0o777
                    for row in entries)
            and len({row["path"] for row in entries}) == len(entries)
            and _nonnegative_integer(value.get("uncompressed_bytes"))
            and value.get("uncompressed_bytes") == sum(row["bytes"] for row in entries)
            and isinstance(payload, dict) and payload.get("path") == "lake-progress.tar.gz"
            and _digest(payload.get("sha256"), 64) and _nonnegative_integer(payload.get("bytes"))
            and isinstance(provenance, dict)
            and provenance.get("source_kind") == "current-canonical-attempt"
            and provenance.get("progress_bundle_claims_acceptance") is False):
        return {"path": name, "schema": "source-bound partial build progress",
                "status": "needs-schema-review", "errors": ["Malformed progress metadata"],
                "verification_claimed": False}
    folder = (ROOT / name).parent

    def read_object(path):
        try:
            obj = json.loads(path.read_text())
            return obj if isinstance(obj, dict) else {}
        except (OSError, ValueError):
            return {}

    prep_path = folder / "archive-preparation.json"
    prep = read_object(prep_path)
    prep_raw = prep_path.read_bytes() if prep_path.is_file() else b""
    if not (hashlib.sha256(prep_raw).hexdigest() == binding["preparation_sha256"]
            and prep.get("archive_sha256") == binding["archive_sha256"]
            and prep.get("archive_runner_sha256") == binding["canonical_runner_sha256"]
            and prep.get("input_fingerprint") == binding["input_fingerprint"]
            and prep.get("selected_packages") == binding["selected_packages"]
            and prep.get("toolchain") == binding["toolchain"]
            and prep.get("staged_configuration_sha256", {}).get("lean/registry.json") == binding["staged_registry_sha256"]):
        errors.append("Progress preparation binding differs")
    origin, capture, attempt = (provenance.get(key, {}) for key in ("origin", "capture", "canonical_attempt"))
    if not (isinstance(origin, dict) and isinstance(capture, dict) and isinstance(attempt, dict)
            and _nonnegative_integer(capture.get("run_id")) and capture["run_id"] > 0
            and _nonnegative_integer(capture.get("run_attempt")) and capture["run_attempt"] > 0
            and _digest(capture.get("head_sha"), 40)
            and capture.get("repository") == "taco-jpg/p196-algorithm"
            and isinstance(capture.get("ref"), str)
            and origin.get("run_id") == capture["run_id"]
            and origin.get("head_sha") == capture["head_sha"]
            and origin.get("cache_ref") == capture["ref"]
            and origin.get("cache_key") ==
                f"archive-v1-{binding['selected_packages'][0]}-{binding['input_fingerprint']}-"
                f"{capture['run_id']}-{capture['run_attempt']}-diagnostic"):
        errors.append("Progress origin/capture binding differs")
    receipt_path = folder / "origin-attempt-receipt.json"
    if not receipt_path.exists():
        receipt_path = folder / "receipt.json"
    receipt = read_object(receipt_path)
    receipt_raw = receipt_path.read_bytes() if receipt_path.is_file() else b""
    if not (isinstance(attempt, dict)
            and hashlib.sha256(receipt_raw).hexdigest() == attempt.get("receipt_sha256")
            and receipt.get("input_fingerprint") == binding["input_fingerprint"]
            and receipt.get("selected_packages") == binding["selected_packages"]
            and receipt.get("archive_sha256") == binding["archive_sha256"]
            and receipt.get("status") == attempt.get("status")
            and receipt.get("return_code") == attempt.get("return_code")
            and receipt.get("verification_report_sha256") == attempt.get("verification_report_sha256")):
        errors.append("Original attempt receipt binding differs")
    preservation_path = folder / "progress-preservation.json"
    if preservation_path.is_file():
        preservation = read_object(preservation_path)
        transport = preservation.get("transport_result", {})
        if preservation.get("verification_claimed") is not False:
            errors.append("Progress preservation claims verification")
    else:
        preservation_path = folder.parent / "transport-validation.json"
        transport = read_object(preservation_path)
    manifest_digest = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
    if preservation_path.name == "progress-preservation.json" and preservation.get("manifest_sha256", manifest_digest) != manifest_digest:
        errors.append("Progress preservation manifest digest differs")
    if not (isinstance(transport, dict) and transport.get("binding") == binding
            and transport.get("manifest_sha256") == manifest_digest
            and transport.get("cache_files") == len(entries)
            and transport.get("uncompressed_bytes") == value["uncompressed_bytes"]
            and transport.get("compiler_invoked") is False
            and transport.get("verification_claimed") is False
            and transport.get("status") in {"partial-progress-preserved", "partial-progress-restored"}
            and ("payload_sha256" not in transport or transport["payload_sha256"] == payload["sha256"])):
        errors.append("Progress transport summary differs")
    external_reference = None
    for parent in folder.parents:
        if not parent.is_relative_to(ROOT):
            break
        retained = read_object(parent / "validation.json")
        transport_record = retained.get("transports", {}).get("progress", {})
        progress_record = retained.get("progress_transport", {})
        if (isinstance(transport_record, dict) and isinstance(progress_record, dict)
                and transport_record.get("source_run") == capture.get("run_id")
                and transport_record.get("source_head") == capture.get("head_sha")
                and progress_record.get("manifest_sha256") == manifest_digest
                and progress_record.get("binding") == binding
                and _nonnegative_integer(transport_record.get("id")) and transport_record["id"] > 0
                and _digest(transport_record.get("sha256"), 64)):
            external_reference = {"record": (parent / "validation.json").relative_to(ROOT).as_posix(),
                                  "artifact_id": transport_record["id"], "artifact_sha256": transport_record["sha256"]}
            break
    if external_reference is None:
        status_path = ROOT / "docs/audit/archive_parallel_continuation.json"
        status = read_object(status_path)
        accepted = status.get("continuation_attempts", {}).get(str(capture.get("run_id")), {}).get("accepted_packages", {}).get(binding["selected_packages"][0], {})
        if (isinstance(accepted, dict) and accepted.get("input_fingerprint") == binding["input_fingerprint"]
                and accepted.get("progress_manifest_sha256") == manifest_digest
                and _nonnegative_integer(accepted.get("progress_artifact_id")) and accepted["progress_artifact_id"] > 0
                and _digest(accepted.get("progress_artifact_sha256"), 64)):
            external_reference = {"record": status_path.relative_to(ROOT).as_posix(),
                                  "artifact_id": accepted["progress_artifact_id"],
                                  "artifact_sha256": accepted["progress_artifact_sha256"]}
    if external_reference is not None:
        external_reference["url"] = "https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/" + str(external_reference["artifact_id"])
    payload_path = folder / payload["path"]
    payload_checked = payload_path.is_file()
    if not payload_checked and external_reference is None:
        errors.append("External progress payload has no matching retained artifact reference")
    if payload_checked:
        raw = payload_path.read_bytes()
        if len(raw) != payload["bytes"] or hashlib.sha256(raw).hexdigest() != payload["sha256"]:
            errors.append("Retained progress payload bytes differ")
    return {"path": name, "schema": "source-bound partial build progress",
            "status": "needs-schema-review" if errors else "inspected-progress-metadata",
            "errors": errors, "cache_file_count": len(entries),
            "preparation": prep_path.relative_to(ROOT).as_posix(),
            "origin_receipt": receipt_path.relative_to(ROOT).as_posix(),
            "transport_summary": preservation_path.relative_to(ROOT).as_posix(),
            "payload_sha256": payload["sha256"], "payload_bytes_checked": payload_checked,
            "external_payload_reference": external_reference,
            "payload_scope": "retained payload bytes" if payload_checked else
                "external progress payload; only retained metadata checked here",
            "cache_file_payloads_rehashed": False, "verification_claimed": False,
            "note": "Progress cannot establish theorem acceptance; the unchanged archive verifier owns that gate."}


def inspect_positive_sample_manifest(name, value, check):
    if not (isinstance(value, dict) and value.get("schema") ==
            "p196-canonical-positive-sample-provenance-publication-v1"):
        return None
    folder = ROOT / Path(name).parent
    def packet(filename):
        path = folder / filename
        try:
            result = json.loads(path.read_text()) if path.is_file() else {}
        except (OSError, ValueError):
            return {}
        return result if isinstance(result, dict) else {}
    project = "Actual196PositiveSampleProvenance"
    entries = value.get("modules", [])
    dependencies = value.get("canonical_dependencies", [])
    gate = packet("verification.json")
    recovery = packet("recovery/source_recovery.json")
    originals = recovery.get("recovered_sources", [])
    repairs = value.get("proof_repairs", [])
    def identity(entry):
        return (isinstance(entry, dict) and isinstance(entry.get("module"), str)
                and re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", entry["module"])
                and entry.get("path") == "lean/" + entry["module"].replace(".", "/") + ".lean"
                and isinstance(entry.get("source_sha256"), str)
                and re.fullmatch(r"[0-9a-f]{64}", entry["source_sha256"])
                and isinstance(entry.get("git_blob"), str)
                and re.fullmatch(r"[0-9a-f]{40}", entry["git_blob"])
                and type(entry.get("bytes")) is int and entry["bytes"] >= 0)
    valid = (value.get("project") == project
             and isinstance(entries, list) and bool(entries)
             and isinstance(dependencies, list) and bool(dependencies)
             and value.get("source_count") == len(entries)
             and value.get("canonical_dependency_count") == len(dependencies)
             and all(identity(e) and isinstance(e.get("imports"), list)
                     and all(isinstance(m, str) and m.startswith("P196.") for m in e["imports"])
                     and isinstance(e.get("printed_endpoints"), list) and bool(e["printed_endpoints"])
                     and all(isinstance(p, str) and p for p in e["printed_endpoints"]) for e in entries)
             and all(identity(e) for e in dependencies)
             and value.get("registry_path") == "lean/registry.d/" + project + ".json"
             and isinstance(value.get("registry_sha256"), str)
             and re.fullmatch(r"[0-9a-f]{64}", value["registry_sha256"])
             and isinstance(value.get("registry_git_blob"), str)
             and re.fullmatch(r"[0-9a-f]{40}", value["registry_git_blob"])
             and isinstance(value.get("canonical_base"), str)
             and re.fullmatch(r"[0-9a-f]{40}", value["canonical_base"])
             and gate.get("status") == "passed"
             and all(gate.get("phases", {}).get(p, {}).get("status") == "passed"
                     for p in ("rules", "build", "kernel_replay", "axioms"))
             and isinstance(gate.get("source_commit"), str)
             and re.fullmatch(r"[0-9a-f]{40}", gate["source_commit"])
             and recovery.get("schema") == "p196-positive-five-offline-recovery-v1"
             and isinstance(originals, list) and len(originals) == len(entries)
             and all(isinstance(e, dict) and isinstance(e.get("module"), str)
                     and isinstance(e.get("source_sha256"), str)
                     and re.fullmatch(r"[0-9a-f]{64}", e["source_sha256"])
                     and isinstance(e.get("git_blob"), str)
                     and re.fullmatch(r"[0-9a-f]{40}", e["git_blob"])
                     and type(e.get("bytes")) is int and e["bytes"] >= 0 for e in originals)
             and isinstance(repairs, list)
             and all(isinstance(e, dict) and isinstance(e.get("module"), str) for e in repairs))
    if valid:
        owned = {e["module"] for e in entries}
        pinned = {e["module"] for e in dependencies}
        endpoints = {p: e["module"] for e in entries for p in e["printed_endpoints"]}
        registry_path = ROOT / value["registry_path"]
        registry = json.loads(registry_path.read_text()).get(project, {}) if registry_path.is_file() else {}
        audit = gate.get("endpoint_audits", {}).get(project, {})
        observed = audit.get("observed_axioms", {})
        historical = {e["module"]: e for e in originals}
        by_repair = {e["module"]: e for e in repairs}
        valid = (len(owned) == len(entries) and len(pinned) == len(dependencies)
                 and not owned & pinned
                 and pinned == {m for e in entries for m in e["imports"]} - owned
                 and len(endpoints) == sum(len(e["printed_endpoints"]) for e in entries)
                 and value.get("audited_endpoint_count") == len(endpoints)
                 and set(observed) == set(endpoints) == set(audit.get("requested", []))
                 and all(isinstance(a, list) and set(a) <= {"propext", "Classical.choice", "Quot.sound"}
                         for a in observed.values())
                 and set(gate.get("requested_build_modules", [])) >= owned
                 and set(registry.get("modules", [])) == owned
                 and registry.get("endpoint_modules") == endpoints
                 and len(registry.get("endpoints", [])) == len(endpoints)
                 and set(registry.get("endpoints", [])) == set(endpoints)
                 and set(historical) == owned and len(by_repair) == len(repairs)
                 and set(by_repair) <= owned
                 and all(gate.get("source_modules_sha256", {}).get(e["module"]) == e["source_sha256"]
                         for e in entries + dependencies))
        for entry in entries:
            old = historical[entry["module"]]
            repair = by_repair.get(entry["module"])
            if repair:
                valid = (valid and repair.get("before_sha256") == old.get("source_sha256")
                         and repair.get("before_git_blob") == old.get("git_blob")
                         and repair.get("after_sha256") == entry["source_sha256"]
                         and repair.get("after_git_blob") == entry["git_blob"]
                         and all(repair.get(k) is True for k in ("public_statements_unchanged",
                             "imports_unchanged", "literal_data_unchanged", "endpoint_names_unchanged")))
            else:
                valid = (valid and all(old.get(k) == entry[k]
                                      for k in ("source_sha256", "git_blob", "bytes")))
    if valid:
        for entry in entries + dependencies:
            check(name, entry["path"], entry["source_sha256"], entry["bytes"],
                  snapshot=gate["source_commit"], expected_git_blob=entry["git_blob"],
                  role="canonical-positive-source" if entry["module"] in owned else "canonical-dependency-comparison")
        check(name, value["registry_path"], value.get("registry_sha256"),
              expected_git_blob=value.get("registry_git_blob"), role="recorded-registry")
        retained = {
            "P196.FoldedDFAMonitor.ActualPositiveSamples.Soundness":
                "attempts/run51569160592/Soundness.original.txt",
            "P196.FoldedDFAMonitor.ActualPositiveSamples.Collection":
                "attempts/attempt_0003/Collection.before.lean.txt",
        }
        for module, repair in by_repair.items():
            old = historical[module]
            target = retained.get(module)
            if target is None:
                valid = False
                continue
            check(name, target, old.get("source_sha256"), old.get("bytes"),
                  historical="lean/" + module.replace(".", "/") + ".lean",
                  expected_git_blob=old.get("git_blob"), role="retained-pre-repair-source")
        generator = recovery.get("original_generator", {})
        digest = generator.get("sha256")
        valid = (valid and isinstance(digest, str) and bool(re.fullmatch(r"[0-9a-f]{64}", digest))
                 and value.get("recovery", {}).get("original_generator_sha256") == digest
                 and recovery.get("canonical_base") == value.get("canonical_base")
                 and all(e.get("verified_at_commit") == value.get("canonical_base") for e in dependencies))
        if valid:
            check(name, "recovery/build_checkpoint_sources.py", digest, generator.get("bytes"),
                  role="retained-original-generator")
    return {"path": name,
            "schema": "positive-sample canonical sources, endpoint ownership, direct dependencies and pre-repair identities",
            "status": "inspected" if valid else "needs-schema-review",
            "errors": [] if valid else ["Positive sample source, dependency, registry, endpoint or retained repair history differs"]}


def inspect_serotine4_uncompiled_sources(name, value, check):
    """Bind the explicitly uncompiled fourth-projection text snapshots."""
    if name != "research/checkpoints/serotine4-stationary-fourth-projection/SOURCE_MANIFEST.json":
        return None
    prefix = "P196.UniformSixRelaxationProbe."
    expected = {prefix + suffix for suffix in (
        "StationaryFourthScalar", "StationaryFourthProjection", "StationaryFourthStream")}
    modules = value.get("modules") if isinstance(value, dict) else None
    valid = (isinstance(value, dict)
             and set(value) == {"status", "modules", "prior_compiler_runs", "prior_replay_runs",
                                "p196", "original_relation", "accepted_dependency_receipt_commit", "issue_comment"}
             and value.get("status") == "SOURCE_COMPLETE_UNCOMPILED"
             and value.get("p196") == "UNRESOLVED"
             and type(value.get("prior_compiler_runs")) is int and value["prior_compiler_runs"] == 0
             and type(value.get("prior_replay_runs")) is int and value["prior_replay_runs"] == 0
             and value.get("original_relation") == "N76UniformLeftTemporal.FourTailStep H false"
             and _digest(value.get("accepted_dependency_receipt_commit"), 40)
             and type(value.get("issue_comment")) is int and value["issue_comment"] > 0
             and isinstance(modules, dict) and set(modules) == expected
             and all(isinstance(row, dict) and set(row) == {"path", "source_sha256", "bytes"}
                     and row.get("path") == module.rsplit(".", 1)[1] + ".lean.txt"
                     and _safe_relative(row["path"]) and _digest(row.get("source_sha256"), 64)
                     and type(row.get("bytes")) is int and row["bytes"] > 0
                     for module, row in modules.items()))
    if valid:
        for row in modules.values():
            check(name, row["path"], row["source_sha256"], row["bytes"], role="archived-uncompiled-source")
    return {"path": name, "schema": "uncompiled fourth-projection source snapshots",
            "status": "inspected" if valid else "needs-schema-review",
            "errors": [] if valid else ["Malformed source identities or changed uncompiled scope"],
            "compiler_acceptance_claimed": False, "canonical_acceptance_claimed": False}


def inspect_serotine4_object_archive(name, value, check, records):
    """Check retained source, encoded transport and decoded object identities."""
    if name != "research/checkpoints/serotine4-stationary-pathlift/publication/objects/manifest.json":
        return None
    expected = {"StationaryTripleCycle", "StationaryTripleProjection",
                "StationaryTriplePathLift", "StationaryTripleFiniteLift"}
    new_modules = {"StationaryTriplePathLift", "StationaryTripleFiniteLift"}
    fields = {"module", "source_path", "source_sha256", "object_path", "object_sha256",
              "object_bytes", "encoding_sha256", "encoding_bytes", "new_result"}
    valid = (isinstance(value, dict) and set(value) == expected
             and all(isinstance(row, dict) and set(row) == fields
                     and row.get("module") == "P196.UniformSixRelaxationProbe." + short
                     and row.get("source_path") == "sources/" + row["module"].replace(".", "/") + ".lean.txt"
                     and row.get("object_path") == "objects/" + short + ".olean.gz.b64"
                     and _safe_relative(row["source_path"]) and _safe_relative(row["object_path"])
                     and all(_digest(row.get(field), 64) for field in
                             ("source_sha256", "object_sha256", "encoding_sha256"))
                     and all(type(row.get(field)) is int and row[field] > 0
                             for field in ("object_bytes", "encoding_bytes"))
                     and row["object_bytes"] <= 64 * 1024 ** 2
                     and type(row.get("new_result")) is bool
                     and row["new_result"] == (short in new_modules)
                     for short, row in value.items()))
    if not valid:
        return {"path": name, "schema": "retained encoded stationary-pathlift objects",
                "status": "needs-schema-review", "errors": ["Malformed or mismatched module/source/object identities"],
                "compiler_acceptance_claimed": False, "canonical_acceptance_claimed": False}
    package = Path(name).parent.parent
    for short, item in value.items():
        source = (package / item["source_path"]).as_posix()
        encoded = (package / item["object_path"]).as_posix()
        check(name, source, item["source_sha256"], historical=item["source_path"], role="transported-file")
        check(name, encoded, item["encoding_sha256"], item["encoding_bytes"],
              historical=item["object_path"], role="transported-file")
        if records[-1]["status"] != "verified-historical-map":
            continue
        row = {"manifest": name, "declared_path": item["object_path"], "resolved_path": encoded,
               "role": "decoded-archived-object", "module": item["module"],
               "expected_sha256": item["object_sha256"], "expected_bytes": item["object_bytes"],
               "compiler_acceptance_claimed": False}
        try:
            compressed = base64.b64decode(b"".join((ROOT / encoded).read_bytes().split()), validate=True)
            with gzip.GzipFile(fileobj=io.BytesIO(compressed)) as stream:
                payload = stream.read(item["object_bytes"] + 1)
            row.update(bytes=len(payload), actual_sha256=hashlib.sha256(payload).hexdigest())
            if len(payload) != item["object_bytes"]:
                row.update(status="size-mismatch", detail="Decoded object byte count differs from its original manifest.")
            elif row["actual_sha256"] != item["object_sha256"]:
                row.update(status="digest-mismatch", detail="Decoded object digest differs from its original manifest.")
            else:
                row.update(status="verified-decoded-object",
                           detail="Exact decoded archive bytes checked; no compiler or replay was invoked.")
        except (OSError, EOFError, ValueError, binascii.Error, zlib.error):
            row.update(status="digest-mismatch", detail="Retained object encoding is not valid gzip/base64.")
        records.append(row)
    return {"path": name, "schema": "retained source, encoded transport and decoded object identities",
            "status": "inspected", "module_count": len(value),
            "compiler_acceptance_claimed": False, "canonical_acceptance_claimed": False}


SEROTINE_ARCHIVE_MANIFEST_BLOBS = {
    "research/checkpoints/serotine10-000-adjacent-20261224/neutral_run_manifest.json":
        "6fdf4fe62c4f6e36343acfd3bdf233d5d1d451b4",
    "research/checkpoints/serotine5-stationary-core/finite/publication-manifest.json":
        "b739341ad7546699c01e60a82fa71735fc36fa39",
    "research/checkpoints/serotine5-stationary-core/finite-consumer/publication-manifest.json":
        "0c2987448986f8d5c09ce07d77a32cd02f6e3e84",
}


def inspect_serotine5_and10_archival_manifests(name, value, check):
    """Validate these immutable original manifests against explicit archive paths."""
    if name not in SEROTINE_ARCHIVE_MANIFEST_BLOBS:
        return None
    import base64
    import gzip

    result = {"path": name, "schema": "pinned archival sources, payloads and original receipt correspondence",
              "status": "needs-schema-review", "compiler_acceptance_claimed": False,
              "proofs_rerun_by_this_review": False, "errors": []}
    folder = Path(name).parent

    def require(condition, message):
        if not condition:
            raise ValueError(message)

    def body(path):
        source = ROOT / path
        require(source.is_file() and not source.is_symlink(), "Missing retained regular file: " + str(path))
        return source.read_bytes()

    def read_json(path):
        parsed = json.loads(body(path))
        require(isinstance(parsed, dict), "Expected a retained JSON object: " + str(path))
        return parsed

    def keep(path, *, original=None, sha256=None, blob=None, characters=None):
        path = Path(path).as_posix()
        require(_safe_relative(path), "Unsafe retained archive path")
        require(sha256 is None or _digest(sha256, 64), "Malformed source SHA-256")
        require(blob is None or _digest(blob, 40), "Malformed Git-blob identity")
        raw = body(path)
        if characters is not None:
            require(_nonnegative_integer(characters) and len(raw.decode("utf-8")) == characters,
                    "Declared UTF-8 character count differs: " + path)
        # When only a Git blob was declared, its independent blob check binds
        # the bytes; this SHA-256 is the report fingerprint required by the
        # existing historical-path TSV writer, not an extra acceptance claim.
        fingerprint = sha256 or (hashlib.sha256(raw).hexdigest() if blob else None)
        check(name, path, fingerprint, historical=original, expected_git_blob=blob,
              role="transported-file")
        return raw

    def declared_payloads(mapping, expected_names, destination, aliases=None):
        require(isinstance(mapping, dict) and set(mapping) == set(expected_names),
                "Declared archived file set differs")
        aliases = aliases or {}
        for original, row in mapping.items():
            require(_safe_relative(original) and isinstance(row, dict) and _digest(row.get("blob"), 40),
                    "Malformed archived file declaration")
            require("exact_readback" not in row or row["exact_readback"] is True,
                    "Unsupported archived readback declaration")
            retained = aliases.get(original, original + ".txt" if original.endswith(".lean") else original)
            keep(destination / retained, original=original, blob=row["blob"],
                 characters=row.get("characters"))

    def encoded_object(encoded, metadata, expected):
        meta = read_json(metadata)
        require(meta.get("encoding") == "base64 of gzip(mtime=0)"
                and _nonnegative_integer(meta.get("object_bytes"))
                and 0 < meta["object_bytes"] <= 64 * 1024 ** 2
                and _nonnegative_integer(meta.get("gzip_bytes"))
                and _digest(meta.get("object_sha256"), 64)
                and _digest(meta.get("gzip_sha256"), 64), "Malformed encoded-object metadata")
        packed = base64.b64decode(b"".join(body(encoded).split()), validate=True)
        require(len(packed) == meta["gzip_bytes"]
                and hashlib.sha256(packed).hexdigest() == meta["gzip_sha256"],
                "Encoded gzip bytes differ")
        with gzip.GzipFile(fileobj=io.BytesIO(packed)) as archive:
            decoded = archive.read(meta["object_bytes"] + 1)
        require(len(decoded) == meta["object_bytes"]
                and hashlib.sha256(decoded).hexdigest() == meta["object_sha256"]
                and expected.get("bytes") == meta["object_bytes"]
                and expected.get("sha256") == meta["object_sha256"],
                "Decoded object differs from its retained original receipt")

    def receipt_streams(receipt, destination, prefix=""):
        stages = receipt.get("stages")
        require(isinstance(stages, list) and len(stages) == 3
                and all(isinstance(stage, dict) for stage in stages)
                and {stage.get("name") for stage in stages} == {"compile", "replay", "audit"},
                "Malformed original stage receipt")
        for stage in stages:
            for stream in ("stdout", "stderr"):
                identity = stage.get(stream)
                require(isinstance(identity, dict) and _digest(identity.get("sha256"), 64)
                        and _nonnegative_integer(identity.get("bytes")), "Malformed original stream identity")
                path = destination / (prefix + stage["name"] + "." + stream + ".log")
                raw = body(path)
                require(len(raw) == identity["bytes"]
                        and hashlib.sha256(raw).hexdigest() == identity["sha256"],
                        "Original command-output identity differs: " + path.as_posix())

    try:
        raw = body(name)
        manifest_blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        require(isinstance(value, dict) and json.loads(raw) == value
                and manifest_blob == SEROTINE_ARCHIVE_MANIFEST_BLOBS[name],
                "Original archived manifest bytes changed")
        result["original_manifest_git_blob_sha1"] = manifest_blob

        if name.endswith("/neutral_run_manifest.json"):
            modules = value.get("modules")
            expected_receipts = {
                "NineRuns": ("nine-runs-build-04.json", "nine-runs-official-replay-02.json"),
                "NineRunProfiles": ("nine-run-profiles-build-01.json", "nine-run-profiles-official-replay.json"),
            }
            require(isinstance(modules, dict) and set(modules) == set(expected_receipts),
                    "Neutral-run module set differs")
            endpoints = []
            for label, filenames in expected_receipts.items():
                row = modules[label]
                require(isinstance(row, dict)
                        and row.get("source_path") == "lean/P196/Actual196NongrowthAdjacency/" + label + ".lean"
                        and _digest(row.get("source_sha256"), 64) and _digest(row.get("object_sha256"), 64)
                        and isinstance(row.get("endpoints"), list) and bool(row["endpoints"])
                        and all(isinstance(endpoint, str) and re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", endpoint)
                                for endpoint in row["endpoints"])
                        and len(set(row["endpoints"])) == len(row["endpoints"]),
                        "Malformed neutral-run source or endpoint identity")
                keep(folder / "sources" / (label + ".lean.txt"), original=row["source_path"],
                     sha256=row["source_sha256"])
                endpoints.extend(row["endpoints"])
                for field, filename in zip(("build_receipt", "official_replay_receipt"), filenames):
                    require(row.get(field) == filename, "Original receipt path differs")
                    keep(folder / filename)
                    receipt = read_json(folder / filename)
                    require(type(receipt.get("exit_code")) is int and receipt["exit_code"] == 0
                            and receipt.get("source_sha256") == row["source_sha256"],
                            "Original receipt does not bind the declared source")
                    fields = ("object_sha256",) if field == "build_receipt" else ("object_sha256_before", "object_sha256_after")
                    require(all(receipt.get(key) == row["object_sha256"] for key in fields),
                            "Original receipt object identity differs")
                    log = filename.removesuffix(".json") + ".log"
                    require(isinstance(receipt.get("log"), str) and Path(receipt["log"]).name == log,
                            "Original receipt log path differs")
                    keep(folder / log)
            require(len(endpoints) == len(set(endpoints)) and value.get("imported_audit") == "nine-imported-audit.json",
                    "Duplicate endpoints or changed imported-audit path")
            keep(folder / value["imported_audit"])
            audit = read_json(folder / value["imported_audit"])
            inventories = audit.get("inventories")
            require(isinstance(inventories, list) and all(isinstance(entry, dict) for entry in inventories)
                    and len(inventories) == len(endpoints) == audit.get("inventory_count")
                    and {entry.get("name") for entry in inventories} == set(endpoints),
                    "Original endpoint inventory does not match the declared endpoints")
            require(all(audit.get("sources", {}).get(label) == row["source_sha256"]
                        and audit.get("objects", {}).get(label) == row["object_sha256"]
                        for label, row in modules.items()), "Imported audit source/object correspondence differs")
            keep(folder / "NineImportedAudit.lean.txt", original="NineImportedAudit.lean",
                 sha256=audit.get("audit_source_sha256"))
            keep(folder / "nine-imported-audit.log")
            failed = value.get("failed_attempts_preserved")
            require(failed == ["nine-runs-build-01.json", "nine-runs-build-02.json",
                               "nine-runs-build-03.json", "nine-runs-official-replay.json"],
                    "Original failed-attempt list differs")
            for filename in failed:
                keep(folder / filename)
                keep(folder / (filename.removesuffix(".json") + ".log"))
            require(value.get("computed_data") == "neutral_run_flanks.json", "Original data path differs")
            keep(folder / value["computed_data"])
        elif "/finite/" in name:
            require(value.get("schema") == "p196-finite-rank-publication-manifest-1"
                    and value.get("repository") == "taco-jpg/p196-algorithm"
                    and _digest(value.get("original_source_blob"), 40)
                    and _digest(value.get("original_observation_blob"), 40), "Finite archive schema differs")
            restoration = {"reconstruction-receipt.json", "compile.stdout.log", "compile.stderr.log",
                           "replay.stdout.log", "replay.stderr.log", "audit.stdout.log", "audit.stderr.log",
                           "Audit.lean", "reconstruct.py", "DeletionRankFinite.olean.gz.b64", "object-encoding.json"}
            directional = {"P196/DeletionRankFiniteDirectional.lean", "directional-receipt.json",
                           "directional-compile.stdout.log", "directional-compile.stderr.log",
                           "directional-replay.stdout.log", "directional-replay.stderr.log",
                           "directional-audit.stdout.log", "directional-audit.stderr.log", "AuditDirectional.lean",
                           "DeletionRankFiniteDirectional.olean.gz.b64", "directional-object-encoding.json"}
            declared_payloads(value.get("restoration_files"), restoration, folder,
                              {"DeletionRankFinite.olean.gz.b64": "reconstructed-object.olean.gz.b64"})
            other = folder.parent / "directional"
            declared_payloads(value.get("new_directional_files"), directional, other)
            keep(folder / "P196/DeletionRankFinite.lean.txt", original="P196/DeletionRankFinite.lean",
                 blob=value.get("original_source_blob"))
            keep(folder / "original-observations.json", blob=value.get("original_observation_blob"))
            for destination, receipt_name, source, encoded, metadata, prefix in (
                    (folder, "reconstruction-receipt.json", "P196/DeletionRankFinite.lean.txt",
                     "reconstructed-object.olean.gz.b64", "object-encoding.json", ""),
                    (other, "directional-receipt.json", "P196/DeletionRankFiniteDirectional.lean.txt",
                     "DeletionRankFiniteDirectional.olean.gz.b64", "directional-object-encoding.json", "directional-")):
                receipt = read_json(destination / receipt_name)
                source_identity = receipt.get("source", {})
                source_raw = body(destination / source)
                require(source_identity.get("bytes") == len(source_raw)
                        and source_identity.get("sha256") == hashlib.sha256(source_raw).hexdigest(),
                        "Original finite receipt source correspondence differs")
                receipt_streams(receipt, destination, prefix)
                encoded_object(destination / encoded, destination / metadata, receipt.get("object", {}))
        else:
            require(value.get("schema") == "p196-finite-rank-consumer-publication-1"
                    and _digest(value.get("source_sha256"), 64) and _digest(value.get("object_sha256"), 64),
                    "Finite consumer archive schema differs")
            names = {"consumer-receipt.json", "consumer-compile.stdout.log", "consumer-compile.stderr.log",
                     "consumer-replay.stdout.log", "consumer-replay.stderr.log", "consumer-audit.stdout.log",
                     "consumer-audit.stderr.log", "AuditFiniteConsumer.lean", "P196/FiniteRankCertificateFinite.lean",
                     "FiniteRankCertificateFinite.olean.gz.b64", "consumer-object-encoding.json"}
            declared_payloads(value.get("files"), names, folder)
            keep(folder / "P196/FiniteRankCertificateFinite.lean.txt", sha256=value["source_sha256"])
            receipt = read_json(folder / "consumer-receipt.json")
            require(receipt.get("source", {}).get("sha256") == value["source_sha256"]
                    and receipt.get("object", {}).get("sha256") == value["object_sha256"],
                    "Consumer receipt source/object correspondence differs")
            receipt_streams(receipt, folder, "consumer-")
            encoded_object(folder / "FiniteRankCertificateFinite.olean.gz.b64",
                           folder / "consumer-object-encoding.json", receipt.get("object", {}))
            imports = value.get("imports")
            require(isinstance(imports, list) and len(imports) == 2
                    and all(isinstance(row, dict) and _digest(row.get("source_sha256"), 64)
                            and _digest(row.get("object_sha256"), 64) and row.get("reused_without_build_or_replay") is True
                            for row in imports)
                    and {row.get("module") for row in imports} == {"P196.FiniteRankCertificate", "P196.DeletionRankFiniteDirectional"},
                    "Original imported dependency identity schema differs")
            directional = next(row for row in imports if row["module"] == "P196.DeletionRankFiniteDirectional")
            require(directional.get("publication_manifest_blob") == SEROTINE_ARCHIVE_MANIFEST_BLOBS[
                    (folder.parent / "finite/publication-manifest.json").as_posix()],
                    "Original directional publication identity differs")
        result["status"] = "inspected-archive-metadata"
    except (KeyError, TypeError, ValueError, OSError, UnicodeError, EOFError, zlib.error) as error:
        result["errors"].append(str(error))
    return result


SEROTINE13_MINIMUM_WIDTH_MANIFEST = "research/checkpoints/serotine13-nonfull-b-20261224/minimum_width/manifest.json"
SEROTINE13_MINIMUM_WIDTH_MANIFEST_BLOB = "78a40e958c80e2cc4d27e499ce35b7a36a9669e0"


def inspect_serotine13_minimum_width_archive(name, value, check, records):
    """Validate original transport/source/object bytes without proof execution."""
    if name != SEROTINE13_MINIMUM_WIDTH_MANIFEST:
        return None
    import zlib

    result = {"path": name, "schema": "pinned minimum-width archival transport and source/object identities",
              "status": "needs-schema-review", "errors": [], "compiler_acceptance_claimed": False,
              "canonical_acceptance_claimed": False, "proofs_rerun_by_this_review": False}

    def require(condition, message):
        if not condition:
            raise ValueError(message)

    try:
        manifest = ROOT / name
        require(manifest.is_file() and not manifest.is_symlink(), "Original manifest is not a retained regular file")
        raw = manifest.read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        require(isinstance(value, dict) and json.loads(raw) == value
                and blob == SEROTINE13_MINIMUM_WIDTH_MANIFEST_BLOB,
                "Original minimum-width manifest bytes changed")
        fields = {"p196_status", "numeric_theorem", "numeric_status", "source_sha256", "object_sha256",
                  "allowed_axioms_used", "archive", "actual196_minimum_width_status", "generic_probe_status",
                  "dependency_source_commit"}
        require(set(value) == fields and value["p196_status"] == "unresolved"
                and value["numeric_theorem"] == "P196Research13.BNonfullSuffixNumeric.profile_no_suffix"
                and value["numeric_status"] == "strict compile, official same-object replay, imported endpoint audit passed"
                and value["actual196_minimum_width_status"] == "source checkpoint only; unconditional consumer gate pending"
                and value["generic_probe_status"] == "compiled only, suffix obstruction retained as explicit theorem parameter"
                and value["allowed_axioms_used"] == ["propext", "Quot.sound"]
                and _digest(value["source_sha256"], 64) and _digest(value["object_sha256"], 64)
                and _digest(value["dependency_source_commit"], 40),
                "Original source/object identities or scoped statuses differ")
        entry = value["archive"]
        basename = "P196_NonfullB_SuffixNumeric_Verified.tar.gz"
        historical = "/workspace/scratch/4b38b451f007/p196_nonfull_b/publication/" + basename
        require(isinstance(entry, dict) and set(entry) == {"path", "size", "sha256"}
                and entry["path"] == historical and _digest(entry["sha256"], 64)
                and type(entry["size"]) is int and 0 < entry["size"] <= 16 * 1024 ** 2,
                "Malformed original archive transport identity")
        folder = Path(name).parent
        retained = folder / basename
        archive_path = ROOT / retained
        check(name, retained.as_posix(), entry["sha256"], entry["size"],
              historical=historical, role="transported-file")
        require(archive_path.is_file() and not archive_path.is_symlink(), "Retained archive is missing or is not a regular file")
        require(archive_path.stat().st_size == entry["size"], "Retained archive byte count differs")
        require(hashlib.sha256(archive_path.read_bytes()).hexdigest() == entry["sha256"], "Retained archive digest differs")
        source_name = "lean/P196Research13/BNonfullSuffixNumeric.lean.txt"
        object_name = "lean/P196Research13/BNonfullSuffixNumeric.olean"
        pending_name = "lean/P196Research13/BNonfullMinimumWidth.lean.txt"
        probe_name = "research/notes/BNonfullMinimumWidth_generic_probe.lean.txt"
        seen = set()
        expanded = 0
        with tarfile.open(archive_path, "r:gz") as archive:
            for member in archive:
                require(len(seen) < 512 and _safe_relative(member.name)
                        and member.name not in seen and member.isfile()
                        and 0 <= member.size <= 64 * 1024 ** 2,
                        "Unsafe, duplicate, nonregular or oversized archive member")
                seen.add(member.name)
                expanded += member.size
                require(expanded <= 128 * 1024 ** 2, "Expanded archive exceeds its audit bound")
                stream = archive.extractfile(member)
                require(stream is not None, "Declared archive member cannot be read")
                with stream:
                    payload = stream.read(member.size + 1)
                require(len(payload) == member.size, "Archive member byte count differs")
                digest = hashlib.sha256(payload).hexdigest()
                if member.name == object_name:
                    require(digest == value["object_sha256"], "Archived object differs from the original declared identity")
                    records.append({"manifest": name, "declared_path": object_name,
                        "resolved_path": retained.as_posix() + "!" + object_name,
                        "role": "archived-object-byte-identity", "bytes": len(payload),
                        "expected_sha256": value["object_sha256"], "actual_sha256": digest,
                        "status": "verified-archived-object", "compiler_acceptance_claimed": False})
                    continue
                require(not member.name.endswith(".olean"), "Unexpected additional compiled object")
                if member.name == source_name:
                    require(digest == value["source_sha256"], "Archived source differs from the original declared identity")
                target = folder / member.name
                require(not (ROOT / target).is_symlink(), "Retained member path is a symlink")
                check(name, target.as_posix(), digest, len(payload), historical=member.name, role="transported-file")
        require({source_name, object_name, pending_name, probe_name} <= seen,
                "Archive omits a declared source/object or scoped pending-source checkpoint")
        result.update(status="inspected-archive-metadata", original_manifest_git_blob_sha1=blob,
                      archive_member_count=len(seen), expanded_archive_bytes=expanded,
                      pending_sources_remain_unverified=True)
    except (KeyError, TypeError, ValueError, OSError, EOFError, tarfile.TarError, zlib.error) as error:
        result["errors"].append(str(error))
    return result


def _sx_need(condition, message):
    if not condition:
        raise ValueError(message)


def _sx_digest(value, width=64):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{%d}" % width, value) is not None


def _sx_safe(value):
    return (isinstance(value, str) and value not in {"", "."} and "\\" not in value
            and "\0" not in value and not PurePosixPath(value).is_absolute()
            and ".." not in PurePosixPath(value).parts and PurePosixPath(value).as_posix() == value)


def _sx_integer(value):
    return isinstance(value, int) and not isinstance(value, bool) and value >= 0


def _sx_unique(values):
    return isinstance(values, list) and all(isinstance(x, str) and x for x in values) and len(set(values)) == len(values)


class _SXPacket:
    def __init__(self, root, name, records, inventory, provenance=None):
        self.root, self.name, self.records, self.inventory = Path(root), name, records, inventory
        self.prefix = "/".join(name.split("/")[:3])
        self.provenance = (provenance if provenance is not None
                           else DocumentationTranslationProvenance(root))

    def read(self, relative, digest=None, size=None, *, historical=None):
        _sx_need(_sx_safe(relative), "Unsafe packet path")
        _sx_need(digest is None or _sx_digest(digest), "Invalid declared SHA-256")
        _sx_need(size is None or _sx_integer(size), "Invalid declared byte count")
        path = self.root / self.prefix / relative
        _sx_need(path.resolve().is_relative_to((self.root / self.prefix).resolve())
                 and not path.is_symlink(), "Packet path escapes its retained checkpoint")
        row = {"manifest": self.name, "declared_path": historical or relative,
               "resolved_path": path.relative_to(self.root).as_posix(), "role": "retained-checkpoint-file"}
        try:
            raw = path.read_bytes()
        except OSError:
            row["status"] = "missing"
            self.records.append(row)
            raise ValueError("Missing retained packet file: " + relative)
        actual = hashlib.sha256(raw).hexdigest()
        row.update(bytes=len(raw), actual_sha256=actual,
                   status="verified" if digest is not None else "present")
        if digest is not None:
            row["expected_sha256"] = digest
        if size is not None:
            row["expected_bytes"] = size
        if digest is not None and actual != digest:
            row["status"] = "digest-mismatch"
        elif size is not None and len(raw) != size:
            row["status"] = "size-mismatch"
        original = self.provenance.historical_bytes(row, path, raw)
        self.records.append(row)
        _sx_need(row["status"] in {"present", "verified", "verified-historical-documentation"},
                 "Retained packet identity mismatch: " + relative)
        return original if original is not None else raw

    def identity_map(self, mapping, *, aliases=None):
        _sx_need(isinstance(mapping, dict) and mapping, "Empty or malformed packet identity map")
        aliases = aliases or {}
        for name, pin in mapping.items():
            _sx_need(isinstance(pin, dict) and _sx_digest(pin.get("sha256"))
                     and _sx_integer(pin.get("bytes")), "Malformed packet file identity")
            retained = aliases.get(name, name)
            self.read(retained, pin["sha256"], pin["bytes"],
                      historical=name if retained != name else None)


_SX_FIVE_README_ARCHIVE = "verification/README-five-module-2c33f4722b2321cb60a11c9736c17dddbe0c92586068e879d6b996b5502ca8a8.md"
_SX_FIVE_README_PIN = {"sha256": "2c33f4722b2321cb60a11c9736c17dddbe0c92586068e879d6b996b5502ca8a8", "bytes": 7178}
_SX_THIRTEEN_MODULES = frozenset("P196.Direct196Nongrowth." + name for name in (
    "Actual", "FirstHitReduction", "LastGrowthWindow", "GlobalFrontier", "ProfiledFrontier",
    "ActualTwo", "FourEntry", "OverflowEntryPrefix", "FourEntryPrefix", "IncomingFourControl",
    "TripleProfiles", "ActualFour", "FullProfiledFrontier"))


def _sx_checked_five(packet, value):
    _sx_need(value.get("schema_version") == 1 and value.get("status") ==
             "FIVE_CHECKED_MODULES_DEPENDENCY_BINDINGS_RESOLVED", "Unexpected five-module checkpoint")
    _sx_need(_sx_digest(value.get("base_commit"), 40), "Invalid checkpoint base")
    files, modules, drafts = value.get("files"), value.get("modules"), value.get("drafts")
    aliases = {}
    if (packet.root / packet.prefix / _SX_FIVE_README_ARCHIVE).exists():
        _sx_need(isinstance(files, dict) and files.get("README.md") == _SX_FIVE_README_PIN,
                 "Historical five-module README identity differs")
        aliases["README.md"] = _SX_FIVE_README_ARCHIVE
    packet.identity_map(files, aliases=aliases)
    _sx_need(isinstance(modules, list) and len(modules) == value.get("checked_module_count") == 5,
             "Checked module count differs")
    _sx_need(_sx_unique([row.get("module") for row in modules]), "Duplicate or invalid checked module")
    allowed = value.get("allowed_axioms")
    _sx_need(_sx_unique(allowed) and set(allowed) == {"propext", "Classical.choice", "Quot.sound"}, "Invalid axiom metadata")
    endpoints = []
    for row in modules:
        _sx_need(row.get("status") == "COMPILED_OFFICIAL_SAME_OBJECT_KERNEL_REPLAY_AND_IMPORTED_ENDPOINT_AUDIT_PASSED",
                 "Checked module status differs")
        source = row.get("source")
        _sx_need(_sx_safe(source) and source in files and source.endswith(".lean.txt")
                 and row.get("original_compilation_source") == source[:-4]
                 and files[source]["sha256"] == row.get("source_sha256")
                 and files[source]["bytes"] == row.get("source_bytes")
                 and _sx_digest(row.get("object_sha256")) and _sx_integer(row.get("object_bytes")),
                 "Checked module source/object metadata differs")
        audit = row.get("endpoint_axioms")
        _sx_need(isinstance(audit, dict) and audit, "Missing endpoint metadata")
        for endpoint, axioms in audit.items():
            _sx_need(isinstance(endpoint, str) and endpoint and _sx_unique(axioms)
                     and set(axioms) <= set(allowed), "Invalid endpoint axiom metadata")
            endpoints.append(endpoint)
        evidence = row.get("evidence")
        _sx_need(isinstance(evidence, list) and len(evidence) == 3, "Missing historical stage receipts")
        for item in evidence:
            _sx_need(item.get("path") in files and item.get("sha256") == files[item["path"]]["sha256"],
                     "Stage receipt binding differs")
    _sx_need(len(endpoints) == len(set(endpoints)) == value.get("checked_public_endpoint_count") == 19,
             "Checked endpoint count differs")
    _sx_need(isinstance(drafts, list) and len(drafts) == 1, "Draft scope differs")
    for draft in drafts:
        _sx_need(draft.get("included_in_checked_count") is False and draft.get("source") in files
                 and files[draft["source"]]["sha256"] == draft.get("source_sha256")
                 and draft.get("module") not in {row["module"] for row in modules}, "Draft was promoted into checked scope")
    historical = value.get("historical_actual_status", {})
    _sx_need(historical.get("receipt") in files and historical.get("unchanged_receipt_sha256") ==
             files[historical["receipt"]]["sha256"], "Original pending receipt was not preserved")


def _sx_checked_thirteen(packet, value):
    """Bind the original v2 inventory without fresh proof acceptance."""
    _sx_need(value.get("schema_version") == 2 and value.get("status") ==
             "THIRTEEN_CHECKED_TARGET_MODULES_DEPENDENCY_BINDINGS_RESOLVED"
             and _sx_digest(value.get("base_commit"), 40), "Unexpected thirteen-target checkpoint")
    _sx_need(value.get("metadata_assembly") == {"native_stages_rerun": False,
             "source_object_and_receipt_identities_checked": True}
             and value.get("pending_targets") == [], "Changed metadata-only checkpoint scope")
    allowed, modules = value.get("allowed_axioms"), value.get("modules")
    _sx_need(_sx_unique(allowed) and set(allowed) == {"propext", "Classical.choice", "Quot.sound"},
             "Invalid historical axiom metadata")
    _sx_need(isinstance(modules, list) and len(modules) == value.get("checked_module_count") == 13
             and all(isinstance(row, dict) for row in modules), "Thirteen-target count differs")
    by_module = {row.get("module"): row for row in modules}
    _sx_need(len(by_module) == len(modules) and set(by_module) == _SX_THIRTEEN_MODULES,
             "Thirteen-target module identity differs")
    endpoints, retained_sources = [], {}
    for module, row in by_module.items():
        original = module.replace(".", "/") + ".lean"
        source = original + ".txt"
        _sx_need(row.get("source") == source and row.get("original_compilation_source") == original
                 and _sx_digest(row.get("source_sha256")) and _sx_integer(row.get("source_bytes"))
                 and row["source_bytes"] > 0 and _sx_digest(row.get("object_sha256"))
                 and row.get("status") == "COMPILED_OFFICIAL_SAME_OBJECT_KERNEL_REPLAY_AND_IMPORTED_ENDPOINT_AUDIT_PASSED",
                 "Thirteen-target source/object metadata differs")
        _sx_need(("object_bytes" not in row and module == "P196.Direct196Nongrowth.OverflowEntryPrefix")
                 or (_sx_integer(row.get("object_bytes")) and 0 < row["object_bytes"] <= 64 * 1024 ** 2),
                 "Unexpected absent or invalid object byte count")
        packet.read(source, row["source_sha256"], row["source_bytes"], historical=original)
        retained_sources[original] = source
        mapping = row.get("endpoint_axioms")
        _sx_need(isinstance(mapping, dict) and mapping
                 and all(isinstance(name, str) and name and _sx_unique(axioms)
                         and set(axioms) <= set(allowed) for name, axioms in mapping.items()),
                 "Malformed target endpoint metadata")
        endpoints.extend(mapping)
        evidence = row.get("evidence")
        _sx_need(isinstance(evidence, list) and len(evidence) == 3
                 and all(isinstance(item, dict) and _sx_safe(item.get("path"))
                         and _sx_digest(item.get("sha256")) for item in evidence)
                 and len({item["path"] for item in evidence}) == 3
                 and isinstance(row.get("per_target_verification"), dict), "Malformed original receipt bindings")
    _sx_need(len(endpoints) == len(set(endpoints)) == value.get("checked_public_endpoint_count") == 43
             and value.get("retained_source_copies") == retained_sources, "Endpoint/source coverage differs")

    seen_pins = {}
    def bind_declared(node):
        if isinstance(node, dict):
            if "path" in node and "sha256" in node:
                name, digest = node["path"], node["sha256"]
                _sx_need(_sx_safe(name) and _sx_digest(digest), "Unsafe retained receipt identity")
                _sx_need(name not in seen_pins or seen_pins[name] == digest, "Conflicting receipt identities")
                if name not in seen_pins:
                    packet.read(name, digest, node.get("bytes"))
                    seen_pins[name] = digest
            for child in node.values():
                bind_declared(child)
        elif isinstance(node, list):
            for child in node:
                bind_declared(child)
    bind_declared(value)
    supersedes = value.get("supersedes")
    _sx_need(isinstance(supersedes, dict)
             and supersedes.get("manifest", {}).get("path") == "verification/checked-five-module-manifest.json"
             and supersedes.get("contemporaneous_readme_copy") == {
                 "path": _SX_FIVE_README_ARCHIVE, "sha256": _SX_FIVE_README_PIN["sha256"]},
             "Historical manifest/README correspondence differs")
    old = json.loads(packet.read(supersedes["manifest"]["path"], supersedes["manifest"]["sha256"]))
    _sx_need(value.get("foundation_acceptance") == old.get("foundation_acceptance")
             and value.get("historical_actual_status") == old.get("historical_actual_status"),
             "Original foundation or pending receipt metadata changed")
    packet.read(_SX_FIVE_README_ARCHIVE, _SX_FIVE_README_PIN["sha256"], _SX_FIVE_README_PIN["bytes"],
                historical="README.md")
    historical = value["historical_actual_status"]
    packet.read(historical["receipt"], historical["unchanged_receipt_sha256"])
    packet.read(historical["independent_review"], historical["independent_review_sha256"])
    _sx_thirteen_upstream(packet, value)
    _sx_thirteen_objects(packet, value, by_module)


def _sx_thirteen_upstream(packet, value):
    upstream = value.get("upstream_reused_triple")
    _sx_need(isinstance(upstream, dict) and upstream.get("included_in_new_target_count") is False
             and upstream.get("module") == "P196.Direct196Nongrowth.Triple"
             and _sx_digest(upstream.get("source_commit"), 40)
             and _sx_digest(upstream.get("source_sha256")) and _sx_digest(upstream.get("object_sha256")),
             "Upstream dependency changed or entered the new target count")
    acceptance = upstream["acceptance_record"]
    saved = json.loads(packet.read(acceptance["path"], acceptance["sha256"]))
    _sx_need(saved == {key: item for key, item in upstream.items()
                      if key not in {"acceptance_record", "included_in_new_target_count"}},
             "Upstream retained receipt differs from original embedded metadata")
    files = upstream.get("files")
    _sx_need(isinstance(files, dict) and set(files) == {
        "triple_official_replay.json", "triple_official_replay.log", "triple_imported_audit.json",
        "triple_imported_audit.log", "TripleAudit.lean.txt"}, "Upstream retained-file coverage differs")
    retained = _SXPacket(packet.root, packet.name, packet.records, packet.inventory, packet.provenance)
    retained.prefix = "research/checkpoints/serotine1-nongrowth"
    retained.identity_map(files)


def _sx_thirteen_objects(packet, value, by_module):
    recovery = value.get("object_recovery")
    _sx_need(isinstance(recovery, dict) and recovery.get("checked_target_objects") == 13
             and _sx_integer(recovery.get("bytes")) and 0 < recovery["bytes"] <= 16 * 1024 ** 2
             and _sx_digest(recovery.get("git_blob"), 40), "Malformed object recovery identity")
    index_pin, archive_pin = recovery["manifest"], recovery["archive"]
    _sx_need(index_pin["path"] == "verification/checked-objects-archive.json"
             and archive_pin["path"] == "checked_objects_20261224.zip", "Unexpected object recovery paths")
    index = json.loads(packet.read(index_pin["path"], index_pin["sha256"]))
    _sx_need(isinstance(index, dict) and set(index) == {"path", "sha256", "bytes", "objects"}
             and index["path"] == archive_pin["path"] and index["sha256"] == archive_pin["sha256"]
             and index["bytes"] == recovery["bytes"] and isinstance(index["objects"], list)
             and len(index["objects"]) == 13, "Object-index transport correspondence differs")
    objects = {}
    for entry in index["objects"]:
        _sx_need(isinstance(entry, dict) and entry.get("module") in by_module, "Unknown retained object module")
        module = entry["module"]
        row = by_module[module]
        _sx_need(module not in objects and entry.get("object") == module.replace(".", "/") + ".olean"
                 and entry.get("source") == row["source"] and entry.get("source_sha256") == row["source_sha256"]
                 and entry.get("object_sha256") == row["object_sha256"]
                 and _sx_integer(entry.get("object_bytes")) and 0 < entry["object_bytes"] <= 64 * 1024 ** 2
                 and ("object_bytes" not in row or row["object_bytes"] == entry["object_bytes"]),
                 "Object-index module/source/object correspondence differs")
        objects[module] = entry
    raw = packet.read(archive_pin["path"], archive_pin["sha256"], recovery["bytes"])
    _sx_need(hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == recovery["git_blob"],
             "Retained ZIP Git-blob identity differs")
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        entries = archive.infolist()
        names = {item.filename for item in entries}
        _sx_need(len(entries) == len(names) == 14
                 and names == {entry["object"] for entry in objects.values()} | {"MANIFEST.json"}
                 and all(_sx_safe(item.filename) and not item.is_dir()
                         and ((item.external_attr >> 16) & 0o170000) != 0o120000 for item in entries)
                 and sum(item.file_size for item in entries) <= 64 * 1024 ** 2,
                 "Unsafe, duplicate or incomplete retained object ZIP")
        embedded = json.loads(archive.read("MANIFEST.json"))
        _sx_need(isinstance(embedded, dict) and set(embedded) == {"objects", "scope"}
                 and embedded["objects"] == index["objects"]
                 and embedded["scope"] == "Exact13 newly checked objects; previous imported dependencies are separately bound in verification manifests.",
                 "Embedded object inventory differs from retained index")
        for entry in objects.values():
            payload = archive.read(entry["object"])
            digest = hashlib.sha256(payload).hexdigest()
            _sx_need(len(payload) == entry["object_bytes"] and digest == entry["object_sha256"],
                     "Archived object bytes differ from their original declared identity")
            packet.records.append({"manifest": packet.name, "declared_path": entry["object"],
                "resolved_path": packet.prefix + "/" + archive_pin["path"] + "!" + entry["object"],
                "role": "archived-object-byte-identity", "status": "verified-archived-object",
                "expected_sha256": entry["object_sha256"], "actual_sha256": digest,
                "expected_bytes": entry["object_bytes"], "bytes": len(payload),
                "compiler_acceptance_claimed": False})


def _sx_dependency_recovery(packet, value):
    records = value.get("records")
    _sx_need(_sx_digest(value.get("base_commit"), 40) and isinstance(records, list) and len(records) == 7,
             "Malformed dependency recovery")
    names = [row.get("module") for row in records]
    _sx_need(_sx_unique(names) and names == value.get("order")
             and _sx_unique(value.get("requested_roots")) and set(value["requested_roots"]) <= set(names),
             "Dependency recovery order/root correspondence differs")
    for row in records:
        _sx_need(row.get("source_matches_base") is True and row.get("status") ==
                 "RECONSTRUCTED_ACCEPTED_SOURCE_COMPILED_AND_REPLAYED"
                 and _sx_digest(row.get("source_sha256")) and _sx_digest(row.get("object_sha256"))
                 and _sx_integer(row.get("object_bytes")), "Malformed recovered dependency metadata")
        source = row.get("source")
        _sx_need(_sx_safe(source) and source.startswith("verification/lastgrowth-dependency-recovery/sources/")
                 and source.endswith(".lean"), "Unexpected historical recovery source path")
        packet.read(source + ".txt", row["source_sha256"], historical=source)
        compile_record, replay = row.get("compile"), row.get("replay")
        _sx_need(isinstance(compile_record, dict) and isinstance(replay, dict)
                 and type(compile_record.get("exit_code")) is int and compile_record["exit_code"] == 0
                 and type(replay.get("exit_code")) is int and replay["exit_code"] == 0
                 and replay.get("object_sha256_before") == replay.get("object_sha256_after") == row["object_sha256"],
                 "Final dependency replay identity/outcome differs")
        attempts = row.get("replay_attempts", [])
        _sx_need(isinstance(attempts, list), "Malformed failed-attempt history")
        for phase in [compile_record, replay, *attempts]:
            _sx_need(isinstance(phase, dict) and type(phase.get("exit_code")) is int
                     and _sx_digest(phase.get("log_sha256")), "Malformed historical command receipt")
            packet.read(phase.get("log"), phase["log_sha256"])


def _sx_factorization(packet, value):
    _sx_need(value.get("status") == "STRICT_COMPILE_SAME_OBJECT_OFFICIAL_REPLAY_IMPORTED_AUDIT_PASSED"
             and all(_sx_digest(value.get(key)) for key in
                     ("source_sha256", "object_sha256", "audit_source_sha256")), "Malformed factorization checkpoint")
    audit_source = packet.read("factorization/NineFactorizationImportedAudit.lean.txt", value["audit_source_sha256"])
    endpoints = value.get("endpoints")
    _sx_need(isinstance(endpoints, dict) and len(endpoints) == 3
             and all(isinstance(name, str) and _sx_unique(axioms)
                     and set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}
                     for name, axioms in endpoints.items()), "Malformed factorization endpoint metadata")
    printed = re.findall(r"^#print axioms\s+(\S+)\s*$", audit_source.decode(), re.M)
    _sx_need(len(printed) == len(set(printed)) and set(printed) == set(endpoints), "Audit source endpoint binding differs")
    for key in ("strict", "replay", "imported_audit"):
        phase = value.get(key)
        _sx_need(isinstance(phase, dict) and type(phase.get("exit_code")) is int and phase["exit_code"] == 0
                 and phase.get("source_sha256") == value["source_sha256"]
                 and phase.get("object_after") == value["object_sha256"], "Selected factorization stage differs")
        packet.read(phase.get("source_snapshot"), value["source_sha256"])
        log = phase.get("log")
        _sx_need(_sx_safe(log) and log.startswith("factorization/") and log.endswith(".log"), "Unsafe factorization log")
        raw_log = packet.read(log)
        _sx_need(json.loads(packet.read(log[:-4] + ".json")) == phase, "Retained stage receipt differs from manifest")
        if key != "strict":
            _sx_need(phase.get("object_before") == value["object_sha256"], "Factorization object changed between stages")
        if key == "replay":
            _sx_need(phase.get("same_object") is True, "Replay lacks same-object binding")
        if key == "imported_audit":
            matches = re.findall(r"^'(.+)' depends on axioms:\s*\[([^\]]*)\]", raw_log.decode().replace("\n ", " "), re.M)
            actual = {name: {a.strip() for a in axioms.split(",") if a.strip()} for name, axioms in matches}
            _sx_need(len(matches) == len(actual) and actual == {name: set(a) for name, a in endpoints.items()},
                     "Imported audit log endpoint/axiom binding differs")
    archive = value.get("object_archive", {})
    _sx_need(_sx_digest(archive.get("sha256")) and _sx_integer(archive.get("bytes")), "Malformed object archive identity")
    raw = packet.read(archive.get("path"), archive["sha256"], archive["bytes"])
    with zipfile.ZipFile(io.BytesIO(raw)) as zipped:
        entries = zipped.infolist()
        _sx_need(len({x.filename for x in entries}) == len(entries)
                 and all(_sx_safe(x.filename) and not x.is_dir()
                         and ((x.external_attr >> 16) & 0o170000) != 0o120000 for x in entries)
                 and sum(x.file_size for x in entries) <= 64 * 1024 * 1024, "Unsafe or duplicate object archive member")
        objects = [x for x in entries if x.filename.endswith(".olean")]
        _sx_need(len(objects) == 1 and hashlib.sha256(zipped.read(objects[0])).hexdigest() == value["object_sha256"],
                 "Retained object archive does not bind the recorded object")
    _sx_need(_sx_unique(value.get("failed_attempts")), "Malformed failed factorization history")
    for prior in value["failed_attempts"]:
        packet.read(prior)
    dependencies = value.get("dependencies")
    _sx_need(isinstance(dependencies, dict) and dependencies
             and all(isinstance(pin, dict) and _sx_digest(pin.get("source")) and _sx_digest(pin.get("object"))
                     for pin in dependencies.values()), "Malformed historical dependency identities")


def _sx_frozen_candidate(packet, value):
    _sx_need(value.get("status") == "FROZEN_STANDALONE_ACCEPTED_SOURCE_REGISTRY_CANDIDATE"
             and value.get("canonical_changed_source_gate") == "pending"
             and _sx_digest(value.get("source_checkpoint_commit"), 40), "Frozen candidate status/base differs")
    target = value.get("registry_target")
    _sx_need(target == "lean/registry.d/Actual196NongrowthAdjacency.json"
             and _sx_digest(value.get("registry_sha256")), "Frozen registry identity differs")
    fragment = json.loads(packet.read("integration/" + PurePosixPath(target).name, value["registry_sha256"]))
    _sx_need(isinstance(fragment, dict) and set(fragment) == {"Actual196NongrowthAdjacency"}, "Unexpected candidate registry")
    project = fragment["Actual196NongrowthAdjacency"]
    modules = value.get("modules")
    _sx_need(isinstance(modules, dict) and len(modules) == value.get("module_count") == 8
             and _sx_unique(project.get("modules")) and set(project["modules"]) == set(modules)
             and _sx_unique(project.get("roots")) and set(project["roots"]) <= set(modules), "Candidate module correspondence differs")
    endpoints, owners = project.get("endpoints"), project.get("endpoint_modules")
    _sx_need(_sx_unique(endpoints) and len(endpoints) == value.get("endpoint_count") == 37
             and isinstance(owners, dict) and set(owners) == set(endpoints)
             and all(owner in modules for owner in owners.values()), "Candidate endpoint ownership differs")
    for module, row in modules.items():
        snapshot = row.get("snapshot")
        _sx_need(isinstance(module, str) and row.get("source_path") == "lean/" + module.replace(".", "/") + ".lean"
                 and _sx_safe(snapshot) and snapshot.startswith(packet.prefix + "/sources/")
                 and snapshot.endswith(".lean.txt") and _sx_digest(row.get("source_sha256"))
                 and _sx_digest(row.get("object_sha256")), "Invalid frozen candidate source identity")
        packet.read(snapshot[len(packet.prefix) + 1:], row["source_sha256"], historical=row["source_path"])
    _sx_need(_sx_unique(value.get("pending_outside_candidate")), "Missing separate pending scope")


def _sx_native_rup_archive(packet, value):
    _sx_need(value.get("schema") == "p196-local-rup-checkpoint-v1"
             and value.get("status") == "PARTIAL_CHECKPOINT"
             and value.get("selection") == [19720, 19847], "Unexpected retained native checkpoint")
    outer = packet.read("MANIFEST.json")
    _sx_need(json.loads(outer) == value, "Outer manifest changed during inspection")
    packed = packet.read("checkpoint.tar.gz")
    members = {}
    with tarfile.open(fileobj=io.BytesIO(packed), mode="r:gz") as archive:
        total = 0
        for item in archive:
            _sx_need(_sx_safe(item.name) and item.isfile() and item.name not in members,
                     "Unsafe or duplicate checkpoint archive member")
            total += item.size
            _sx_need(total <= 64 * 1024 * 1024, "Checkpoint archive exceeds inspection bound")
            members[item.name] = archive.extractfile(item).read()
    payload = value.get("payload_files")
    _sx_need(isinstance(payload, list) and payload, "Missing packed payload identities")
    paths = [pin.get("path") for pin in payload]
    _sx_need(_sx_unique(paths) and set(members) == set(paths) | {"MANIFEST.json"}
             and members["MANIFEST.json"] == outer, "Packed manifest/member coverage differs")
    pins = {}
    for pin in payload:
        name = pin["path"]
        _sx_need(_sx_safe(name) and _sx_digest(pin.get("sha256")) and _sx_integer(pin.get("bytes")),
                 "Malformed packed payload identity")
        raw = members[name]
        actual = hashlib.sha256(raw).hexdigest()
        _sx_need(actual == pin["sha256"] and len(raw) == pin["bytes"], "Packed payload digest/size mismatch")
        pins[name] = pin
        packet.records.append({"manifest": packet.name, "declared_path": name,
                               "resolved_path": packet.prefix + "/checkpoint.tar.gz!" + name,
                               "role": "retained-archive-member", "status": "verified",
                               "expected_sha256": pin["sha256"], "actual_sha256": actual,
                               "expected_bytes": pin["bytes"], "bytes": len(raw)})
    sources, modules = value.get("sources"), value.get("modules")
    _sx_need(isinstance(sources, list) and isinstance(modules, list)
             and len(sources) == len(modules) == value.get("source_count") == 128,
             "Native source/module counts differ")
    source_map = {row["saved_id"]: row for row in sources}
    module_map = {row["saved_id"]: row for row in modules}
    expected_ids = set(range(19720, 19848))
    _sx_need(len(source_map) == len(sources) and len(module_map) == len(modules)
             and set(source_map) == set(module_map) == expected_ids, "Native source/module ID coverage differs")
    accepted, pending = value.get("accepted_saved_ids"), value.get("pending_saved_ids")
    _sx_need(isinstance(accepted, list) and isinstance(pending, list)
             and all(type(x) is int for x in accepted + pending)
             and len(set(accepted)) == len(accepted) == value.get("accepted_count")
             and len(set(pending)) == len(pending) == value.get("pending_count")
             and not set(accepted) & set(pending) and set(accepted) | set(pending) == expected_ids,
             "Native retained acceptance/pending partition differs")
    stages = ("compile", "replay", "audit")
    counts = {stage: Counter() for stage in stages}
    accepted_receipts = {}
    for saved_id, row in module_map.items():
        source = source_map[saved_id]
        path, original = source.get("path"), source.get("original_path")
        _sx_need(_sx_safe(path) and path.startswith("sources/") and path.endswith(".lean.txt")
                 and original == "lean/" + path[len("sources/"):-4]
                 and path in pins and pins[path]["sha256"] == source.get("sha256") == row.get("source_sha256")
                 and pins[path]["bytes"] == source.get("bytes"), "Native source identity mapping differs")
        selected = row.get("stages")
        _sx_need(isinstance(selected, dict) and set(selected) == set(stages), "Native stage coverage differs")
        is_accepted = saved_id in accepted
        _sx_need(row.get("object_preserved") is is_accepted
                 and row.get("status") == ("LEAN_KERNEL_CHECKED_LOCAL_IMPLICATION" if is_accepted else "PENDING_ACCEPTANCE"),
                 "Native pending/retained status changed")
        logged = any(phase.get("status") != "NOT_STARTED" for phase in selected.values())
        embedded = {}
        if logged:
            bundle = json.loads(members[f"logs/{saved_id}.json"])
            _sx_need(bundle.get("schema") == "byte-preserving-utf8-files-v1"
                     and bundle.get("saved_id") == saved_id and bundle.get("status") == row["status"]
                     and isinstance(bundle.get("files"), list), "Malformed packed receipt bundle")
            for entry in bundle["files"]:
                name = entry.get("path")
                _sx_need(_sx_safe(name) and name not in embedded
                         and isinstance(entry.get("content_utf8"), str), "Unsafe or duplicate embedded receipt")
                raw = entry["content_utf8"].encode("utf-8")
                _sx_need(_sx_digest(entry.get("sha256")) and _sx_integer(entry.get("bytes"))
                         and hashlib.sha256(raw).hexdigest() == entry["sha256"] and len(raw) == entry["bytes"],
                         "Embedded receipt/log identity differs")
                embedded[name] = raw
        for stage, phase in selected.items():
            status = phase.get("status")
            _sx_need(status in {"NOT_STARTED", "RUNNING", "PASSED"}
                     and phase.get("pending") is (status != "PASSED"), "Native stage status/pending binding differs")
            counts[stage][status] += 1
            if status == "NOT_STARTED":
                _sx_need(not is_accepted, "Retained accepted module has an unstarted stage")
                continue
            receipt_raw, log_raw = embedded[stage + ".json"], embedded[stage + ".log"]
            _sx_need(_sx_digest(phase.get("receipt_sha256"))
                     and hashlib.sha256(receipt_raw).hexdigest() == phase["receipt_sha256"]
                     and hashlib.sha256(log_raw).hexdigest() == phase.get("log_snapshot_sha256")
                     and len(log_raw) == phase.get("log_snapshot_bytes")
                     and phase.get("log_partial") is (status == "RUNNING"), "Native stage receipt/log binding differs")
            receipt = json.loads(receipt_raw)
            _sx_need(receipt.get("stage") == stage and receipt.get("saved_id") == saved_id
                     and receipt.get("status") == status and receipt.get("source_sha256") == source["sha256"],
                     "Native receipt stage/source binding differs")
            if status == "PASSED":
                _sx_need(type(receipt.get("returncode")) is int and receipt["returncode"] == 0
                         and receipt.get("log_sha256") == phase["log_snapshot_sha256"]
                         and _sx_digest(receipt.get("object_sha256")) and _sx_integer(receipt.get("object_bytes")),
                         "Native selected successful receipt differs")
            else:
                _sx_need(not is_accepted and "returncode" not in receipt, "Running native stage was promoted")
        if is_accepted:
            accepted_receipt = json.loads(embedded["ACCEPTED.json"])
            _sx_need(all(phase.get("status") == "PASSED" for phase in selected.values())
                     and accepted_receipt.get("saved_id") == saved_id
                     and accepted_receipt.get("status") == "LEAN_KERNEL_CHECKED"
                     and accepted_receipt.get("source_sha256") == source["sha256"]
                     and _sx_digest(accepted_receipt.get("object_sha256"))
                     and _sx_integer(accepted_receipt.get("object_bytes"))
                     and accepted_receipt.get("stage_receipts") == {stage: phase["receipt_sha256"] for stage, phase in selected.items()},
                     "Native retained acceptance receipt binding differs")
            for stage in stages:
                receipt = json.loads(embedded[stage + ".json"])
                _sx_need(receipt["object_sha256"] == accepted_receipt["object_sha256"]
                         and receipt["object_bytes"] == accepted_receipt["object_bytes"], "Native stage object identity differs")
            accepted_receipts[saved_id] = accepted_receipt
        else:
            _sx_need("ACCEPTED.json" not in embedded, "Pending native module contains an acceptance receipt")
    _sx_need({stage: dict(count) for stage, count in counts.items()} == value.get("stage_counts"),
             "Native stage counters differ")
    parts = value.get("object_parts")
    _sx_need(isinstance(parts, list) and len(parts) == len(accepted)
             and {part["saved_id"] for part in parts} == set(accepted), "Native retained object coverage differs")
    for part in parts:
        _sx_need(part.get("part") == 0 and part.get("parts") == 1 and part.get("path") in pins,
                 "Unsupported or missing retained object part")
        obj = json.loads(members[part["path"]])
        saved_id = part["saved_id"]
        receipt = accepted_receipts[saved_id]
        _sx_need(obj.get("schema") == "p196-accepted-object-part-v1" and obj.get("encoding") == "gzip-base64"
                 and obj.get("saved_id") == saved_id and obj.get("part") == 0 and obj.get("parts") == 1
                 and obj.get("source_sha256") == source_map[saved_id]["sha256"]
                 and obj.get("object_sha256") == receipt["object_sha256"]
                 and obj.get("object_bytes") == receipt["object_bytes"]
                 and _sx_digest(obj.get("compressed_sha256")) and _sx_integer(obj.get("compressed_bytes")),
                 "Native retained object envelope binding differs")
        compressed = base64.b64decode(obj["payload"], validate=True)
        _sx_need(len(compressed) == obj["compressed_bytes"]
                 and hashlib.sha256(compressed).hexdigest() == obj["compressed_sha256"]
                 and receipt["object_bytes"] <= 64 * 1024 * 1024, "Native compressed object identity differs")
        with gzip.GzipFile(fileobj=io.BytesIO(compressed)) as decoded:
            object_raw = decoded.read(receipt["object_bytes"] + 1)
        _sx_need(len(object_raw) == receipt["object_bytes"]
                 and hashlib.sha256(object_raw).hexdigest() == receipt["object_sha256"], "Native retained object bytes differ")


def _sx_blob_file(packet, path, blob, digest=None, size=None, *, historical=None):
    """Bind an archived Git blob as bytes, without executing its contents."""
    _sx_need(_sx_digest(blob, 40), "Invalid archived Git-blob identity")
    raw = packet.read(path, digest, size, historical=historical)
    actual = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()
    row = packet.records[-1]
    row.update(expected_git_blob_sha1=blob, actual_git_blob_sha1=actual)
    if actual != blob:
        row["status"] = "digest-mismatch"
        raise ValueError("Retained Git blob differs: " + path)
    row["status"] = "verified"
    return raw


def _sx_failed_stationary_data(packet, value):
    """Preserve the failed strict-build receipt; no object or acceptance exists."""
    folder = "concrete/data-attempt2/"
    module = "P196.UniformSixRelaxationProbe.StationaryTripleRankData"
    _sx_need(value.get("schema") == 1 and value.get("kind") ==
             "stationary-triple-rank-data-strict-build-failed-checkpoint"
             and value.get("status") == "FAILED_STRICT_COMPILATION_SIGKILL_NO_OBJECT"
             and value.get("repository") == "taco-jpg/p196-algorithm"
             and value.get("module") == module, "Unexpected failed data checkpoint")
    gate = {"strict_compile": "FAILED", "official_same_object_replay": "NOT_RUN",
            "imported_endpoint_axiom_audit": "NOT_RUN", "accepted_dependencies_rebuilt": 0,
            "accepted_dependencies_replayed": 0, "canonical_main_acceptance": False}
    _sx_need(value.get("gate") == gate, "Failed data checkpoint was promoted")
    source = value["source"]
    original = module.replace(".", "/") + ".lean"
    _sx_blob_file(packet, "concrete/" + original + ".txt", source["blob"], source["sha256"],
                  historical=original)
    evidence = value.get("evidence")
    _sx_need(isinstance(evidence, list) and len(evidence) == 3
             and all(isinstance(row, dict) for row in evidence), "Malformed failed-build evidence")
    by_name = {row.get("name"): row for row in evidence}
    _sx_need(set(by_name) == {"execution.json", "strict-build.json", "strict-build.log"},
             "Failed-build evidence coverage differs")
    retained = {}
    for name, row in by_name.items():
        _sx_need(_sx_digest(row.get("sha256")) and _sx_integer(row.get("bytes")),
                 "Malformed failed-build evidence identity")
        retained[name] = _sx_blob_file(packet, folder + name, row["blob"], row["sha256"], row["bytes"])
    _sx_need(retained["strict-build.log"] == b"", "Original empty strict-build log changed")
    execution, strict = (json.loads(retained[name]) for name in ("execution.json", "strict-build.json"))
    _sx_need(isinstance(execution, dict) and isinstance(strict, dict)
             and execution.get("status") == strict.get("status") == "failed"
             and execution.get("module") == module and execution.get("source_blob") == source["blob"]
             and execution.get("source_sha256") == source["sha256"]
             and execution.get("actions") == [strict]
             and strict.get("name") == "strict-build" and strict.get("exit_code") == -9
             and strict.get("wall_timeout") is False
             and strict.get("log_sha256") == by_name["strict-build.log"]["sha256"]
             and Path(strict.get("log", "")).name == "strict-build.log",
             "Original failed action/source/log correspondence differs")
    _sx_need(all(execution.get(key) == gate[key] for key in
                 ("accepted_dependencies_rebuilt", "accepted_dependencies_replayed", "canonical_main_acceptance"))
             and execution.get("canonical_main_acceptance") is False,
             "Original failed execution acceptance scope differs")
    expected_endpoints = ["UniformSixRelaxationProbe.StationaryTripleRankData." + endpoint
                          for endpoint in ("coreId_lt", "zero_cover")]
    _sx_need(value.get("endpoints") == execution.get("endpoints") == expected_endpoints,
             "Failed attempt endpoint metadata differs")
    observed = value.get("observed")
    fields = {"exit_code": "exit_code", "wall_timeout": "wall_timeout", "wall_seconds": "seconds",
              "cpu_user_seconds": "cpu_user_seconds", "cpu_system_seconds": "cpu_system_seconds",
              "max_child_rss_so_far_kib": "max_child_rss_so_far_kib"}
    _sx_need(isinstance(observed, dict) and observed.get("diagnostic_log_bytes") == 0
             and all(observed.get(key) == strict.get(field) for key, field in fields.items()),
             "Failed attempt process evidence differs")
    artifacts = value.get("prepared_artifacts")
    _sx_need(isinstance(artifacts, list) and len(artifacts) == 4
             and all(isinstance(row, dict) for row in artifacts), "Malformed prepared artifact list")
    by_path = {row.get("path"): row for row in artifacts}
    _sx_need(set(by_path) == {"preflight.json", "prior_import_failure.json", "runner.py", "gate_utility.py"},
             "Prepared artifact coverage differs")
    for path, row in by_path.items():
        digest = execution.get("utility_sha256") if path == "gate_utility.py" else None
        _sx_blob_file(packet, folder + path, row["blob"], digest)
    _sx_blob_file(packet, "dependencies/intake.json", value["accepted_dependencies_receipt_blob"],
                  execution["dependencies_receipt_sha256"])


def _sx_uncompiled_stationary_edges(packet, value):
    """Check the archived source inventory; its original status is uncompiled."""
    folder = "concrete/edge-certificate/"
    prefix = "P196/UniformSixRelaxationProbe/"
    _sx_need(value.get("schema") == 1 and value.get("verification") == "UNCOMPILED"
             and value.get("scope") == "disjoint computedRow edge-rank implications only"
             and value.get("count") == 82308 and value.get("block_size") == 722,
             "Unexpected uncompiled edge-certificate scope")
    for key, relative in (
            ("source_data_blob", "concrete/" + prefix + "StationaryTripleRankData.lean.txt"),
            ("previous_check_source_blob", "concrete/" + prefix + "StationaryTripleRankChecks.lean.txt"),
            ("check_source_blob", folder + "sources/" + prefix + "StationaryTripleRankChecks.lean.txt"),
            ("logical_adapter_source_blob", folder + "sources/" + prefix + "StationaryTripleRankChecksCore.lean.txt")):
        _sx_blob_file(packet, relative, value[key], historical=relative[:-4])
    blocks = value.get("blocks")
    _sx_need(isinstance(blocks, list) and len(blocks) == 114
             and all(isinstance(row, dict) for row in blocks), "Edge block inventory differs")
    for index, row in enumerate(blocks):
        stem = "StationaryTripleRankEdges" + str(index).zfill(3)
        path = "sources/" + prefix + stem + ".lean"
        start, end = index * 722, (index + 1) * 722
        _sx_need(row.get("path") == path
                 and row.get("module") == "P196.UniformSixRelaxationProbe." + stem
                 and type(row.get("start")) is int and row["start"] == start
                 and type(row.get("count")) is int and row["count"] == 722
                 and row.get("endpoint") == "UniformSixRelaxationProbe.StationaryTripleRankChecks.rows_%d_%d" % (start, end)
                 and _sx_digest(row.get("sha256")), "Edge block path/module/range/endpoint binding differs")
        packet.read(folder + path + ".txt", row["sha256"], historical=path)
    assembly = value.get("assembly")
    path = "sources/" + prefix + "StationaryTripleRankEdgesAll.lean"
    _sx_need(isinstance(assembly, dict) and assembly.get("path") == path
             and assembly.get("module") == "P196.UniformSixRelaxationProbe.StationaryTripleRankEdgesAll"
             and assembly.get("endpoint") == "UniformSixRelaxationProbe.StationaryTripleRankChecks.all_rows_checked"
             and _sx_digest(assembly.get("sha256")), "Edge assembly metadata binding differs")
    packet.read(folder + path + ".txt", assembly["sha256"], historical=path)


_SX_HANDLERS = {
    "research/checkpoints/serotine5-stationary-core/concrete/data-attempt2/manifest.json": _sx_failed_stationary_data,
    "research/checkpoints/serotine5-stationary-core/concrete/edge-certificate/source_manifest.json": _sx_uncompiled_stationary_edges,
    "research/checkpoints/serotine11-first-hit/verification/checked-five-module-manifest.json": _sx_checked_five,
    "research/checkpoints/serotine11-first-hit/verification/checked-current-manifest.json": _sx_checked_thirteen,
    "research/checkpoints/serotine11-first-hit/verification/checked-thirteen-module-manifest-1f0a52642d9c.json": _sx_checked_thirteen,
    "research/checkpoints/serotine11-first-hit/verification/lastgrowth-dependency-recovery/manifest.json": _sx_dependency_recovery,
    "research/checkpoints/serotine10-000-adjacent-20261224/factorization/manifest.json": _sx_factorization,
    "research/checkpoints/serotine10-000-adjacent-20261224/integration/frozen-activation-manifest.json": _sx_frozen_candidate,
    "research/checkpoints/serotine23-native22-19720-19847/MANIFEST.json": _sx_native_rup_archive,
}

_SX_MANIFEST_BLOBS = {
    "research/checkpoints/serotine5-stationary-core/concrete/data-attempt2/manifest.json": "d074f0e6475d65d681d43ef283427d904dcd574d",
    "research/checkpoints/serotine5-stationary-core/concrete/edge-certificate/source_manifest.json": "2e1751d1eebec673a864b61e8a2bca9b7d3385c6",
    "research/checkpoints/serotine11-first-hit/verification/checked-five-module-manifest.json": "f07c870d7a7e0e873536300839716024702c1dbc",
    "research/checkpoints/serotine11-first-hit/verification/checked-current-manifest.json": "1e9de46ddeffb94cf8fb320b220d2b4e0a231ae6",
    "research/checkpoints/serotine11-first-hit/verification/checked-thirteen-module-manifest-1f0a52642d9c.json": "1e9de46ddeffb94cf8fb320b220d2b4e0a231ae6",
    "research/checkpoints/serotine11-first-hit/verification/lastgrowth-dependency-recovery/manifest.json": "9b17f958c83b08db566925c4c0e9a9f28c79485d",
    "research/checkpoints/serotine10-000-adjacent-20261224/factorization/manifest.json": "a994147582d4c19f0b000805cb4835d07bfc2255",
    "research/checkpoints/serotine10-000-adjacent-20261224/integration/frozen-activation-manifest.json": "8b9f51d5bfe088d08f744ba96d0e9462bbfe8032",
    "research/checkpoints/serotine23-native22-19720-19847/MANIFEST.json": "7c672a3da6d522992a24110ba4c7ba991943fe12",
}


def inspect_serotine_extra(name, value, inventory, records, *, root, provenance=None):
    handler = _SX_HANDLERS.get(name)
    if handler is None:
        return None
    report = {"path": name, "schema": "retained-serotine-evidence-v1", "status": "inspected-archive-metadata",
              "compiler_acceptance_claimed": False, "canonical_acceptance_claimed": False,
              "recorded_status": value.get("status", value.get("verification")) if isinstance(value, dict) else None,
              "notes": "Retained bytes and historical metadata only; no proof execution or active-source acceptance."}
    try:
        _sx_need(isinstance(value, dict), "Manifest must be a JSON object")
        packet = _SXPacket(root, name, records, inventory, provenance)
        relative = name[len(packet.prefix) + 1:]
        raw = packet.read(relative)
        blob = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()
        _sx_need(blob == _SX_MANIFEST_BLOBS[name] and json.loads(raw) == value,
                 "Original supported historical manifest bytes changed")
        handler(packet, value)
    except (ValueError, TypeError, KeyError, AttributeError, IndexError, OSError, UnicodeError,
            tarfile.TarError, zipfile.BadZipFile, zlib.error, EOFError) as error:
        report.update(status="needs-schema-review", error=str(error))
    return report


SEROTINE13_PHYSICAL_HISTORY_MANIFEST = "research/checkpoints/serotine13-nonfull-b-20261224/physical_and_history/manifest.json"
SEROTINE13_PHYSICAL_HISTORY_MANIFEST_BLOB = "58ae816fe10962d0f62ec6f0e3551a13f87edc4e"
SEROTINE13_PHYSICAL_HISTORY_ARCHIVED_OBJECTS = frozenset({
    "lean/P196Research13/BNonfullSuffix.olean",
    "research/notes/BNonfullMinimumWidth_actual_probe.olean",
    "research/notes/bfourth_repair/lean/P196/Direct196Overflow/BFourthActual.olean",
})


def inspect_serotine13_physical_history_archive(name, value, check, records):
    """Bind the original archive, retained history, and three archived objects."""
    if name != SEROTINE13_PHYSICAL_HISTORY_MANIFEST:
        return None
    result = {"path": name, "schema": "pinned physical-and-history archive member identities",
              "status": "needs-schema-review", "errors": [], "compiler_acceptance_claimed": False,
              "canonical_acceptance_claimed": False, "proofs_rerun_by_this_review": False}

    def require(condition, message):
        if not condition:
            raise ValueError(message)

    try:
        manifest = ROOT / name
        require(manifest.is_file() and not manifest.is_symlink(), "Original manifest is not a retained regular file")
        raw = manifest.read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        require(isinstance(value, dict) and json.loads(raw) == value
                and blob == SEROTINE13_PHYSICAL_HISTORY_MANIFEST_BLOB,
                "Original physical-and-history manifest bytes changed")
        basename = "P196_NonfullB_PhysicalAndHistory_Checkpoint.tar.gz"
        historical = "/workspace/scratch/4b38b451f007/p196_nonfull_b/publication/" + basename
        require(set(value) == {"path", "size", "sha256", "files"}
                and value["path"] == historical and _digest(value["sha256"], 64)
                and type(value["size"]) is int and 0 < value["size"] <= 16 * 1024 ** 2
                and isinstance(value["files"], list) and len(value["files"]) == 61,
                "Malformed original archive transport or member inventory")
        pins = {}
        for entry in value["files"]:
            require(isinstance(entry, dict) and set(entry) == {"path", "bytes", "sha256"}
                    and _safe_relative(entry["path"]) and entry["path"] not in pins
                    and _digest(entry["sha256"], 64) and type(entry["bytes"]) is int
                    and 0 <= entry["bytes"] <= 64 * 1024 ** 2,
                    "Malformed or duplicate original archive member identity")
            pins[entry["path"]] = entry
        objects = SEROTINE13_PHYSICAL_HISTORY_ARCHIVED_OBJECTS
        require({path for path in pins if path.endswith(".olean")} == objects
                and all(path[:-6] + ".lean.txt" in pins for path in objects),
                "Original archived-object/source coverage differs")
        folder = Path(name).parent
        retained = folder / basename
        archive_path = ROOT / retained
        check(name, retained.as_posix(), value["sha256"], value["size"],
              historical=historical, role="transported-file")
        require(archive_path.is_file() and not archive_path.is_symlink()
                and archive_path.resolve().is_relative_to((ROOT / folder).resolve()),
                "Retained archive is missing or is not a safe regular file")
        require(archive_path.stat().st_size == value["size"], "Retained archive byte count differs")
        require(hashlib.sha256(archive_path.read_bytes()).hexdigest() == value["sha256"],
                "Retained archive digest differs")
        seen = set()
        expanded = 0
        with tarfile.open(archive_path, "r:gz") as archive:
            for member in archive:
                require(len(seen) < len(pins) and _safe_relative(member.name)
                        and member.name not in seen and member.name in pins and member.isfile()
                        and 0 <= member.size <= 64 * 1024 ** 2,
                        "Unsafe, duplicate, undeclared or nonregular archive member")
                pin = pins[member.name]
                require(member.size == pin["bytes"], "Archive member declared byte count differs")
                expanded += member.size
                require(expanded <= 128 * 1024 ** 2, "Expanded archive exceeds its audit bound")
                stream = archive.extractfile(member)
                require(stream is not None, "Declared archive member cannot be read")
                with stream:
                    payload = stream.read(member.size + 1)
                digest = hashlib.sha256(payload).hexdigest()
                require(len(payload) == pin["bytes"] and digest == pin["sha256"],
                        "Archive member differs from the original declared identity")
                seen.add(member.name)
                if member.name in objects:
                    records.append({"manifest": name, "declared_path": member.name,
                        "resolved_path": retained.as_posix() + "!" + member.name,
                        "role": "archived-object-byte-identity", "bytes": len(payload),
                        "expected_bytes": pin["bytes"], "expected_sha256": pin["sha256"],
                        "actual_sha256": digest, "status": "verified-archived-object",
                        "compiler_acceptance_claimed": False})
                    continue
                target = ROOT / folder / member.name
                require(not target.is_symlink()
                        and target.resolve().is_relative_to((ROOT / folder).resolve()),
                        "Retained member path is a symlink or escapes its archive directory")
                check(name, (folder / member.name).as_posix(), pin["sha256"], pin["bytes"],
                      historical=member.name, role="transported-file")
                require(records[-1]["status"] == "verified-historical-map",
                        "Retained history or source differs from its original archive member")
        require(seen == set(pins), "Archive omits a declared original member")
        result.update(status="inspected-archive-metadata", original_manifest_git_blob_sha1=blob,
                      archive_member_count=len(seen), archived_object_count=len(objects),
                      expanded_archive_bytes=expanded, recorded_history_bytes_preserved=True)
    except (KeyError, TypeError, ValueError, OSError, EOFError, tarfile.TarError, zlib.error) as error:
        result["errors"].append(str(error))
    return result


# These three historical manifests identify the pre-migration documentation
# tools by exact byte digest. The retained files are the original Git blobs,
# never imports or evidence of acceptance for the current maintenance code.
DOCUMENT_TOOL_SNAPSHOTS = {
    "docs/audit/reference_closure_integration_manifest.json": (
        "ca07f7dc986b7a5fcce2bee6ed03205a4bdc2696b1e110ae71b13e3b842452cf",
        {"tools/reference_audit_support.py"}),
    "research/checkpoints/13b-right7-blocks01-canonical-publication01/CANDIDATE_MANIFEST.json": (
        "1cd25cb319f2c8fd6144d8033a1870c86c55693ed342f08edc0d8785c0da45f5",
        {"../../../tools/research_catalog.py"}),
    "research/checkpoints/d64b-accepted85-86-main-20261223/source_manifest.json": (
        "fbc2f3c9cd265ff93d30a443322e56528fffea5bead78071b32c3b74b184fcdf",
        {"tools/audit_checkpoints.py", "tools/reference_audit_support.py",
         "tools/research_catalog.py", "tools/source_coverage.py"}),
}


def historical_document_tool(root, manifest, target):
    binding = DOCUMENT_TOOL_SNAPSHOTS.get(manifest)
    if not binding or target not in binding[1]:
        return None
    if hashlib.sha256((root / manifest).read_bytes()).hexdigest() != binding[0]:
        return None
    return root / "docs/audit/history/tooling/24312e30" / (Path(target).name + ".original")


def run(verify_generated=False):
    from source_coverage import document_moves
    moved_documents = document_moves(ROOT)
    from audit_relocated_lean_sources import RelocatedLeanAudit, D64B_CLOSING_SOURCE_PINS, d64b_closing_source_pin
    relocated_lean = RelocatedLeanAudit(ROOT)
    from audit_historical_organization import HistoricalOrganizationAudit
    historical_organization = HistoricalOrganizationAudit(ROOT)
    raw = subprocess.check_output(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"], cwd=ROOT).decode().split("\0")
    deleted = set(subprocess.check_output(["git", "ls-files", "--deleted", "-z"], cwd=ROOT).decode().split("\0"))
    # The generated audit is an output, not another research manifest. Excluding
    # it explicitly keeps this gate valid after the audit itself is committed.
    own_output = "docs/audit/checkpoint_audit.json"
    inventory = sorted({p for p in raw if p and p not in deleted and p != own_output})
    from checkpoint_snapshot_guard import require_no_nested_snapshot
    require_no_nested_snapshot(inventory)
    paths = [p for p in inventory if p.lower().endswith(".json") and "manifest" in Path(p).name.lower()]
    rows = []
    manifests = []
    generated = []
    documentation = DocumentationTranslationProvenance(ROOT)
    previous_path = DATA / "checkpoint_audit.json"
    previous = json.loads(previous_path.read_text()) if previous_path.exists() else {}

    # JSONL fixtures must remain machine-readable; a plain human summary on the
    # last line previously made two otherwise valid N21 traces fail parsing.
    structured_counts = Counter()
    structured_errors = []
    historical_empty_markers = []
    from audit_historical_empty_start_markers import inspect as inspect_empty_start_marker
    for name in inventory:
        extension = Path(name).suffix.lower()
        if extension not in {".json", ".jsonl"}:
            continue
        line_number = None
        try:
            empty_marker = inspect_empty_start_marker(name, root=ROOT)
            if empty_marker is not None:
                historical_empty_markers.append(empty_marker)
                continue
            with (ROOT / name).open(encoding="utf-8") as handle:
                if extension == ".json":
                    json.load(handle)
                else:
                    for line_number, line in enumerate(handle, 1):
                        if line.strip():
                            json.loads(line)
            structured_counts[extension] += 1
        except (ValueError, UnicodeError, OSError) as error:
            structured_errors.append({"path": name, "line": line_number, "error": str(error)})

    u5_manifest_path = 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/manifest.json'
    u5_manifest_sha256 = 'e0fe0f23355d4044b7e61b2a584b50b8526fffc2e33bf71f224dd3f53fbcdf63'
    u5_candidate_paths = {'calculation/new_structures/U5Interface/README.md': 'calculation/new_structures/boundaries/reflected-five-cut-interface/README.md', 'calculation/new_structures/U5Interface/SEARCH.md': 'calculation/new_structures/boundaries/reflected-five-cut-interface/SEARCH.md', 'calculation/new_structures/U5Interface/conditional_suffix_filters.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/conditional_suffix_filters.py', 'calculation/new_structures/U5Interface/cut_verification.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/cut_verification.json', 'calculation/new_structures/U5Interface/extract_u5.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/extract_u5.py', 'calculation/new_structures/U5Interface/multicut_window_filters.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/multicut_window_filters.py', 'calculation/new_structures/U5Interface/phase0_mod11_filter.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/phase0_mod11_filter.py', 'calculation/new_structures/U5Interface/phase0_mod11_filter.standalone.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/phase0_mod11_filter.standalone.py', 'calculation/new_structures/U5Interface/prepare_interface_lean.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/prepare_interface_lean.py', 'calculation/new_structures/U5Interface/prepare_multicut_distances.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/prepare_multicut_distances.py', 'calculation/new_structures/U5Interface/root_first_column.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/root_first_column.json', 'calculation/new_structures/U5Interface/root_sat.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/root_sat.py', 'calculation/new_structures/U5Interface/search_records/audits/audit_receipt.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/audits/audit_receipt.json', 'calculation/new_structures/U5Interface/search_records/audits/bundle_audit_receipt.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/audits/bundle_audit_receipt.json', 'calculation/new_structures/U5Interface/search_records/audits/bundle_controls.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/audits/bundle_controls.py', 'calculation/new_structures/U5Interface/search_records/audits/coordination_tail_since_width6.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/audits/coordination_tail_since_width6.json', 'calculation/new_structures/U5Interface/search_records/audits/f2_audit_receipt.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/audits/f2_audit_receipt.json', 'calculation/new_structures/U5Interface/search_records/audits/f2_controls.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/audits/f2_controls.py', 'calculation/new_structures/U5Interface/search_records/audits/f3_audit_receipt.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/audits/f3_audit_receipt.json', 'calculation/new_structures/U5Interface/search_records/audits/f3_controls.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/audits/f3_controls.py', 'calculation/new_structures/U5Interface/search_records/audits/f3_lean_audit_receipt.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/audits/f3_lean_audit_receipt.json', 'calculation/new_structures/U5Interface/search_records/audits/optional_mod11_controls.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/audits/optional_mod11_controls.py', 'calculation/new_structures/U5Interface/search_records/audits/root_capture_controls.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/audits/root_capture_controls.py', 'calculation/new_structures/U5Interface/search_records/audits/u5_width_novelty_ledger.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/audits/u5_width_novelty_ledger.json', 'calculation/new_structures/U5Interface/search_records/audits/width6_audit_receipt.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/audits/width6_audit_receipt.json', 'calculation/new_structures/U5Interface/search_records/audits/width6_controls.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/audits/width6_controls.py', 'calculation/new_structures/U5Interface/search_records/audits/width6_first_survivors.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/audits/width6_first_survivors.json', 'calculation/new_structures/U5Interface/search_records/audits/width6_independent_controls.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/audits/width6_independent_controls.py', 'calculation/new_structures/U5Interface/search_records/audits/width6_lean_audit_receipt.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/audits/width6_lean_audit_receipt.json', 'calculation/new_structures/U5Interface/search_records/ci_audit_imports/after_cold.log': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/ci_audit_imports/after_cold.log', 'calculation/new_structures/U5Interface/search_records/ci_audit_imports/before_cold.log': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/ci_audit_imports/before_cold.log', 'calculation/new_structures/U5Interface/search_records/ci_audit_imports/cold_import.log': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/ci_audit_imports/cold_import.log', 'calculation/new_structures/U5Interface/search_records/ci_audit_imports/hosted_success.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/ci_audit_imports/hosted_success.json', 'calculation/new_structures/U5Interface/search_records/ci_audit_imports/invalid_endpoint.log': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/ci_audit_imports/invalid_endpoint.log', 'calculation/new_structures/U5Interface/search_records/ci_audit_imports/normal_changed.log': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/ci_audit_imports/normal_changed.log', 'calculation/new_structures/U5Interface/search_records/ci_audit_imports/reproduce_cold_audit.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/ci_audit_imports/reproduce_cold_audit.py', 'calculation/new_structures/U5Interface/search_records/ci_audit_imports/verification_repair_receipt.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/ci_audit_imports/verification_repair_receipt.json', 'calculation/new_structures/U5Interface/search_records/diagnostic_ground.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/diagnostic_ground.json', 'calculation/new_structures/U5Interface/search_records/diagnostic_nullary.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/diagnostic_nullary.json', 'calculation/new_structures/U5Interface/search_records/directed_p72_w64_even8a.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/directed_p72_w64_even8a.json', 'calculation/new_structures/U5Interface/search_records/environment.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/environment.json', 'calculation/new_structures/U5Interface/search_records/even8a_validation_audit.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/even8a_validation_audit.json', 'calculation/new_structures/U5Interface/search_records/even8b_validation_audit.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/even8b_validation_audit.json', 'calculation/new_structures/U5Interface/search_records/filtered_p72_w64.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/filtered_p72_w64.json', 'calculation/new_structures/U5Interface/search_records/filtered_p72_w80_even8b.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/filtered_p72_w80_even8b.json', 'calculation/new_structures/U5Interface/search_records/frozen_sources/bundle_v1/bundle_audit_receipt.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/bundle_v1/bundle_audit_receipt.json', 'calculation/new_structures/U5Interface/search_records/frozen_sources/bundle_v1/bundle_controls.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/bundle_v1/bundle_controls.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/bundle_v1/f2_audit_receipt.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/bundle_v1/f2_audit_receipt.json', 'calculation/new_structures/U5Interface/search_records/frozen_sources/bundle_v1/f2_controls.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/bundle_v1/f2_controls.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/bundle_v1/manifest.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/bundle_v1/manifest.json', 'calculation/new_structures/U5Interface/search_records/frozen_sources/bundle_v1/phase0_mod11_filter.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/bundle_v1/phase0_mod11_filter.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/bundle_v1/phase0_mod11_filter.standalone.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/bundle_v1/phase0_mod11_filter.standalone.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/bundle_v1/second_column_filter.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/bundle_v1/second_column_filter.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/bundle_v1/u5_f2_dp.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/bundle_v1/u5_f2_dp.json', 'calculation/new_structures/U5Interface/search_records/frozen_sources/bundle_v1/u5_f2_dp.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/bundle_v1/u5_f2_dp.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/column_pdr.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/column_pdr.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/column_pdr_no_xform_snapshot.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/column_pdr_no_xform_snapshot.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/extract_pdr_path.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/extract_pdr_path.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/filter_sat.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/filter_sat.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/prepare_multicut_distances.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/prepare_multicut_distances.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/query_export_diagnostic.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/query_export_diagnostic.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/suffix_w32/conditional_suffix_filters.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/suffix_w32/conditional_suffix_filters.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/suffix_w32/manifest.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/suffix_w32/manifest.json', 'calculation/new_structures/U5Interface/search_records/frozen_sources/suffix_w32/multicut_window_filters.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/suffix_w32/multicut_window_filters.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/suffix_w32/u5_cut_interfaces.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/suffix_w32/u5_cut_interfaces.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/suffix_w32/u5_multicut_sat.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/suffix_w32/u5_multicut_sat.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/target_windows.cpp': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/target_windows.cpp', 'calculation/new_structures/U5Interface/search_records/frozen_sources/u5_multicut_w32.source.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/u5_multicut_w32.source.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/union_w32/manifest.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/union_w32/manifest.json', 'calculation/new_structures/U5Interface/search_records/frozen_sources/union_w32/multicut_window_filters.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/union_w32/multicut_window_filters.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/union_w32/u5_cut_interfaces.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/union_w32/u5_cut_interfaces.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/union_w32/u5_multicut_sat.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/union_w32/u5_multicut_sat.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/width6/bandsat.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/width6/bandsat.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/width6/conditional_suffix_filters.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/width6/conditional_suffix_filters.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/width6/extract_u5.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/width6/extract_u5.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/width6/manifest.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/width6/manifest.json', 'calculation/new_structures/U5Interface/search_records/frozen_sources/width6/multicut_window_filters.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/width6/multicut_window_filters.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/width6/root_sat.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/width6/root_sat.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/width6/target.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/width6/target.json', 'calculation/new_structures/U5Interface/search_records/frozen_sources/width6/target_filtered_sat.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/width6/target_filtered_sat.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/width6/u5_cut_interfaces.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/width6/u5_cut_interfaces.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/width6/u5_multicut_sat.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/width6/u5_multicut_sat.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/width6/u5_table.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/width6/u5_table.py', 'calculation/new_structures/U5Interface/search_records/frozen_sources/window_dump.cpp': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/frozen_sources/window_dump.cpp', 'calculation/new_structures/U5Interface/search_records/index.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/index.json', 'calculation/new_structures/U5Interface/search_records/pdr_p72_even8a.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/pdr_p72_even8a.json', 'calculation/new_structures/U5Interface/search_records/pdr_p72_even8a_certificate.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/pdr_p72_even8a_certificate.json', 'calculation/new_structures/U5Interface/search_records/pdr_p72_even8a_no_xform.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/pdr_p72_even8a_no_xform.json', 'calculation/new_structures/U5Interface/search_records/pdr_p72_even8a_no_xform_command.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/pdr_p72_even8a_no_xform_command.json', 'calculation/new_structures/U5Interface/search_records/pdr_p72_even8b_no_xform.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/pdr_p72_even8b_no_xform.json', 'calculation/new_structures/U5Interface/search_records/pdr_p72_even8b_no_xform_command.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/pdr_p72_even8b_no_xform_command.json', 'calculation/new_structures/U5Interface/search_records/pdr_p72_even8b_positive_control.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/pdr_p72_even8b_positive_control.json', 'calculation/new_structures/U5Interface/search_records/provenance.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/provenance.json', 'calculation/new_structures/U5Interface/search_records/root_residue_verification.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/root_residue_verification.json', 'calculation/new_structures/U5Interface/search_records/root_residue_verification.log': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/root_residue_verification.log', 'calculation/new_structures/U5Interface/search_records/second_column_verification.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/second_column_verification.json', 'calculation/new_structures/U5Interface/search_records/second_column_verification.log': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/second_column_verification.log', 'calculation/new_structures/U5Interface/search_records/spacer_model_audit.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/spacer_model_audit.json', 'calculation/new_structures/U5Interface/search_records/temporal_window_verification.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/temporal_window_verification.json', 'calculation/new_structures/U5Interface/search_records/temporal_window_verification.log': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/temporal_window_verification.log', 'calculation/new_structures/U5Interface/search_records/third_column_verification.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/third_column_verification.json', 'calculation/new_structures/U5Interface/search_records/third_column_verification.log': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/third_column_verification.log', 'calculation/new_structures/U5Interface/search_records/u5_f3_graph.command.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_f3_graph.command.json', 'calculation/new_structures/U5Interface/search_records/u5_multicut_direct_w6.build.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_multicut_direct_w6.build.json', 'calculation/new_structures/U5Interface/search_records/u5_multicut_direct_w6.command.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_multicut_direct_w6.command.json', 'calculation/new_structures/U5Interface/search_records/u5_multicut_direct_w6.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_multicut_direct_w6.json', 'calculation/new_structures/U5Interface/search_records/u5_multicut_direct_w6.progress.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_multicut_direct_w6.progress.json', 'calculation/new_structures/U5Interface/search_records/u5_multicut_distances.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_multicut_distances.json', 'calculation/new_structures/U5Interface/search_records/u5_multicut_suffix_w32.build.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_multicut_suffix_w32.build.json', 'calculation/new_structures/U5Interface/search_records/u5_multicut_suffix_w32.command.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_multicut_suffix_w32.command.json', 'calculation/new_structures/U5Interface/search_records/u5_multicut_suffix_w32.epoch0.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_multicut_suffix_w32.epoch0.json', 'calculation/new_structures/U5Interface/search_records/u5_multicut_suffix_w32.epoch1.archive.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_multicut_suffix_w32.epoch1.archive.json', 'calculation/new_structures/U5Interface/search_records/u5_multicut_suffix_w32.epoch1.control.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_multicut_suffix_w32.epoch1.control.json', 'calculation/new_structures/U5Interface/search_records/u5_multicut_suffix_w32.epoch1.events.jsonl': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_multicut_suffix_w32.epoch1.events.jsonl', 'calculation/new_structures/U5Interface/search_records/u5_multicut_suffix_w32.epoch1.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_multicut_suffix_w32.epoch1.json', 'calculation/new_structures/U5Interface/search_records/u5_multicut_suffix_w32.epoch2.archive.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_multicut_suffix_w32.epoch2.archive.json', 'calculation/new_structures/U5Interface/search_records/u5_multicut_suffix_w32.epoch2.control.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_multicut_suffix_w32.epoch2.control.json', 'calculation/new_structures/U5Interface/search_records/u5_multicut_suffix_w32.epoch2.events.jsonl': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_multicut_suffix_w32.epoch2.events.jsonl', 'calculation/new_structures/U5Interface/search_records/u5_multicut_suffix_w32.epoch2.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_multicut_suffix_w32.epoch2.json', 'calculation/new_structures/U5Interface/search_records/u5_multicut_union_w32.build.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_multicut_union_w32.build.json', 'calculation/new_structures/U5Interface/search_records/u5_multicut_union_w32.command.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_multicut_union_w32.command.json', 'calculation/new_structures/U5Interface/search_records/u5_multicut_union_w32.epoch0.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_multicut_union_w32.epoch0.json', 'calculation/new_structures/U5Interface/search_records/u5_multicut_union_w32.termination.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_multicut_union_w32.termination.json', 'calculation/new_structures/U5Interface/search_records/u5_multicut_w32.build.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_multicut_w32.build.json', 'calculation/new_structures/U5Interface/search_records/u5_multicut_w32.command.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_multicut_w32.command.json', 'calculation/new_structures/U5Interface/search_records/u5_multicut_w32.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_multicut_w32.json', 'calculation/new_structures/U5Interface/search_records/u5_root_w24.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_root_w24.json', 'calculation/new_structures/U5Interface/search_records/u5_root_w24_directed.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_root_w24_directed.json', 'calculation/new_structures/U5Interface/search_records/u5_t124_guarded_pdr.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/u5_t124_guarded_pdr.json', 'calculation/new_structures/U5Interface/search_records/width6_certificate_extraction.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/width6_certificate_extraction.json', 'calculation/new_structures/U5Interface/search_records/width6_solver_classification.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/width6_solver_classification.json', 'calculation/new_structures/U5Interface/search_records/width_six_verification.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/width_six_verification.json', 'calculation/new_structures/U5Interface/search_records/width_six_verification.log': 'calculation/new_structures/boundaries/reflected-five-cut-interface/search_records/width_six_verification.log', 'calculation/new_structures/U5Interface/second_column_filter.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/second_column_filter.py', 'calculation/new_structures/U5Interface/target.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/target.json', 'calculation/new_structures/U5Interface/target_filtered_sat.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/target_filtered_sat.py', 'calculation/new_structures/U5Interface/target_windows.cpp': 'calculation/new_structures/boundaries/reflected-five-cut-interface/target_windows.cpp', 'calculation/new_structures/U5Interface/u5_cut_interfaces.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/u5_cut_interfaces.json', 'calculation/new_structures/U5Interface/u5_cut_interfaces.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/u5_cut_interfaces.py', 'calculation/new_structures/U5Interface/u5_f2_dp.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/u5_f2_dp.json', 'calculation/new_structures/U5Interface/u5_f2_dp.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/u5_f2_dp.py', 'calculation/new_structures/U5Interface/u5_f3_graph.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/u5_f3_graph.json', 'calculation/new_structures/U5Interface/u5_f3_graph.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/u5_f3_graph.py', 'calculation/new_structures/U5Interface/u5_multicut_sat.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/u5_multicut_sat.py', 'calculation/new_structures/U5Interface/u5_multicut_window_index.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/u5_multicut_window_index.json', 'calculation/new_structures/U5Interface/u5_root_w24.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/u5_root_w24.json', 'calculation/new_structures/U5Interface/u5_table.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/u5_table.py', 'calculation/new_structures/U5Interface/u5_width6_certificate.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/u5_width6_certificate.json', 'calculation/new_structures/U5Interface/u5_width6_certificate.py': 'calculation/new_structures/boundaries/reflected-five-cut-interface/u5_width6_certificate.py', 'calculation/new_structures/U5Interface/verification.json': 'calculation/new_structures/boundaries/reflected-five-cut-interface/verification.json', 'calculation/new_structures/U5Interface/window_scan.cpp': 'calculation/new_structures/boundaries/reflected-five-cut-interface/window_scan.cpp', 'lean/P196/U5Interface/Basic.lean': 'lean/P196/PeriodicBulkInterfaces/FiveCut124/Basic.lean', 'lean/P196/U5Interface/Cuts.lean': 'lean/P196/PeriodicBulkInterfaces/FiveCut124/Cuts.lean', 'lean/P196/U5Interface/Mod11.lean': 'lean/P196/PeriodicBulkInterfaces/FiveCut124/Mod11.lean', 'lean/P196/U5Interface/RootUnique.lean': 'lean/P196/PeriodicBulkInterfaces/FiveCut124/RootUnique.lean', 'lean/P196/U5Interface/SecondColumn.lean': 'lean/P196/PeriodicBulkInterfaces/FiveCut124/SecondColumn.lean', 'lean/P196/U5Interface/ThirdColumn.lean': 'lean/P196/PeriodicBulkInterfaces/FiveCut124/ThirdColumn.lean', 'lean/P196/U5Interface/WidthSix.lean': 'lean/P196/PeriodicBulkInterfaces/FiveCut124/WidthSix.lean', 'reports/U5Interface.md': 'reports/boundaries/isolated-interfaces/width-five-interface-certificate.md', 'results/U5Interface.md': 'results/boundaries/isolated-interfaces/width-five-interface-certificate.md'}

    def check(manifest, target, expected=None, expected_bytes=None, historical=None, role="file", snapshot=None,
              expected_git_blob=None):
        if snapshot is None and target.startswith("lean/") and not (ROOT / target).is_file():
            snapshot = historical_organization.source_snapshot(manifest, historical or target, role, target,
                                                                expected, expected_bytes, expected_git_blob)
        relocation_row = relocated_lean.inspect(manifest, target, expected, expected_bytes, snapshot, role, expected_git_blob, historical)
        if relocation_row is not None:
            rows.append(relocation_row)
            return
        source = ROOT / manifest
        candidate = source.parent / target
        if role == "transported-file" or target.startswith(("calculation/", "lean/", "reports/", "results/", "docs/", "tools/", "reproduction/")):
            candidate = ROOT / target
        row = {"manifest": manifest, "declared_path": historical or target, "role": role}
        if (manifest == u5_manifest_path and target in u5_candidate_paths and expected
                and hashlib.sha256(source.read_bytes()).hexdigest() == u5_manifest_sha256):
            candidate = ROOT / u5_candidate_paths[target]
        if expected and candidate.is_file():
            snapshot_tool = historical_document_tool(ROOT, manifest, target)
            if snapshot_tool is not None:
                row["current_sha256"] = hashlib.sha256(candidate.read_bytes()).hexdigest()
                historical = target
                candidate = snapshot_tool
        if not candidate.is_file():
            row.update(status="missing", resolved_path=str(candidate.relative_to(ROOT)) if candidate.is_relative_to(ROOT) else "", detail="Declared result or retained source is absent.")
        else:
            raw = candidate.read_bytes()
            row.update(resolved_path=candidate.relative_to(ROOT).as_posix(), bytes=len(raw))
            if expected:
                digest = hashlib.sha256(raw).hexdigest()
                row.update(expected_sha256=expected, actual_sha256=digest)
            if expected_bytes is not None:
                row["expected_bytes"] = expected_bytes
            if expected_git_blob:
                row["expected_git_blob_sha1"] = expected_git_blob
                row["actual_git_blob_sha1"] = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
            if ((expected and row["actual_sha256"] != expected)
                    or (expected_git_blob and row["actual_git_blob_sha1"] != expected_git_blob)):
                row.update(status="digest-mismatch", detail="Original manifest preserved; current bytes differ.")
            elif expected_bytes is not None and len(raw) != expected_bytes:
                row.update(status="size-mismatch", detail="Original manifest preserved; current byte count differs.")
            else:
                row["status"] = "verified-historical-map" if historical else ("verified" if expected or expected_git_blob else "present")
            documentation.historical_bytes(row, candidate, raw)
            # A source-bound manifest records its verified revision. Later
            # helper additions must not rewrite that historical fingerprint
            # or silently turn it into a current-source receipt.
            if (row["status"] in {"digest-mismatch", "size-mismatch"}
                    and (expected or expected_git_blob) and isinstance(snapshot, str)
                    and re.fullmatch(r"[0-9a-f]{40}", snapshot)):
                snapshot_path = candidate.relative_to(ROOT).as_posix()
                saved = subprocess.run(["git", "show", snapshot + ":" + snapshot_path],
                                       cwd=ROOT, capture_output=True)
                if saved.returncode == 0:
                    saved_digest = hashlib.sha256(saved.stdout).hexdigest()
                    blob = hashlib.sha1(b"blob " + str(len(saved.stdout)).encode() + b"\0" + saved.stdout).hexdigest()
                    if ((not expected or saved_digest == expected)
                            and (not expected_git_blob or blob == expected_git_blob)
                            and (expected_bytes is None or len(saved.stdout) == expected_bytes)):
                        row.update(status="verified-historical-git", snapshot_commit=snapshot,
                                   snapshot_path=snapshot_path, snapshot_bytes=len(saved.stdout),
                                   snapshot_sha256=saved_digest, snapshot_git_blob_sha1=blob,
                                   detail="The pinned Git source matches the original manifest; the separately recorded current bytes differ. This validates historical identity, not current compilation.")
                else:
                    row["detail"] = ("Current bytes differ and the manifest's pinned Git source is unavailable. "
                                     "Fetch that exact source revision before checking this historical snapshot.")
        historical_organization.inspect(row, expected, expected_bytes, expected_git_blob)
        rows.append(row)

    for name in paths:
        value = json.loads((ROOT / name).read_text())
        strict_packet = isinstance(value, dict) and value.get("schema") in STRICT_PACKET_SCHEMAS
        if strict_packet and "files" in value:
            # Additive compatibility maps supplement the source/endpoint/history
            # contract below; they must never replace its named-schema checks.
            mapping = value["files"]
            valid_map = (isinstance(mapping, dict) and bool(mapping)
                         and all(isinstance(target, str) and isinstance(row, dict)
                                 and isinstance(row.get("sha256"), str)
                                 and re.fullmatch(r"[0-9a-f]{64}", row["sha256"])
                                 and type(row.get("bytes")) is int and row["bytes"] >= 0
                                 for target, row in mapping.items()))
            if not valid_map:
                manifests.append({"path": name, "schema": "malformed additive compatibility map",
                                  "status": "needs-schema-review"})
                continue
            for target, row in mapping.items():
                check(name, target, row["sha256"], row["bytes"], role="additive-compatibility-map")
        from audit_r627_checkpoint import inspect as inspect_r627_checkpoint
        from audit_manager529_zero_orbit import inspect as inspect_manager529_zero_orbit
        from audit_earlier000_second_native import inspect as inspect_earlier000_second_native
        from audit_manager630_checkpoint import inspect as inspect_manager630_checkpoint
        from audit_manager_transport import inspect as inspect_manager_transport
        from audit_manager_common_provider import inspect as inspect_manager_common_provider
        from audit_agent639_terminal_providers import inspect as inspect_agent639_terminal_providers
        from audit_earlier100_provider_custody import inspect as inspect_earlier100_provider_custody
        from audit_current_mask_checkpoint import inspect as inspect_current_mask_checkpoint
        from audit_native43_original_manifests import inspect as inspect_native43_original_manifests
        from git_evidence_reuse import inspect as inspect_git_evidence_reuse
        from git_snapshot_reuse import inspect as inspect_git_snapshot_reuse
        from audit_frozen_subtree_custody import inspect as inspect_frozen_subtree_custody
        extra = (inspect_frozen_subtree_custody(name, value, rows, root=ROOT)
                 or inspect_git_snapshot_reuse(name, value, rows, root=ROOT)
                 or inspect_git_evidence_reuse(name, value, rows, root=ROOT)
                 or inspect_r627_checkpoint(name, value, rows, root=ROOT)
                 or inspect_manager529_zero_orbit(name, value, rows, check=check, root=ROOT)
                 or inspect_earlier000_second_native(name, value, rows, root=ROOT)
                 or inspect_manager630_checkpoint(name, value, rows, check=check, root=ROOT)
                 or inspect_manager_transport(name, value, rows, check=check, root=ROOT)
                 or inspect_manager_common_provider(name, value, rows, check=check, root=ROOT)
                 or inspect_agent639_terminal_providers(name, value, rows, root=ROOT)
                 or inspect_earlier100_provider_custody(name, value, rows, root=ROOT)
                 or inspect_current_mask_checkpoint(name, value, rows, check=check, root=ROOT)
                 or inspect_native43_original_manifests(name, value, rows, check=check, root=ROOT)
                 or inspect_serotine4_uncompiled_sources(name, value, check)
                 or inspect_serotine4_object_archive(name, value, check, rows)
                 or inspect_serotine5_and10_archival_manifests(name, value, check)
                 or inspect_serotine13_minimum_width_archive(name, value, check, rows)
                 or inspect_serotine13_physical_history_archive(name, value, check, rows)
                 or inspect_serotine_extra(name, value, inventory, rows, root=ROOT, provenance=documentation)
                 or inspect_pinned_historical_transport(name, value, rows, check=check)
                 or inspect_historical_checkpoint_documents(name, value, check)
                 or inspect_historical_lean_manifest(name, value)
                 or inspect_progress_manifest(name, value)
                 or inspect_positive_sample_manifest(name, value, check)
                 or inspect_archive17_transport(name, value, inventory, rows)
                 or inspect_transport_manifest(name, value, inventory, check))
        if extra is not None:
            manifests.append(extra)
            continue
        if name == "lean/lake-manifest.json":
            manifests.append({"path": name, "schema": "Lake dependency configuration", "status": "parsed", "note": "No research-file hashes; Lean build audit owns dependency validation."})
            continue
        if name == "docs/audit/lean_input_manifest.json":
            identities = value.get("input_git_blob_sha1", {})
            valid = (isinstance(identities, dict) and value.get("input_count") == len(identities)
                     and all(isinstance(digest, str) and re.fullmatch(r"[0-9a-f]{40}", digest)
                             for digest in identities.values())
                     and (ROOT / "tools/check_lean_evidence.py").is_file())
            manifests.append({"path": name, "schema": "historical Lean input Git-blob identities",
                              "status": "parsed-delegated" if valid else "needs-schema-review",
                              "input_count": len(identities), "validator": "tools/check_lean_evidence.py",
                              "note": "Exact mathematical input identity is checked by the maintained Lean evidence gate; this checkpoint gate validates the schema without duplicating that whole-tree check or claiming a new build."})
            continue
        if name == GENERATED_MANIFEST:
            entry = {"manifest": name, "status": "generated-not-rerun", "keys": sorted(value), "command": "python3 calculation/decimal_frontier/lattice_kinks/three-cell-boolean-classification/verify.py", "note": "These are hashes of deterministic generated JSON objects, not missing committed files."}
            inputs = {str((Path(name).parent / f).as_posix()): hashlib.sha256((ROOT / Path(name).parent / f).read_bytes()).hexdigest() for f in ("verify.py", "model.py", "lat2.txt", "counterexample.json", "manifest.json")}
            entry["input_sha256"] = inputs
            if verify_generated:
                proc = subprocess.run(["python3", str(ROOT / "calculation/decimal_frontier/lattice_kinks/three-cell-boolean-classification/verify.py")], cwd=ROOT, capture_output=True, text=True, timeout=180)
                entry.update(status="verified" if proc.returncode == 0 else "failed", exit_code=proc.returncode, output=proc.stdout + proc.stderr)
            else:
                old = next((x for x in previous.get("generated_objects", []) if x.get("manifest") == name), {})
                if old.get("status") in {"verified", "verified-cached"} and old.get("input_sha256") == inputs:
                    entry.update(status="verified-cached", exit_code=old["exit_code"], output=old["output"], note="Earlier successful deterministic check reused only because every source/data/manifest SHA-256 still matches; this is not a fresh rerun.")
            generated.append(entry)
            manifests.append({"path": name, "schema": "generated witness hashes", "status": entry["status"]})
            continue
        if isinstance(value, list) and all(isinstance(row, dict) and "sha256" in row for row in value):
            for row in value:
                old = row.get("frozen", row.get("source", ""))
                check(name, Path(old).name, row["sha256"], row.get("bytes"), old)
            schema = "historical absolute frozen paths"
        elif isinstance(value, dict) and isinstance(value.get("files"), dict) and not strict_packet:
            bound = (ROOT / name).read_bytes() if name in D64B_CLOSING_SOURCE_PINS else None
            for target, row in value["files"].items():
                pin = d64b_closing_source_pin(name, target, bound) if bound is not None else None
                check(name, target, row.get("sha256"), row.get("bytes"),
                      snapshot=pin, expected_git_blob=row.get("git_blob") if pin is not None else None)
            schema = "relative file hash map"
        elif name == "research/checkpoints/494839-w20-paired-ends/MANIFEST.json":
            # Preserve the pre-verification manifest. The frozen Lean text was
            # published with .txt to avoid creating a second active module;
            # the README may acquire a current-status banner after that snapshot.
            source_manifest = ROOT / "reports/research/W20PairedEndSupport/source_manifest.json"
            source_record = json.loads(source_manifest.read_text()) if source_manifest.is_file() else {}
            snapshot = source_record.get("source_commit", "")
            expected_names = {"INDEPENDENT_SOURCE_REVIEW.json", "P196/W20ScalarT240/PairedEndSupport.lean",
                              "README.md", "cost_from_existing_tables.json"}
            declared = value.get("files", [])
            if (isinstance(declared, list) and len(declared) == len(expected_names)
                    and all(isinstance(row, dict) and isinstance(row.get("path"), str)
                            and isinstance(row.get("sha256"), str)
                            and re.fullmatch(r"[0-9a-f]{64}", row["sha256"])
                            and isinstance(row.get("bytes"), int) for row in declared)
                    and {row["path"] for row in declared} == expected_names
                    and isinstance(snapshot, str) and re.fullmatch(r"[0-9a-f]{40}", snapshot)):
                for row in declared:
                    original = row["path"]
                    retained = original + ".txt" if original.endswith(".lean") else original
                    check(name, retained, row["sha256"], row["bytes"],
                          historical=original if retained != original else None,
                          snapshot=snapshot if original == "README.md" else None)
                schema = "frozen paired-end source and historical document identities"
            else:
                schema = "unsupported"
        elif isinstance(value, dict) and isinstance(value.get("files"), list):
            for row in value["files"]:
                check(name, row["path"], row.get("sha256"), row.get("bytes"))
            schema = "repository file hash list"
        elif (isinstance(value, dict) and isinstance(value.get("source_files"), dict)
              and value["source_files"]
              and all(isinstance(row, dict) and isinstance(row.get("sha256"), str)
                      and re.fullmatch(r"[0-9a-f]{64}", row["sha256"])
                      for row in value["source_files"].values())):
            for target, row in value["source_files"].items():
                check(name, target, row["sha256"], row.get("bytes"), role="source",
                      snapshot=value.get("source_commit"))
            schema = "source file identity map"
        elif (isinstance(value, dict) and isinstance(value.get("sources"), dict)
              and value["sources"]
              and all(isinstance(row, dict) and isinstance(row.get("path"), str)
                      and isinstance(row.get("sha256"), str)
                      and re.fullmatch(r"[0-9a-f]{64}", row["sha256"])
                      for row in value["sources"].values())):
            for label, row in value["sources"].items():
                check(name, row["path"], row["sha256"], row.get("bytes"), role="named-source:" + label,
                      snapshot=value.get("verified_source_commit"))
            schema = "named source identity map"
        elif isinstance(value, dict) and value.get("schema") == "p196-publication16-packet-v1":
            # This intake packet records Git blob IDs rather than SHA-256 file
            # identities. Cross-check both against the named canonical receipt;
            # neither the packet nor this integrity check is a new Lean build.
            modules = value.get("modules")
            gate_name = value.get("canonical_gate_report", "")
            if not isinstance(gate_name, str):
                gate_name = ""
            gate_path = ROOT / Path(name).parent / gate_name
            gate = (json.loads(gate_path.read_text())
                    if isinstance(gate_name, str) and Path(gate_name).name == gate_name
                    and gate_path.is_file() else {})
            if not isinstance(gate, dict):
                gate = {}
            valid_modules = (isinstance(modules, list) and bool(modules)
                             and all(isinstance(m, dict)
                                     and isinstance(m.get("module"), str)
                                     and re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", m["module"])
                                     and isinstance(m.get("git_blob"), str)
                                     and re.fullmatch(r"[0-9a-f]{40}", m["git_blob"])
                                     and isinstance(m.get("endpoints"), list) and m["endpoints"]
                                     and all(isinstance(e, str) and e for e in m["endpoints"])
                                     for m in modules))
            endpoints = [e for m in modules for e in m["endpoints"]] if valid_modules else []
            hashes = gate.get("source_modules_sha256", {})
            if not isinstance(hashes, dict):
                hashes = {}
            audits = gate.get("endpoint_audits", {})
            observed = {e for project in (audits.values() if isinstance(audits, dict) else [])
                        if isinstance(project, dict) and isinstance(project.get("observed_axioms"), dict)
                        for e in project["observed_axioms"]}
            groups = value.get("groups", {})
            valid_groups = (isinstance(groups, dict) and bool(groups)
                            and all(isinstance(g, dict)
                                    and isinstance(g.get("modules"), int)
                                    and isinstance(g.get("endpoints"), int)
                                    for g in groups.values()))
            valid = (valid_modules and valid_groups
                     and value.get("source_count") == len(modules) == len({m["module"] for m in modules})
                     and value.get("audited_endpoint_count") == len(endpoints) == len(set(endpoints))
                     and sum(g["modules"] for g in groups.values()) == len(modules)
                     and sum(g["endpoints"] for g in groups.values()) == len(endpoints)
                     and set(endpoints) <= observed
                     and isinstance(gate.get("source_commit"), str)
                     and re.fullmatch(r"[0-9a-f]{40}", gate["source_commit"])
                     and all(isinstance(hashes.get(m["module"]), str)
                             and re.fullmatch(r"[0-9a-f]{64}", hashes[m["module"]]) for m in modules))
            if valid:
                for module in modules:
                    check(name, "lean/" + module["module"].replace(".", "/") + ".lean",
                          hashes[module["module"]], role="intake-source",
                          snapshot=gate["source_commit"], expected_git_blob=module["git_blob"])
                check(name, gate_name, role="canonical-gate-record")
                schema = "intake Git blobs, source hashes and endpoint correspondence"
            else:
                schema = "unsupported"
        elif isinstance(value, dict) and value.get("schema") in {
                "p196-labelled21-query-source-manifest-v1",
                "p196-labelled21-query-assignments-publication-v1"}:
            parent = ROOT / Path(name).parent
            historical = parent.name == "source_history"
            folder = parent.parent if historical else parent
            def packet(filename):
                path = folder / filename
                return json.loads(path.read_text()) if path.is_file() else {}
            publication, intake, gate = (packet("publication_manifest.json"),
                                        packet("source_manifest.json"), packet("verification.json"))
            old_publication = packet("source_history/attempt_0001_publication_manifest.json")
            old_intake = packet("source_history/attempt_0001_source_manifest.json")
            failure = packet("source_history/attempt_0001_failure.json")
            recovery = packet("source_recovery.json")
            entries, old_entries = publication.get("modules", []), old_publication.get("modules", [])
            dependencies = publication.get("canonical_dependencies", [])
            project = "Actual196TwentyOneQueryAssignments"
            def identity(entry, path_required=False):
                return (isinstance(entry, dict) and isinstance(entry.get("module"), str)
                        and (not path_required or entry.get("path")
                             == "lean/" + entry["module"].replace(".", "/") + ".lean")
                        and isinstance(entry.get("source_sha256"), str)
                        and re.fullmatch(r"[0-9a-f]{64}", entry["source_sha256"])
                        and isinstance(entry.get("git_blob"), str)
                        and re.fullmatch(r"[0-9a-f]{40}", entry["git_blob"]))
            valid = (publication.get("schema") == old_publication.get("schema")
                     == "p196-labelled21-query-assignments-publication-v1"
                     and intake.get("schema") == old_intake.get("schema") == "p196-labelled21-query-source-manifest-v1"
                     and publication.get("project") == old_publication.get("project") == project
                     and isinstance(entries, list) and bool(entries)
                     and intake.get("modules") == entries and old_intake.get("modules") == old_entries
                     and isinstance(old_entries, list) and len(old_entries) == len(entries)
                     and all(identity(e, True) and isinstance(e.get("endpoints"), list)
                             and all(isinstance(p, str) for p in e["endpoints"]) for e in entries + old_entries)
                     and isinstance(dependencies, list) and bool(dependencies)
                     and all(identity(e) for e in dependencies)
                     and old_publication.get("canonical_dependencies") == dependencies
                     and publication.get("source_count") == old_publication.get("source_count") == len(entries)
                     and publication.get("registry_path") == old_publication.get("registry_path")
                     == "lean/registry.d/" + project + ".json"
                     and isinstance(publication.get("registry_sha256"), str)
                     and re.fullmatch(r"[0-9a-f]{64}", publication["registry_sha256"])
                     and old_publication.get("registry_sha256") == publication["registry_sha256"]
                     and gate.get("status") == "passed"
                     and all(gate.get("phases", {}).get(p, {}).get("status") == "passed"
                             for p in ("rules", "build", "kernel_replay", "axioms"))
                     and (not historical or Path(name).name in {
                         "attempt_0001_publication_manifest.json", "attempt_0001_source_manifest.json"}))
            if valid:
                owned = {e["module"] for e in entries}
                old = {e["module"]: e for e in old_entries}
                endpoints = {p: e["module"] for e in entries for p in e["endpoints"]}
                pins = {e["module"]: e["source_sha256"] for e in dependencies}
                registry_path = ROOT / publication["registry_path"]
                registry = json.loads(registry_path.read_text()).get(project, {}) if registry_path.is_file() else {}
                audit = gate.get("endpoint_audits", {}).get(project, {})
                observed = audit.get("observed_axioms", {})
                repair = publication.get("proof_repair", {})
                repaired = "P196.FoldedDFAMonitor.TwentyOneStateLowerBound.QueryAssignments"
                recovered = recovery.get("sources", [])
                valid = (len(owned) == len(entries) == len(old) and set(old) == owned
                         and repaired in owned and len(pins) == len(dependencies)
                         and intake.get("direct_dependency_source_pin") == old_intake.get("direct_dependency_source_pin") == pins
                         and not owned & set(pins)
                         and len(endpoints) == sum(len(e["endpoints"]) for e in entries)
                         and publication.get("audited_endpoint_count") == old_publication.get("audited_endpoint_count") == len(endpoints)
                         and set(observed) == set(endpoints) == set(audit.get("requested", []))
                         and all(isinstance(a, list) and set(a) <= {"propext", "Classical.choice", "Quot.sound"}
                                 for a in observed.values())
                         and registry.get("endpoint_modules") == endpoints
                         and set(registry.get("modules", [])) == owned
                         and len(registry.get("endpoints", [])) == len(endpoints)
                         and set(registry.get("endpoints", [])) == set(endpoints)
                         and all(gate.get("source_modules_sha256", {}).get(e["module"]) == e["source_sha256"]
                                 for e in entries + dependencies)
                         and all(old[e["module"]]["endpoints"] == e["endpoints"] for e in entries)
                         and repair == intake.get("proof_repair")
                         and repair.get("statement_change") is False
                         and repair.get("failed_run") == failure.get("run_id")
                         and failure.get("failure_module") == repaired and failure.get("full_gate") == "FAIL"
                         and failure.get("main_published") is False
                         and isinstance(recovered, list) and len(recovered) == len(old)
                         and all(isinstance(e, dict) for e in recovered)
                         and {e.get("module") for e in recovered} == owned
                         and all(isinstance(e, dict) and e.get("module") in old
                                 and e.get("sha256") == old[e["module"]]["source_sha256"]
                                 and e.get("git_blob") == old[e["module"]]["git_blob"] for e in recovered))
                for entry in entries:
                    prior = old[entry["module"]]
                    if entry["module"] == repaired:
                        valid = (valid and repair.get("before_sha256") == prior["source_sha256"]
                                 and repair.get("after_sha256") == entry["source_sha256"])
                    else:
                        valid = valid and entry == prior
            if valid:
                selected = old_entries if historical else entries
                for entry in selected:
                    target, original_path, role = entry["path"], None, "canonical-query-source"
                    if historical and entry["module"] == repaired:
                        target = (folder / "source_history/QueryAssignments_a538_oom.lean.txt").relative_to(ROOT).as_posix()
                        original_path, role = entry["path"], "retained-failed-source"
                    check(name, target, entry["source_sha256"], expected_git_blob=entry["git_blob"],
                          historical=original_path, role=role)
                for dependency in dependencies:
                    check(name, "lean/" + dependency["module"].replace(".", "/") + ".lean",
                          dependency["source_sha256"], expected_git_blob=dependency["git_blob"],
                          role="canonical-dependency-comparison")
                check(name, publication["registry_path"], publication["registry_sha256"], role="recorded-registry")
                namespace = recovery.get("namespace_repair", {})
                digest = namespace.get("old_sha256")
                valid = (isinstance(digest, str) and bool(re.fullmatch(r"[0-9a-f]{64}", digest))
                         and namespace.get("new_sha256") == old[repaired]["source_sha256"])
                if valid:
                    check(name, (folder / "source_history/QueryAssignments_before_namespace_fix.lean.txt").relative_to(ROOT).as_posix(),
                          digest, historical="pre-namespace-fix QueryAssignments.lean", role="retained-pre-repair-source")
            schema = (("historical failed query intake and retained source identities" if historical else
                       "canonical query assignments, dependency pins and endpoint correspondence")
                      if valid else "unsupported")

        elif isinstance(value, dict) and value.get("schema") in {
                "p196-universal-state-canonical-intake-v1",
                "p196-universal-state-constraint-publication-v1"}:
            folder = ROOT / Path(name).parent
            def packet(filename):
                path = folder / filename
                return json.loads(path.read_text()) if path.is_file() else {}
            intake, publication, gate = (packet("source_manifest.json"),
                                        packet("publication_manifest.json"), packet("verification.json"))
            entries = publication.get("modules", [])
            sources = intake.get("sources", [])
            dependencies = intake.get("direct_dependency_source_pin", {})
            valid = (intake.get("schema") == "p196-universal-state-canonical-intake-v1"
                     and publication.get("schema") == "p196-universal-state-constraint-publication-v1"
                     and publication.get("project") == "Actual196UniversalStateConstraint"
                     and gate.get("status") == "passed"
                     and isinstance(entries, list) and bool(entries)
                     and isinstance(sources, list) and len(sources) == len(entries)
                     and publication.get("source_count") == intake.get("source_count") == len(entries)
                     and all(isinstance(e, dict) and isinstance(e.get("module"), str)
                         and isinstance(e.get("source_sha256"), str)
                         and re.fullmatch(r"[0-9a-f]{64}", e["source_sha256"])
                         and isinstance(e.get("git_blob"), str) and re.fullmatch(r"[0-9a-f]{40}", e["git_blob"])
                         and isinstance(e.get("endpoints"), list)
                         and all(isinstance(endpoint, str) for endpoint in e["endpoints"]) for e in entries)
                     and all(isinstance(e, dict) and isinstance(e.get("path"), str)
                         and isinstance(e.get("sha256"), str)
                         and isinstance(e.get("imports"), list)
                         and all(isinstance(module, str) for module in e["imports"]) for e in sources)
                     and isinstance(dependencies, dict) and bool(dependencies)
                     and all(isinstance(module, str) and isinstance(digest, str)
                         and re.fullmatch(r"[0-9a-f]{64}", digest) for module, digest in dependencies.items()))
            if valid:
                paths = {"lean/" + e["module"].replace(".", "/") + ".lean": e["source_sha256"] for e in entries}
                endpoints = [endpoint for e in entries for endpoint in e["endpoints"]]
                observed = gate.get("endpoint_audits", {}).get("Actual196UniversalStateConstraint", {}).get("observed_axioms", {})
                valid = (len(paths) == len(entries)
                         and paths == {e["path"]: e["sha256"] for e in sources}
                         and len(endpoints) == len(set(endpoints))
                         and publication.get("audited_endpoint_count") == intake.get("endpoint_count") == len(endpoints)
                         and set(endpoints) == set(observed)
                         and set(dependencies) == {module for e in sources for module in e["imports"]}
                         and all(gate.get("source_modules_sha256", {}).get(e["module"]) == e["source_sha256"] for e in entries)
                         and all(gate.get("source_modules_sha256", {}).get(module) == digest for module, digest in dependencies.items())
                         and intake.get("registry_path") == "lean/registry.d/Actual196UniversalStateConstraint.json")
            if valid:
                for entry in entries:
                    check(name, "lean/" + entry["module"].replace(".", "/") + ".lean", entry["source_sha256"],
                          snapshot=gate.get("source_commit"), expected_git_blob=entry["git_blob"], role="canonical-intake-source")
                for module, digest in dependencies.items():
                    check(name, "lean/" + module.replace(".", "/") + ".lean", digest,
                          snapshot=gate.get("source_commit"), role="canonical-dependency-comparison")
                check(name, intake["registry_path"], role="recorded-registry")
            schema = "universal-state source, publication, dependency and endpoint correspondence" if valid else "unsupported"
        elif isinstance(value, dict) and value.get("schema") == "p196-compact21-negative-sources-v1":
            entries = value.get("sources", [])
            source_path = ROOT / Path(name).parent / "source_manifest.json"
            intake = json.loads(source_path.read_text()) if source_path.is_file() else {}
            current = {entry["path"]: entry for entry in intake.get("sources", [])}
            mapping = value.get("endpoint_modules", {})
            valid = (isinstance(entries, list) and bool(entries)
                     and isinstance(mapping, dict)
                     and all(isinstance(e, dict) and isinstance(e.get("path"), str)
                         and e["path"].startswith("research/lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/")
                         and isinstance(e.get("sha256"), str) and re.fullmatch(r"[0-9a-f]{64}", e["sha256"])
                         and isinstance(e.get("bytes"), int) and e["bytes"] >= 0 for e in entries)
                     and len({e["path"] for e in entries}) == len(entries))
            if valid:
                for entry in entries:
                    target = entry["path"].removeprefix("research/")
                    canonical = current.get(target, {})
                    module = target.removeprefix("lean/").removesuffix(".lean").replace("/", ".")
                    endpoints = mapping.get(module)
                    valid = (valid and canonical.get("module") == module
                             and entry["sha256"] in {canonical.get("source_sha256"), canonical.get("recovered_source_sha256")}
                             and isinstance(endpoints, list) and bool(endpoints)
                             and set(endpoints) <= set(canonical.get("endpoints", [])))
                    check(name, target, entry["sha256"], entry["bytes"], historical=entry["path"],
                          snapshot=COMPACT21_RECOVERY_SOURCE, role="original-negative-source")
                check(name, "certificate.json", value["certificate_sha256"], role="frozen-input")
                check(name, "reproduction/actual196_twenty_one_recovery_41ada/generate_negative_sources.py",
                      value["generator_sha256"], snapshot=COMPACT21_RECOVERY_SOURCE,
                      role="original-negative-generator")
            schema = "historical generated negatives and exact pre-repair source identities" if valid else "unsupported"
        elif isinstance(value, dict) and value.get("schema") in {
                "p196-generic20-canonical-publication-v1", "p196-canonical-generic20-intake-v1",
                "p196-canonical-boolean-certificate-publication-v1",
                "p196-canonical-boolean-certificate-intake-v1",
                "p196-native-samples-canonical-source-manifest-v1",
                "p196-compact21-recovered-sources-v1",
                "p196-source-publication-manifest-v1"}:
            boolean = value["schema"].startswith("p196-canonical-boolean-certificate-")
            native = value["schema"] in {"p196-native-samples-canonical-source-manifest-v1",
                                         "p196-source-publication-manifest-v1"}
            compact21 = (value["schema"] == "p196-compact21-recovered-sources-v1"
                         or value.get("project") == "Actual196TwentyOneStateLowerBound")
            repaired = boolean or native or compact21
            publication = (value["schema"].endswith("-publication-v1")
                           or value["schema"] == "p196-source-publication-manifest-v1")
            entries = value.get("modules" if publication else "sources", [])
            count = value.get("source_count" if publication else "module_count")
            sha_key = "source_sha256" if publication or repaired else "staged_source_sha256"
            gate_path = ROOT / Path(name).parent / "verification.json"
            gate = json.loads(gate_path.read_text()) if gate_path.is_file() else {}
            valid = (isinstance(entries, list) and bool(entries) and count == len(entries)
                     and all(isinstance(e, dict) and isinstance(e.get("module"), str)
                             and e.get("path") == "lean/" + e["module"].replace(".", "/") + ".lean"
                             and isinstance(e.get(sha_key), str)
                             and re.fullmatch(r"[0-9a-f]{64}", e[sha_key]) for e in entries)
                     and len({e["module"] for e in entries}) == count
                     and (not (publication or repaired) or all(isinstance(e.get("git_blob"), str)
                          and re.fullmatch(r"[0-9a-f]{40}", e["git_blob"]) for e in entries)))
            if repaired and valid:
                valid = (gate.get("status") == "passed"
                         and all(gate.get("source_modules_sha256", {}).get(e["module"]) == e[sha_key]
                                 for e in entries)
                         and (publication or all(isinstance(e.get("endpoints"), list)
                              and all(isinstance(endpoint, str) for endpoint in e["endpoints"])
                              for e in entries)))
            if not valid:
                schema = "unsupported"
            else:
                for entry in entries:
                    check(name, entry["path"], entry[sha_key], entry.get("source_bytes"), role="canonical-intake-source",
                          snapshot=gate.get("source_commit"), expected_git_blob=entry.get("git_blob"))
                    if repaired and not publication:
                        if entry.get("local_verification_receipt"):
                            check(name, entry["local_verification_receipt"], entry["local_verification_receipt_sha256"],
                                  role="retained-local-receipt")
                    elif not publication:
                        check(name, entry["staged_receipt"], entry["local_receipt_sha256"],
                              historical=entry["local_receipt"], role="historical-local-receipt")
                        receipt_path = ROOT / entry["staged_receipt"]
                        receipt = json.loads(receipt_path.read_text()) if receipt_path.is_file() else {}
                        source_path = ROOT / entry["path"]
                        raw = source_path.read_bytes() if source_path.is_file() else b""
                        if hashlib.sha256(raw).hexdigest() != entry[sha_key]:
                            retained = historical_organization.bound_bytes(
                                name, entry["path"], "original-import-identity", entry["path"],
                                entry[sha_key], entry.get("source_bytes"), entry.get("git_blob"))
                            if retained is not None:
                                raw = retained
                        delta = value.get("only_source_delta", {})
                        changed = entry["module"] == delta.get("module")
                        if changed:
                            old, new = delta["old_import"].encode(), delta["new_import"].encode()
                            lines = raw.splitlines(keepends=True)
                            occurrences = sum(line.rstrip(b"\r\n") == new for line in lines)
                            original = b"".join(old + line[len(new):] if line.rstrip(b"\r\n") == new else line
                                                for line in lines)
                        else:
                            occurrences, original = 1, raw
                        original_digest = hashlib.sha256(original).hexdigest()
                        consistent = (occurrences == 1 and bool(raw)
                                      and original_digest == entry["original_verified_source_sha256"]
                                      and receipt.get("module") == entry["module"]
                                      and receipt.get("source_sha256") == entry["original_verified_source_sha256"]
                                      and receipt.get("compiled_olean_sha256") == entry["original_verified_object_sha256"]
                                      and entry.get("source_changed") is changed
                                      and entry.get("proof_bytes_changed") is False)
                        rows.append({"manifest": name, "declared_path": entry["path"],
                                     "resolved_path": entry["path"], "role": "original-import-identity",
                                     "status": "verified-import-port" if consistent else "digest-mismatch",
                                     "expected_original_sha256": entry["original_verified_source_sha256"],
                                     "recovered_original_sha256": original_digest,
                                     "detail": "Checks the original receipt identity and the declared import-only port in memory. No missing source/object is written or new build claimed."})
                if publication:
                    check(name, "source_manifest.json", value["source_manifest_sha256"] if repaired
                          else value["original_staging_manifest_sha256"], role="original-intake-manifest")
                    intake_path = ROOT / Path(name).parent / "source_manifest.json"
                    intake = json.loads(intake_path.read_text()) if intake_path.is_file() else {}
                    same_sources = (not repaired or {(e["module"], e[sha_key], e.get("git_blob")) for e in entries}
                                    == {(e["module"], e["source_sha256"], e.get("git_blob"))
                                        for e in intake.get("sources", [])})
                    publication_valid = (same_sources and value.get("audited_endpoint_count") == intake.get("endpoint_count"))
                    if native or compact21:
                        pins_digest = value.get("existing_dependency_pins_sha256")
                        publication_valid = (publication_valid and value.get("project") == (
                                                 "Actual196TwentyOneStateLowerBound" if compact21 else "Actual196NativeSamples")
                                             and isinstance(pins_digest, str)
                                             and bool(re.fullmatch(r"[0-9a-f]{64}", pins_digest)))
                        if publication_valid:
                            check(name, "canonical_dependency_pins.json", pins_digest,
                                  role="canonical-dependency-manifest")
                    schema = ("canonical module hashes and original intake manifest"
                              if publication_valid else "unsupported")
                else:
                    expected_endpoints = {endpoint: e["module"] for e in entries
                                          for endpoint in e["endpoints" if repaired else "audited_endpoints"]}
                    observed = {e for project in gate.get("endpoint_audits", {}).values()
                                for e in project.get("observed_axioms", {})}
                    scope_valid = ((compact21 or expected_endpoints == value.get("endpoint_modules"))
                                   and value.get("endpoint_count") == len(expected_endpoints)
                                   and set(expected_endpoints) <= observed)
                    comparison_path = ROOT / Path(name).parent / "canonical_source_comparison.json"
                    comparison = json.loads(comparison_path.read_text()) if comparison_path.is_file() else {}
                    for dependency in comparison.get("sources", []):
                        check(name, dependency["canonical_path"], dependency["source_sha256"], dependency["bytes"],
                              snapshot=comparison.get("main_commit"), expected_git_blob=dependency["canonical_blob"],
                              role="canonical-dependency-comparison")
                    if native or compact21:
                        if compact21:
                            check(name, "certificate.json", value["certificate_sha256"], role="frozen-input")
                        pins_path = ROOT / Path(name).parent / "canonical_dependency_pins.json"
                        pins = json.loads(pins_path.read_text()) if pins_path.is_file() else {}
                        dependencies = pins.get("existing_certificate_closure", [])
                        direct = pins.get("direct_imports", [])
                        pins_valid = ((compact21 or pins.get("schema") == "p196-native-samples-existing-canonical-dependencies-v1")
                                      and isinstance(dependencies, list) and bool(dependencies)
                                      and all(isinstance(d, dict) and isinstance(d.get("module"), str)
                                          and d.get("path") == "lean/" + d["module"].replace(".", "/") + ".lean"
                                          and isinstance(d.get("source_sha256"), str)
                                          and re.fullmatch(r"[0-9a-f]{64}", d["source_sha256"])
                                          and isinstance(d.get("git_blob"), str)
                                          and re.fullmatch(r"[0-9a-f]{40}", d["git_blob"]) for d in dependencies)
                                      and isinstance(direct, list) and (compact21 or bool(direct))
                                      and all(isinstance(module, str) for module in direct))
                        if pins_valid:
                            names = {d["module"] for d in dependencies}
                            pins_valid = len(names) == len(dependencies) and set(direct) <= names
                            for dependency in dependencies:
                                check(name, dependency["path"], dependency["source_sha256"],
                                      snapshot=pins.get("known_verified_source_commit"),
                                      expected_git_blob=dependency["git_blob"], role="canonical-dependency-comparison")
                        scope_valid = (scope_valid and pins_valid
                                       and len(expected_endpoints) == sum(len(e["endpoints"]) for e in entries))
                        schema = ("canonical compact21 sources, endpoints and pinned dependencies" if compact21 else
                                  "canonical native-sample sources, endpoints and pinned dependencies") if scope_valid else "unsupported"
                    elif boolean:
                        comparison_path = ROOT / Path(name).parent / "canonical_dependency_equivalence.json"
                        comparison = json.loads(comparison_path.read_text()) if comparison_path.is_file() else {}
                        dependencies = value.get("canonical_dependencies", [])
                        scope_valid = (scope_valid and dependencies == comparison.get("dependencies")
                                       and len(expected_endpoints) == sum(len(e["endpoints"]) for e in entries))
                        for dependency in dependencies:
                            check(name, dependency["canonical_path"], dependency["canonical_source_sha256"],
                                  snapshot=dependency.get("canonical_ref"),
                                  expected_git_blob=dependency["canonical_git_blob"], role="canonical-dependency-comparison")
                        schema = "canonical repaired sources, endpoints and dependency identities" if scope_valid else "unsupported"
                    else:
                        schema = "canonical import port and retained original receipts" if scope_valid else "unsupported"
        elif name == "reports/research/W20Joint44/precompile-manifest.json":
            # The original generator used scratch names. Retain that manifest
            # and validate the exact emitted source and frozen input now kept
            # in the published package; no generation or compilation occurs.
            check(name, "lean/P196/W20ScalarT240/Row239JointCertificate.lean",
                  value["source_sha256"], historical=value["source"], role="generated-source")
            check(name, "input-row239.json", value["input_sha256"],
                  historical="row239-certificate.json", role="frozen-input")
            schema = "historical precompile source and frozen input"
        elif name == "research/checkpoints/494839-w20-reset-reuse/manifest.json":
            targets = {
                "P196/EvenPeriodAffineReset/Core.lean": "Core.lean.txt",
                "P196/W20ScalarT240/PhaseCharge.lean": "PhaseCharge.lean.txt",
                "PhaseCharge.original.lean": "../494839-w20-charge/PhaseCharge.lean.txt",
            }
            declared = {key for key, digest in value.items()
                        if isinstance(digest, str) and re.fullmatch(r"[0-9a-f]{64}", digest)}
            if declared == set(targets):
                for target, retained in targets.items():
                    check(name, retained, value[target], historical=target, role="retained-draft-source")
                schema = "historical reset replacement and original source identities"
            else:
                schema = "unsupported"
        elif name == "research/checkpoints/494839-w20-support/manifest.json":
            check(name, "ChargeSupport.lean.txt", value["source_sha256"], role="retained-draft-source")
            check(name, "Paths.lean.txt", value["paths_source_sha256"], role="retained-established-dependency")
            check(name, value["phase_charge_source"], role="current-dependency-path")
            schema = "historical row-support source and established dependency"
        elif name == "reports/research/W20ScalarT240PhaseMass/isolated-manifest.json":
            # Original names are ZIP members; the final key is a fingerprint
            # of a separate dependency archive. Preserve the source manifest.
            review = json.loads((ROOT / Path(name).parent / "source-review.json").read_text())
            snapshot = review.get("original_commit", "")
            if (not re.fullmatch(r"[0-9a-f]{40}", snapshot)
                    or not all(isinstance(v, str) and re.fullmatch(r"[0-9a-f]{64}", v)
                               for v in value.values())):
                schema = "unsupported"
            else:
                prefix = "research/checkpoints/4363-w20-t240/receipts/"
                archive_path = prefix + "phase-mass-verified.zip"
                saved = subprocess.run(["git", "show", snapshot + ":" + archive_path], cwd=ROOT, capture_output=True)
                archive = None
                if saved.returncode == 0:
                    try:
                        archive = zipfile.ZipFile(io.BytesIO(saved.stdout))
                    except zipfile.BadZipFile:
                        pass
                declared = {k: v for k, v in value.items() if k != "base_closure_archive_sha256"}
                declared["phase-mass-manifest.json"] = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
                for target, expected in declared.items():
                    row = {"manifest": name, "declared_path": target, "role": "historical-archive-member",
                           "snapshot_commit": snapshot, "snapshot_path": archive_path, "archive_member": target,
                           "expected_sha256": expected, "resolved_path": ""}
                    if archive is None or target not in archive.namelist():
                        row.update(status="missing", detail="Fetch the pinned original commit; its declared historical ZIP member must be present.")
                    else:
                        payload = archive.read(target)
                        digest = hashlib.sha256(payload).hexdigest()
                        row.update(bytes=len(payload), actual_sha256=digest,
                                   archive_sha256=hashlib.sha256(saved.stdout).hexdigest(),
                                   status="verified-historical-archive" if digest == expected else "digest-mismatch",
                                   detail="Exact member read from a pinned Git archive; historical byte identity is not a current build receipt.")
                    rows.append(row)
                if archive is not None:
                    archive.close()
                dependency_path = prefix + "mass-verified-closure.zip"
                dependency = subprocess.run(["git", "show", snapshot + ":" + dependency_path], cwd=ROOT, capture_output=True)
                expected = value["base_closure_archive_sha256"]
                digest = hashlib.sha256(dependency.stdout).hexdigest()
                rows.append({"manifest": name, "declared_path": "base_closure_archive_sha256",
                             "role": "historical-dependency-archive", "snapshot_commit": snapshot,
                             "snapshot_path": dependency_path, "resolved_path": "",
                             "expected_sha256": expected, "actual_sha256": digest,
                             "bytes": len(dependency.stdout),
                             "status": "missing" if dependency.returncode else ("verified-historical-git" if digest == expected else "digest-mismatch"),
                             "detail": "Dependency fingerprint checked against its exact pinned Git archive; no code is executed."})
                for original, retained in {"PhaseMass.lean": "OriginalPhaseMass.lean.txt",
                                           "phase-mass-verification.json": "isolated-verification.json",
                                           "phase-mass-export.json": "phase-mass-export.json"}.items():
                    check(name, retained, value[original], role="retained-isolated-copy")
                schema = "pinned historical archive members and dependency fingerprint"
        elif isinstance(value, dict) and value and all(isinstance(v, str) and re.fullmatch(r"[0-9a-f]{64}", v) for v in value.values()):
            for target, digest in value.items():
                check(name, target, digest)
            schema = "relative digest map"
        elif isinstance(value, dict) and isinstance(value.get("runs"), list):
            for row in value["runs"]:
                if "source" in row:
                    check(name, row["source"], row.get("source_sha256"), role="source")
                for key in ("file", "results"):
                    if key in row:
                        check(name, row[key], role="recorded-result")
                        if key == "results" and "results_key" in row and rows[-1]["status"] == "present":
                            retained = json.loads((ROOT / rows[-1]["resolved_path"]).read_text())
                            rows[-1]["json_key"] = row["results_key"]
                            rows[-1]["role"] = "recorded-result-member"
                            if row["results_key"] not in retained:
                                rows[-1].update(status="missing", detail="Consolidated result file exists, but the declared member is absent.")
            for target in value.get("prior_art", []):
                # A prior-art citation has no digest. Keep the original name
                # and require an existing file at its recorded destination.
                check(name, moved_documents.get(target, target), role="prior-art")
                rows[-1]["declared_path"] = target
            schema = "run provenance and result paths"
        else:
            schema = "unsupported"
        manifests.append({"path": name, "schema": schema, "status": "inspected" if schema != "unsupported" else "needs-schema-review"})

    # Cross-check the recent checkpoint's stated model totals against its lane
    # summaries. These arithmetic checks preserve the distinct search predicates.
    checkpoint = ROOT / "calculation/new_structures/dynamics/repunit-quotients/repeatability-search/checkpoint.json"
    summary_checks = []
    if checkpoint.exists():
        value = json.loads(checkpoint.read_text())
        a = value["lane_summaries"]["research_synthesis"]
        b = value["lane_summaries"]["research_ancestry"]
        total = value["overall_synthesis_summary"]
        tests = {
            "models": (a["decimal_cases"] + b["constructive_cases"], total["models"]),
            "scoped_unsat": (a["unsat_scoped_cases"] + b["outcomes"]["UNSAT"], total["narrow_unsat"]),
            "unknown_timeouts": (a["unknown_timeout_cases"] + b["outcomes"]["UNKNOWN"], total["unknown_timeouts"]),
        }
        for key, (actual, recorded) in tests.items():
            summary_checks.append({"checkpoint": checkpoint.relative_to(ROOT).as_posix(), "field": key, "sum_of_lanes": actual, "recorded": recorded, "status": "consistent" if actual == recorded else "inconsistent"})

    failures = sum(row["status"] in {"missing", "digest-mismatch", "size-mismatch"} for row in rows)
    # A stale or absent generated-object receipt is not a passing manifest.
    # Require its existing deterministic checker to be run explicitly instead
    # of allowing changed inputs to inherit a green checkpoint gate.
    failures += sum(row["status"] in {"needs-schema-review", "failed", "generated-not-rerun"} for row in manifests)
    failures += sum(row["status"] == "inconsistent" for row in summary_checks)
    failures += len(structured_errors)
    failures += documentation.report["status"] == "failed"
    return {"schema_version": 1, "scope": "All tracked and nonignored JSON research manifests, retained source/result paths and declared file hashes; generated-object hashes separately identified. All JSON and JSONL data also receive a syntax check, excluding this generated audit itself and the exact separately reported historical failed native receipt markers.", "manifest_count": len(manifests), "file_record_count": len(rows), "status_counts": dict(sorted(Counter(row["status"] for row in rows).items())), "failure_count": failures, "manifests": manifests, "records": rows, "generated_objects": generated, "summary_checks": summary_checks, "structured_data": {"parsed_file_counts": dict(sorted(structured_counts.items())), "historical_empty_markers": historical_empty_markers, "errors": structured_errors}, "documentation_translation_provenance": documentation.report}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--verify-generated", action="store_true")
    args = parser.parse_args()
    result = run(args.verify_generated)
    if args.write:
        DATA.mkdir(parents=True, exist_ok=True)
        (DATA / "checkpoint_audit.json").write_text(json.dumps(result, indent=2) + "\n")
        buffer = io.StringIO()
        writer = csv.DictWriter(buffer, ["manifest", "declared_path", "resolved_path", "sha256", "status"], delimiter="\t", lineterminator="\n")
        writer.writeheader()
        for row in result["records"]:
            if row["status"] == "verified-historical-map":
                writer.writerow({"manifest": row["manifest"], "declared_path": row["declared_path"], "resolved_path": row["resolved_path"], "sha256": row["actual_sha256"], "status": row["status"]})
            elif (row["status"] == "verified-historical-git"
                  and (row.get("role") == "historical-checkpoint-document" or "relocation_snapshot" in row or row.get("historical_organization_binding"))):
                writer.writerow({"manifest": row["manifest"], "declared_path": row["declared_path"],
                                 "resolved_path": "git:" + row["snapshot_commit"] + ":" + row["snapshot_path"],
                                 "sha256": row["snapshot_sha256"], "status": row["status"]})
            elif row["status"] == "verified-historical-documentation":
                writer.writerow({"manifest": row["manifest"], "declared_path": row["declared_path"],
                                 "resolved_path": row["archive_path"] + "!" + row["archive_member"],
                                 "sha256": row["snapshot_sha256"], "status": row["status"]})
        (DATA / "frozen_source_map.tsv").write_text(buffer.getvalue())
    print(f"Manifests: {result['manifest_count']}; file records: {result['file_record_count']}; failures: {result['failure_count']}")
    print(json.dumps(result["status_counts"], sort_keys=True))
    print("Structured data: " + json.dumps(result["structured_data"]["parsed_file_counts"], sort_keys=True))
    provenance = result.get("documentation_translation_provenance", {})
    if provenance.get("status") == "failed":
        print(f"{provenance['path']}: documentation provenance error: {provenance['error']}")
    for row in result["structured_data"]["errors"]:
        print(f"{row['path']}:{row['line'] or ''}: structured-data parse error: {row['error']}")
    for row in result["manifests"]:
        if row["status"] == "generated-not-rerun":
            print(f"{row['path']}: generated-object receipt is absent or stale; rerun with --write --verify-generated")
        elif row["status"] == "needs-schema-review":
            print(f"{row['path']}: manifest schema or declared source/endpoint correspondence requires review")
    for row in result["records"]:
        if row["status"] in {"missing", "digest-mismatch", "size-mismatch"}:
            print(f"{row['manifest']}: {row['status']}: {row['declared_path']}")
    return 1 if result["failure_count"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
