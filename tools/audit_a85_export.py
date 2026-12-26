"""Check one exact historical A6 transport with its original read-only validator.

No objects or ledger entries are installed. This is retained-byte and current
source correspondence, not a new compiler or theorem acceptance.
"""
from __future__ import annotations
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import tempfile
import zipfile

PREFIX = "calculation/direct196_odd_overflow_5c8c/verification/publication_A85"
BINDING = {
    "manifest_path": PREFIX + "/original/A6.manifest.json",
    "manifest_sha256": "15bf3c147a4502a6e533c18ecfb3e73bf8c775b5ba72e84f059cc15e1bcc3bf1",
    "outer_path": PREFIX + "/original_workflow_artifact.zip",
    "outer_sha256": "d89a9fba9dc953c25de7db3d6960c500bd996f3e49d3f6f31212846a442c688c",
    "outer_bytes": 24978069,
    "inner_member": "original/A6.original.zip",
    "inner_bytes": 22153212,
    "pins_path": PREFIX + "/original/A6.restore_pins.original.json",
    "pins_sha256": "3ffce9813dee69bd126b7266fdc03954f0b03f3f942eb1bfdc358c74544df9cd",
    "helper_path": "calculation/x07_adaptive_collision/restore_accepted_objects.py",
    "helper_sha256": "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b",
    "source_count": 140, "file_count": 420, "selected_count": 16,
}


def _sha(raw):
    return hashlib.sha256(raw).hexdigest()


def _need(condition, message):
    if not condition:
        raise ValueError(message)


def _regular(root, relative):
    path = root / relative
    _need(path.is_file() and not path.is_symlink()
          and path.resolve().is_relative_to(root.resolve()),
          "Missing regular retained input: " + relative)
    return path.read_bytes()


def inspect_a85_export(name, value, records, *, root):
    """Recognize only the pinned A6 manifest; return None for every other file."""
    binding = BINDING
    if name != binding["manifest_path"]:
        return None
    result = {
        "path": name, "schema": "exact-original-A6-archive-and-current-source-identities",
        "status": "needs-schema-review", "compiler_acceptance_claimed": False,
        "canonical_acceptance_claimed": False, "proofs_rerun_by_this_review": False,
        "ledger_entries_created_or_modified": False, "errors": [],
    }
    try:
        raw = _regular(root, name)
        _need(_sha(raw) == binding["manifest_sha256"]
              and isinstance(value, dict) and json.loads(raw) == value,
              "Original A6 manifest bytes changed")
        pins_raw = _regular(root, binding["pins_path"])
        _need(_sha(pins_raw) == binding["pins_sha256"], "Original A6 restore pins changed")
        pins = json.loads(pins_raw)
        _need(pins["manifest_sha256"] == binding["manifest_sha256"]
              and pins["selected_modules"] == binding["selected_count"],
              "Original A6 manifest/selected scope binding differs")
        helper = _regular(root, binding["helper_path"])
        _need(_sha(helper) == binding["helper_sha256"], "Original read-only validator changed")
        # Execute the exact reviewed definitions, never its network/install main.
        # compile/exec avoids creating a repository __pycache__.
        namespace = {"__name__": "_pinned_a6_metadata_validation",
                     "__file__": str(root / binding["helper_path"])}
        exec(compile(helper, namespace["__file__"], "exec"), namespace)
        outer = _regular(root, binding["outer_path"])
        _need(len(outer) == binding["outer_bytes"]
              and _sha(outer) == binding["outer_sha256"], "Original A85 workflow ZIP changed")
        with zipfile.ZipFile(io.BytesIO(outer)) as archive:
            names = archive.namelist()
            _need(len(names) == len(set(names)), "Duplicate outer ZIP members")
            for member in names:
                path = PurePosixPath(member)
                mode = archive.getinfo(member).external_attr >> 16
                _need(not path.is_absolute() and ".." not in path.parts
                      and "\\" not in member and "\0" not in member
                      and (mode & 0o170000) != 0o120000, "Unsafe outer ZIP member")
            info = archive.getinfo(binding["inner_member"])
            _need(info.file_size == binding["inner_bytes"], "Original A6 ZIP size differs")
            inner = archive.read(binding["inner_member"])
        _need(_sha(inner) == pins["zip_sha256"], "Original nested A6 ZIP digest differs")
        for row in value["modules"]:
            _regular(root, "lean/" + row["module"].replace(".", "/") + ".lean")
        with tempfile.TemporaryDirectory(prefix="a6-metadata-") as directory:
            archive_path = Path(directory) / "original-A6.zip"
            archive_path.write_bytes(inner)
            # validate returns a proposed restore only. Never install its writes,
            # copy its ledger or call its command-line entry point.
            proposed_writes, ledger, receipt = namespace["validate"](archive_path, pins, root)
        _need(receipt["dependency_modules"] == binding["source_count"]
              and receipt["checked_files"] == binding["file_count"]
              and receipt["selected_modules"] == binding["selected_count"]
              and receipt["ledger_entries_created_or_modified"] is False
              and receipt["new_proof_acceptance_claimed"] is False,
              "Original closure/scope correspondence differs")
        _need(_sha(ledger) == pins["ledger_sha256"]
              and len(proposed_writes) == binding["file_count"] - binding["source_count"],
              "Original source/object/trace correspondence differs")
        pending = []
        for row in value["modules"]:
            for entry in row["files"]:
                pending.append({
                    "manifest": name, "module": row["module"],
                    "declared_path": entry["path"],
                    "resolved_path": binding["outer_path"] + "!"
                                     + binding["inner_member"] + "!" + entry["path"],
                    "role": "original-archive-source-object-trace",
                    "expected_sha256": entry["sha256"], "actual_sha256": entry["sha256"],
                    "expected_bytes": entry["bytes"], "bytes": entry["bytes"],
                    "status": "verified-archive-transport",
                    "original_selected_by_report": row.get("selected_by_report"),
                    "original_verification_status": row.get("verification_status"),
                    "original_reported_kernel_key": row.get("reported_kernel_key"),
                    "compiler_acceptance_claimed": False,
                })
        records.extend(pending)
        result.update(
            status="inspected-archive-metadata",
            recorded_source_commit=pins["source_commit"], recorded_run_id=pins["run_id"],
            original_report_sha256=pins["report_sha256"],
            original_ledger_sha256=pins["ledger_sha256"],
            original_selected_modules=binding["selected_count"],
            retained_dependency_modules=binding["source_count"],
            checked_archive_files=binding["file_count"],
            note="Exact original transport and current source correspondence only; "
                 "selected and unselected historical statuses are preserved. "
                 "No network, Lean, checker, object installation or ledger write occurred.",
        )
    except (OSError, ValueError, KeyError, TypeError, zipfile.BadZipFile) as error:
        result["errors"].append(str(error))
    return result
