"""Separate immutable checkpoint provenance from migrated current inputs.

The temporary view stays outside the repository. It does not restore permanent
compatibility modules or transfer Lean acceptance. Unlisted or edited manifests
use the physical current tree. Explicit frozen new files require their own exact
original source commit and unchanged current identity.
"""
from collections import Counter
from contextlib import nullcontext
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

from checkpoint_history import frozen_post_baseline_origins, post_baseline_origins
from historical_origins import HistoricalOrigins, historical_origin_sets, verify_source_tuples, original_git_context
from physical_migration import DEFAULT_MANIFEST, PhysicalMigration, git_blob, load_migration, repository_path

_GOOD = {"verified", "verified-historical-map", "verified-historical-git", "present"}
_COLLECTIONS = ("manifests", "records", "generated_objects", "summary_checks")
_SUMMARY = "calculation/new_structures/X07RenewalSearch20261221/checkpoint.json"
_PREVIOUS = "docs/audit/checkpoint_audit.json"
_OUTPUTS = {_PREVIOUS, "docs/audit/frozen_source_map.tsv"}
_GENERATED_FILES = ("verify.py", "model.py", "lat2.txt", "counterexample.json", "manifest.json")


def run_historical_organization_snapshot(root, output, requested_baseline, arguments):
    """Isolate the old fixed-snapshot pipeline; never emit a current pass.

    The caller must explicitly name the exact migration base. This reproduces
    the complete historical audit, unlike the selected-checkpoint adapter below.
    An external index ensures the original auditor's own git inventory contains
    only that immutable tree. Neither the current index nor sources are changed.
    """
    root, output = Path(root).resolve(), Path(output).resolve()
    if output == root or output.is_relative_to(root):
        raise ValueError("Historical audit output must be outside the repository")
    output.mkdir(parents=True, exist_ok=True)
    report = {"schema": 1, "status": "historical-context-required",
              "verification_scope": "historical-baseline-only",
              "current_source_acceptance_claimed": False,
              "compiler_acceptance_claimed": False, "canonical_acceptance_claimed": False,
              "errors": [], "scope": "The fixed earlier organization audit is not a current migration or native-proof gate."}
    code = 2
    try:
        migration = load_migration(root)
        if not migration.present:
            raise ValueError("An exact physical-migration record is required for a historical context")
        errors = migration.validate()
        if errors:
            raise ValueError("Physical migration validation failed: " + "; ".join(errors[:20]))
        baseline = migration.document["base_commit"]
        report["migration_baseline_commit"] = baseline
        if requested_baseline != baseline:
            raise ValueError("This fixed snapshot auditor cannot certify a migrated tree. Explicitly request --historical-context "
                             + baseline + " to reproduce only the immutable earlier pipeline.")
        if any(arg in {"--root", "--output", "--historical-context"} for arg in arguments):
            raise ValueError("Historical pipeline root, output and context are fixed by the adapter")
        inventory = _inventory(root)
        identities = _identities(root, inventory)
        manifest_bytes = (root / DEFAULT_MANIFEST).read_bytes()
        entries = migration.baseline_entries()
        script = "tools/audit_organization_snapshot.py"
        if script not in entries:
            raise ValueError("The pinned baseline does not contain the original snapshot auditor")
        with tempfile.TemporaryDirectory(prefix="p196-organization-history-", dir=root.parent) as directory:
            work = Path(directory)
            view = work / "source"
            view.mkdir()
            original = _build_historical_view(root, view, migration, entries, set())
            git_dir = subprocess.check_output(["git", "rev-parse", "--absolute-git-dir"],
                                              cwd=root, text=True).strip()
            env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", GIT_WORK_TREE=str(view),
                       GIT_DIR=git_dir, GIT_INDEX_FILE=str(work / "historical.index"))
            subprocess.run(["git", "read-tree", baseline], cwd=view, env=env,
                           check=True, capture_output=True)
            listed = subprocess.check_output(["git", "ls-files", "--cached", "--others",
                                               "--exclude-standard", "-z"], cwd=view, env=env)
            if {item.decode() for item in listed.split(b"\0") if item} != set(entries):
                raise ValueError("The historical pipeline inventory differs from its exact baseline")
            historical_output = output / "historical_pipeline"
            command = [sys.executable, "-B", str(view / script), "--root", str(view),
                       "--output", str(historical_output), *arguments]
            with (output / "historical_pipeline.log").open("wb") as log:
                process = subprocess.run(command, cwd=view, env=env, stdout=log, stderr=subprocess.STDOUT)
            report.update(status="historical-only", historical_exit_code=process.returncode,
                          historical_audit_status="passed" if process.returncode == 0 else "failed",
                          baseline_file_count=len(entries), original_auditor_identity=original[script],
                          migration_manifest_sha256=hashlib.sha256(manifest_bytes).hexdigest(),
                          historical_log_sha256=hashlib.sha256((output / "historical_pipeline.log").read_bytes()).hexdigest(),
                          historical_output="historical_pipeline/physical_source_audit.json")
        errors = _unchanged_inputs(root, migration, inventory, identities, manifest_bytes)
        if errors:
            raise ValueError("Current inputs changed during historical audit: " + "; ".join(errors))
        report["physical_migration_validation"] = "passed-before-and-after"
        code = process.returncode
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        report["errors"].append(str(error))
        report["status"] = "historical-context-rejected"
    (output / "historical_source_audit.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report, code


def _inventory(root):
    raw = subprocess.check_output(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"], cwd=root
    ).decode().split("\0")
    deleted = set(subprocess.check_output(
        ["git", "ls-files", "--deleted", "-z"], cwd=root
    ).decode().split("\0"))
    return sorted({p for p in raw if p and p not in deleted})


def _manifest(name):
    return name.lower().endswith(".json") and "manifest" in Path(name).name.lower()


def _identities(root, inventory):
    """Freeze physical inputs, including new manifests and their payloads."""
    result = {}
    for name in inventory:
        name = repository_path(name)
        path = root
        for component in Path(name).parts:
            path /= component
            if path.is_symlink():
                raise ValueError("Checkpoint input has a symbolic link component: " + name)
        if not path.is_file() or path.is_symlink() or not path.resolve().is_relative_to(root):
            raise ValueError("Checkpoint input is missing, symbolic, or outside the repository: " + name)
        metadata = path.stat()
        digest = hashlib.sha256()
        blob = hashlib.sha1(b"blob " + str(metadata.st_size).encode() + b"\0")
        with path.open("rb") as handle:
            for chunk in iter(lambda: handle.read(1024 * 1024), b""):
                digest.update(chunk)
                blob.update(chunk)
        after = path.stat()
        if (metadata.st_dev, metadata.st_ino, metadata.st_size, metadata.st_mtime_ns,
                metadata.st_ctime_ns) != (after.st_dev, after.st_ino, after.st_size,
                                         after.st_mtime_ns, after.st_ctime_ns):
            raise ValueError("Checkpoint input changed while its identity was measured: " + name)
        result[name] = {"sha256": digest.hexdigest(), "git_blob_sha1": blob.hexdigest(),
                        "bytes": metadata.st_size,
                        "mode": "100755" if metadata.st_mode & stat.S_IXUSR else "100644"}
    return result


def _historical_empty_marker_paths(migration, baseline, contexts, current):
    """Resolve only five pinned original receipt roles, within one source context."""
    from audit_historical_empty_start_markers import MARKERS
    result = {}
    for original, spec in MARKERS.items():
        base = spec.get("base", Path(original).parent.parent.as_posix())
        required = {original, base + "/MANIFEST.json", base + "/" + spec["failure"]}

        def bind(paths):
            if set(paths) != required or len(set(paths.values())) != len(required):
                raise ValueError("Incomplete or ambiguous empty-marker role binding: " + original)
            for old, name in paths.items():
                repository_path(old)
                repository_path(name)
                if name not in current:
                    raise ValueError("Missing physical empty-marker dependent file: " + name)
            name = paths[original]
            binding = {"original_name": original, "path_map": paths}
            if name in result and result[name] != binding:
                raise ValueError("Conflicting empty-marker source contexts: " + name)
            result[name] = binding

        if original in baseline:
            if not required.issubset(baseline):
                raise ValueError("The original empty-marker context lacks a pinned dependent file")
            bind({old: migration.resolve(old) for old in required})
        for context in contexts.values():
            if original not in context["paths"]:
                continue
            if not required.issubset(_post_context_entries(context)):
                raise ValueError("A post-baseline empty marker lacks its own source-context files")
            bind({old: _post_baseline_path(old, context, migration) for old in required})
            _release_post_context_entries(context)
    return result


def _structured_data(root, inventory, empty_marker_paths=None):
    """Parse actual physical data before any immutable-source view exists."""
    from audit_historical_empty_start_markers import inspect as inspect_empty_start_marker
    counts, errors, markers = Counter(), [], []
    for name in inventory:
        extension = Path(name).suffix.lower()
        if extension not in {".json", ".jsonl"}:
            continue
        line_number = None
        try:
            binding = (empty_marker_paths or {}).get(name, {})
            marker = inspect_empty_start_marker(name, root=root, **binding)
            if marker is not None:
                markers.append(marker)
                continue
            with (root / name).open(encoding="utf-8") as handle:
                if extension == ".json":
                    json.load(handle)
                else:
                    for line_number, line in enumerate(handle, 1):
                        if line.strip():
                            json.loads(line)
            counts[extension] += 1
        except (ValueError, UnicodeError, OSError) as error:
            errors.append({"path": name, "line": line_number, "error": str(error),
                           "verification_scope": "physical-current-tree"})
    return {"parsed_file_counts": dict(sorted(counts.items())), "errors": errors,
            "historical_empty_native_receipt_markers": markers}


def _failure(errors, structured=None):
    structured = structured or {"parsed_file_counts": {}, "errors": []}
    return {"schema_version": 2, "scope": "Physical migration validation failed; no historical reconstruction accepted.",
            "manifest_count": 0, "file_record_count": 0,
            "failure_count": len(errors) + len(structured["errors"]),
            "status_counts": {}, "manifests": [], "records": [], "generated_objects": [],
            "summary_checks": [], "structured_data": structured,
            "migration_errors": errors, "migration_validation": "failed"}


def _identity_bytes(raw, mode):
    return {"sha256": hashlib.sha256(raw).hexdigest(), "git_blob_sha1": git_blob(raw),
            "bytes": len(raw), "mode": mode}


def _explicit_historical(name, migration, baseline, current):
    """A per-file immutable policy is required; byte equality alone is not one.

    An unmoved historical receipt can declare an exact self-mapping with
    old_path == new_path. Directory names and neighboring receipts confer no
    historical policy on any other input.
    """
    row = migration.moves.get(name)
    if not row or row.get("reference_policy") != "historical" or name not in baseline:
        return False
    expected = baseline[name]["git_blob_sha1"]
    return (row["old_blob"] == row["new_blob"] == expected
            and current[migration.resolve(name)]["git_blob_sha1"] == expected)


def _post_context_entries(context):
    if context.get("entries") is None:
        with (original_git_context() if context.get("bounded_origin_context") else nullcontext()):
            context["entries"] = context["source"].baseline_entries()
    return context["entries"]


def _release_post_context_entries(context):
    # Multi-origin commits are reconstructed one at a time. The original
    # singular-context cache and every original byte check stay unchanged.
    if context.get("bounded_origin_context"):
        context["entries"] = None
        context["source"]._baseline = None


def _qualified_origin_contexts(root, migration, current, generated_manifest):
    """Keep every original manifest role, with a bounded per-commit tree."""
    index = HistoricalOrigins(migration.document)
    origins = index.bind_current(root, current)
    verify_source_tuples(root, index.rows())
    selected = set()
    for name, entries in origins.items():
        for origin in entries:
            if name == generated_manifest or origin["source_path"] == generated_manifest:
                raise ValueError("Generated inputs cannot gain post-baseline historical scope: " + name)
            if _manifest(origin["source_path"]):
                selected.add(origin["source_commit"])
    contexts = {}
    for commit in sorted(selected):
        source = PhysicalMigration(root, {"schema_version": 1, "base_commit": commit,
                                         "moves": [], "edits": []})
        contexts[commit] = {"source": source, "entries": None,
                            "paths": {}, "manifests": set(),
                            "bounded_origin_context": True}
    for name, entries in origins.items():
        for origin in entries:
            commit, old = origin["source_commit"], origin["source_path"]
            if commit not in contexts:
                continue
            context = contexts[commit]
            if old in context["paths"] and context["paths"][old] != name:
                raise ValueError("Conflicting qualified original manifest destination")
            context["paths"][old] = name
            if _manifest(old):
                context["manifests"].add(old)
    return contexts


def _post_baseline_contexts(root, migration, current, generated_manifest):
    """Bind each explicit frozen new file to its own actual original Git tree."""
    if "historical_origins" in migration.document:
        return _qualified_origin_contexts(root, migration, current, generated_manifest)
    contexts = {}
    for name, origin in frozen_post_baseline_origins(root, migration.document, current).items():
        commit = origin["source_commit"]
        if name == generated_manifest or origin["source_path"] == generated_manifest:
            raise ValueError("Generated inputs cannot gain post-baseline historical scope: " + name)
        if commit not in contexts:
            kind = subprocess.check_output(["git", "cat-file", "-t", commit], cwd=root).strip()
            if kind != b"commit":
                raise ValueError("Post-baseline source identity is not a commit: " + commit)
            source = PhysicalMigration(root, {"schema_version": 1, "base_commit": commit,
                                             "moves": [], "edits": []})
            contexts[commit] = {"source": source, "entries": source.baseline_entries(),
                                "paths": {}, "manifests": set()}
        context = contexts[commit]
        old = origin["source_path"]
        entry = context["entries"].get(old)
        if (entry is None or entry["kind"] != "blob"
                or entry["git_blob_sha1"] != origin["source_blob"]
                or entry["git_mode"] != origin["source_mode"]):
            raise ValueError("Post-baseline source tuple is absent from its exact commit: " + name)
        context["paths"][old] = name
        if _manifest(old):
            context["manifests"].add(old)
    return {commit: context for commit, context in contexts.items() if context["manifests"]}


def _post_baseline_original_path(name):
    """Normalize validator result locators, never provenance declaration paths."""
    if (not isinstance(name, str) or not name or "\0" in name or "\\" in name
            or name.startswith("/") or "" in name.split("/")):
        raise ValueError("Unsafe original-context result path: " + repr(name))
    parts = []
    for part in name.split("/"):
        if part == "..":
            if not parts:
                raise ValueError("Original-context reference escapes the repository: " + name)
            parts.pop()
        elif part != ".":
            parts.append(part)
    return repository_path("/".join(parts))


def _post_baseline_path(old, context, migration):
    old = _post_baseline_original_path(old)
    return context["paths"].get(old, migration.resolve(old))


def _build_post_baseline_view(root, view, context, migration, current, excluded):
    """Copy exact source bytes; matching current files are only a byte cache."""
    identities = {}
    for old, entry in sorted(context["entries"].items()):
        if old in excluded:
            continue
        repository_path(old)
        if (".git" in Path(old).parts or entry["kind"] != "blob"
                or entry["git_mode"] not in {"100644", "100755"}):
            raise ValueError("Unsupported post-baseline source-tree entry: " + old)
        name = _post_baseline_path(old, context, migration)
        now = current.get(name)
        same = (now is not None and now["git_blob_sha1"] == entry["git_blob_sha1"]
                and now["mode"] == entry["git_mode"])
        if same:
            raw = (root / name).read_bytes()
        else:
            raw = context["source"]._original_blob(
                old, {"old_blob": entry["git_blob_sha1"], "old_mode": entry["git_mode"]})
        if git_blob(raw) != entry["git_blob_sha1"]:
            raise ValueError("Post-baseline source changed while reconstructing: " + old)
        target = view / old
        target.parent.mkdir(parents=True, exist_ok=True)
        # Independent copies prevent a concurrent current-file edit from
        # changing the original context while the named validator reads it.
        target.write_bytes(raw)
        target.chmod(0o755 if entry["git_mode"] == "100755" else 0o644)
        identities[old] = _identity_bytes(raw, entry["git_mode"])
    git_dir = subprocess.check_output(["git", "rev-parse", "--absolute-git-dir"],
                                      cwd=root, text=True).strip()
    (view / ".git").write_text("gitdir: " + git_dir + "\n", encoding="utf-8")
    return identities


def _translate_post_baseline(result, commit, context, migration, current, reconstructed):
    """Keep original failures and source pins separate from current identities."""
    outputs = _OUTPUTS | {migration.resolve(path) for path in _OUTPUTS}
    for collection in _COLLECTIONS:
        for row in result[collection]:
            row.update(verification_scope="historical-post-baseline-only",
                       migration_baseline_commit=migration.document["base_commit"],
                       historical_source_commit=commit, historical_status=row["status"],
                       current_source_acceptance_claimed=False)
            original_role = row.get("manifest") or row.get("path")
            if original_role:
                row.setdefault("original_validator_path", original_role)
            for key in ("manifest", "path", "checkpoint"):
                if not row.get(key):
                    continue
                old = row[key]
                new = _post_baseline_path(old, context, migration)
                row["original_" + key] = old
                row[key] = new
                if old in reconstructed:
                    row[key + "_identity"] = {
                        "source": {"commit": commit, "path": old, **reconstructed[old]}}
                    if new in current and new not in outputs:
                        row[key + "_identity"]["current"] = {"path": new, **current[new]}
            resolved = row.get("resolved_path")
            if not resolved or resolved.startswith("git:"):
                continue
            raw_old, separator, member = resolved.partition("!")
            old = _post_baseline_original_path(raw_old)
            normalized = old + (separator + member if separator else "")
            new = _post_baseline_path(old, context, migration)
            row["original_resolved_path"] = resolved
            row["resolved_path"] = (new + (separator + member if separator else "")
                                    if new in current else "git:" + commit + ":" + normalized)
            if old not in reconstructed:
                continue
            before, now = reconstructed[old], current.get(new)
            row["historical_source_identity"] = {"commit": commit, "path": old, **before}
            if separator:
                row["source_archive_identity"] = {"commit": commit, "path": old, **before}
                if now is not None:
                    row["current_archive_identity"] = {"path": new, **now}
                if "actual_sha256" in row:
                    row["snapshot_sha256"] = row["actual_sha256"]
                if "bytes" in row:
                    row["snapshot_bytes"] = row["bytes"]
                row.setdefault("snapshot_commit", commit)
                row.setdefault("snapshot_path", normalized)
                if now is None or before["git_blob_sha1"] != now["git_blob_sha1"]:
                    row.pop("actual_sha256", None)
                    row.pop("bytes", None)
            else:
                # Archived original prose and its English reading copy have distinct identities.
                if ("snapshot_commit" not in row
                        and row.get("historical_status") != "verified-historical-documentation"):
                    row.update(snapshot_commit=commit, snapshot_path=old,
                               snapshot_sha256=before["sha256"],
                               snapshot_git_blob_sha1=before["git_blob_sha1"],
                               snapshot_bytes=before["bytes"])
                if now is not None and new not in outputs:
                    row.update(actual_sha256=now["sha256"], actual_git_blob_sha1=now["git_blob_sha1"],
                               bytes=now["bytes"], current_mode=now["mode"])
                else:
                    for key in ("actual_sha256", "actual_git_blob_sha1", "bytes"):
                        row.pop(key, None)
                    row["current_identity_omitted"] = "No current payload claim for an output or source-context-only path."
            if row.get("status") in _GOOD:
                row["status"] = "verified-historical-git"
            row["historical_detail"] = row.get("detail", "")
            row["detail"] = ("This check belongs only to the declared immutable post-baseline source context "
                             "and any explicitly pinned older sources. Current identities are separate; "
                             "no current source or native acceptance is inferred.")
    for row in result["structured_data"]["errors"]:
        row.update(verification_scope="historical-post-baseline-only",
                   historical_source_commit=commit, original_path=row["path"])
        row["path"] = _post_baseline_path(row["path"], context, migration)
    result["status_counts"] = dict(sorted(Counter(row["status"] for row in result["records"]).items()))


def _build_historical_view(root, view, migration, baseline, excluded):
    """Materialize only exact baseline bytes, with edited manifests omitted."""
    identities = {}
    for old, entry in sorted(baseline.items()):
        if old in excluded:
            continue
        raw = migration.read_before(old)
        if git_blob(raw) != entry["git_blob_sha1"]:
            raise ValueError("Historical reconstruction differs from the baseline Git tree: " + old)
        target = view / old
        target.parent.mkdir(parents=True, exist_ok=True)
        current = root / migration.resolve(old)
        move = migration.moves.get(old, {})
        edit = migration.edits.get(migration.resolve(old), {})
        changed = bool(edit) or (move and move["old_blob"] != move["new_blob"])
        linked = False
        if not changed:
            try:
                os.link(current, target, follow_symlinks=False)
                linked = True
            except OSError:
                # Cross-device filesystems can still retain the exact bytes.
                pass
        if linked and target.is_symlink():
            raise ValueError("Historical input changed to a symbolic link: " + old)
        if not linked:
            target.write_bytes(raw)
            target.chmod(0o755 if entry["git_mode"] == "100755" else 0o644)
        identities[old] = _identity_bytes(raw, entry["git_mode"])
    # The original object database supplies only immutable `git show` lookups.
    # _run_snapshot receives its inventory explicitly, never from this index.
    git_dir = subprocess.check_output(["git", "rev-parse", "--absolute-git-dir"],
                                      cwd=root, text=True).strip()
    (view / ".git").write_text("gitdir: " + git_dir + "\n", encoding="utf-8")
    return identities


def _translate_historical(result, migration, current, reconstructed):
    """Never attach an original object's hash to a different current payload."""
    baseline = migration.document["base_commit"]
    outputs = _OUTPUTS | {migration.resolve(path) for path in _OUTPUTS}
    for collection in _COLLECTIONS:
        for row in result[collection]:
            row["verification_scope"] = "historical-baseline-only"
            if row.get("schema") == "exact-original-A6-archive-and-current-source-identities":
                row["original_validator_note"] = row.get("note", "")
                row["note"] = ("The original A6 validator ran against exact pre-migration source, "
                               "helper and protected build inputs only. Its original module identities, "
                               "selected scope and object hashes do not establish migrated-current acceptance.")
            row["migration_baseline_commit"] = baseline
            row["historical_status"] = row["status"]
            for key in ("manifest", "path", "checkpoint"):
                if row.get(key):
                    old = row[key]
                    row["original_" + key] = old
                    row[key] = migration.resolve(old)
                    if old in reconstructed:
                        row[key + "_identity"] = {"baseline": {"path": old, **reconstructed[old]}}
                        if row[key] not in outputs:
                            row[key + "_identity"]["current"] = {"path": row[key], **current[row[key]]}
            resolved = row.get("resolved_path")
            if not resolved or resolved.startswith("git:"):
                continue
            old, separator, member = resolved.partition("!")
            new = migration.resolve(old)
            row["original_resolved_path"] = resolved
            row["resolved_path"] = new + (separator + member if separator else "")
            if old not in reconstructed:
                continue
            before, now = reconstructed[old], current[new]
            if separator:
                # A member digest is not the digest of its enclosing archive.
                row["baseline_archive_identity"] = {"path": old, **before}
                row["current_archive_identity"] = {"path": new, **now}
                if "actual_sha256" in row:
                    row["snapshot_sha256"] = row["actual_sha256"]
                if "bytes" in row:
                    row["snapshot_bytes"] = row["bytes"]
                row.setdefault("snapshot_commit", baseline)
                row.setdefault("snapshot_path", resolved)
                if before["git_blob_sha1"] != now["git_blob_sha1"]:
                    row.pop("actual_sha256", None)
                    row.pop("bytes", None)
                continue
            row["baseline_identity"] = {"path": old, **before}
            # A checkpoint can itself pin a revision older than this migration.
            # Preserve that independently verified snapshot, rather than
            # attributing its hash to the migration's newer baseline.
            # Archived original prose and its English reading copy have distinct identities.
            if ("snapshot_commit" not in row
                    and row.get("historical_status") != "verified-historical-documentation"):
                row.update(snapshot_commit=baseline, snapshot_path=old,
                           snapshot_sha256=before["sha256"],
                           snapshot_git_blob_sha1=before["git_blob_sha1"],
                           snapshot_bytes=before["bytes"])
            # Failed original checks remain failed; provenance cannot repair them.
            if row.get("status") in _GOOD:
                row["status"] = "verified-historical-git"
            row["historical_detail"] = row.get("detail", "")
            if new in outputs:
                # These files are produced from this result. Their physical
                # identities are still checked before and after the audit,
                # but serializing them here would create a self-hash cycle.
                for key in ("actual_sha256", "actual_git_blob_sha1", "bytes"):
                    row.pop(key, None)
                row["current_identity_omitted"] = "Audit output: identity validated in memory, omitted to avoid a self-reference."
            else:
                row.update(actual_sha256=now["sha256"], actual_git_blob_sha1=now["git_blob_sha1"],
                           bytes=now["bytes"], current_mode=now["mode"])
            row["detail"] = "This status belongs only to the exact baseline view and any explicitly pinned older Git sources. Current destination hashes are measured separately; no current Lean acceptance is inferred."
    for row in result["structured_data"]["errors"]:
        row["verification_scope"] = "historical-baseline-only"
        row["original_path"] = row["path"]
        row["path"] = migration.resolve(row["path"])
    result["status_counts"] = dict(sorted(Counter(row["status"] for row in result["records"]).items()))


def _unchanged_inputs(root, migration, inventory, identities, manifest_bytes):
    errors = []
    if (root / DEFAULT_MANIFEST).read_bytes() != manifest_bytes:
        errors.append("The physical migration manifest changed during the checkpoint audit.")
    latest_inventory = sorted(set(_inventory(root)) |
                              {migration.resolve(name) for name in migration.baseline_entries()})
    if latest_inventory != inventory:
        added = sorted(set(latest_inventory) - set(inventory))
        removed = sorted(set(inventory) - set(latest_inventory))
        errors.append("The physical checkpoint inventory changed during the audit: "
                      + repr({"added": added[:10], "removed": removed[:10]}))
    latest = _identities(root, latest_inventory)
    changed = [name for name in sorted(set(identities) | set(latest))
               if identities.get(name) != latest.get(name)]
    if changed:
        errors.append("Physical checkpoint inputs changed during the audit: " + ", ".join(changed[:20]))
    # Revalidate every baseline destination and edit, not only the manifests
    # that happened to contribute hash records to this particular audit.
    errors.extend(migration.validate())
    return errors


def audit_migrated_checkpoints(api, verify_generated=False):
    """Keep unchanged historical receipts and active physical inputs disjoint."""
    root = Path(api.ROOT).resolve()
    structured = None
    try:
        manifest_path = root / DEFAULT_MANIFEST
        if not manifest_path.exists() and not manifest_path.is_symlink():
            return api._run_snapshot(verify_generated)
        manifest_bytes = manifest_path.read_bytes()
        migration = load_migration(root, required=True)
        errors = migration.validate()
        baseline = migration.baseline_entries()
        inventory = sorted(set(_inventory(root)) |
                           {migration.resolve(name) for name in baseline})
        identities = _identities(root, inventory)
        origins = post_baseline_origins(migration.document, frozen_only=True)
        origin_sets = historical_origin_sets(migration.document)
        post_contexts = _post_baseline_contexts(root, migration, identities, api.GENERATED_MANIFEST)
        empty_marker_paths = _historical_empty_marker_paths(migration, baseline, post_contexts, identities)
        structured = _structured_data(root, inventory, empty_marker_paths)
        if errors or structured["errors"]:
            return _failure(errors, structured)
        if manifest_path.read_bytes() != manifest_bytes:
            return _failure(["The physical migration manifest changed during prevalidation."], structured)

        baseline_manifests = {old for old in baseline if _manifest(old)}
        candidates = {name for name in inventory if _manifest(name)}
        candidates.update(migration.resolve(old) for old in baseline_manifests)
        candidates.update(name for name, origin in origins.items() if _manifest(origin["source_path"]))
        candidates.update(name for name, entries in origin_sets.items()
                          if any(_manifest(origin["source_path"]) for origin in entries))
        historical = {old for old in baseline_manifests
                      if _explicit_historical(old, migration, baseline, identities)}
        post_selected = {context["paths"][old] for context in post_contexts.values()
                         for old in context["manifests"]}
        current = candidates - {migration.resolve(old) for old in historical} - post_selected

        # The deterministic witness checker always consumes physical current
        # inputs. Even an unchanged manifest cannot lend a renamed/edited
        # program its earlier execution receipt.
        generated_manifest = migration.resolve(api.GENERATED_MANIFEST)
        if generated_manifest in candidates:
            historical.discard(api.GENERATED_MANIFEST)
            current.add(generated_manifest)
        generated_inputs = {
            filename: migration.resolve((Path(api.GENERATED_MANIFEST).parent / filename).as_posix())
            for filename in _GENERATED_FILES
        }
        active = api._run_snapshot(
            verify_generated, inventory=inventory, selected_manifests=current,
            include_summary=True, generated_manifest=generated_manifest,
            generated_inputs=generated_inputs, summary_checkpoint=migration.resolve(_SUMMARY),
            previous_audit=migration.resolve(_PREVIOUS), empty_marker_paths=empty_marker_paths,
            validator_roles={name: origins.get(name, {}).get("source_path", migration.original_path(name))
                             for name in current})
        for collection in _COLLECTIONS:
            for row in active[collection]:
                row["verification_scope"] = "physical-current-tree"

        historical_result = {"manifest_count": 0, "file_record_count": 0,
                             "failure_count": 0, "status_counts": {},
                             **{key: [] for key in _COLLECTIONS},
                             "structured_data": {"parsed_file_counts": {}, "errors": []}}
        # Edited manifests are absent even when an unchanged packet would try
        # to read them indirectly. They are never silently replaced by an old
        # version to make a historical packet's source checks pass.
        excluded = {old for old in baseline
                    if migration.resolve(old) in current}
        historical_summary = _explicit_historical(_SUMMARY, migration, baseline, identities)
        if historical or historical_summary:
            with tempfile.TemporaryDirectory(prefix="p196-checkpoint-baseline-", dir=root.parent) as directory:
                view = Path(directory)
                if view.resolve().is_relative_to(root):
                    raise ValueError("The historical checkpoint view must be outside the repository.")
                reconstructed = _build_historical_view(root, view, migration, baseline, excluded)
                original_root, original_data = api.ROOT, api.DATA
                try:
                    api.ROOT, api.DATA = view, view / "docs/audit"
                    historical_result = api._run_snapshot(
                        False, inventory=tuple(reconstructed), selected_manifests=historical,
                        include_summary=historical_summary)
                finally:
                    api.ROOT, api.DATA = original_root, original_data
                _translate_historical(historical_result, migration, identities, reconstructed)

        post_results, post_context_report = [], []
        for commit, context in sorted(post_contexts.items()):
            _post_context_entries(context)
            excluded_post = {old for old in context["entries"]
                             if _post_baseline_path(old, context, migration) in current}
            excluded_post.update(origin["source_path"] for name, entries in origin_sets.items()
                                 for origin in entries
                                 if name in current and origin["source_commit"] == commit)
            with tempfile.TemporaryDirectory(prefix="p196-checkpoint-source-", dir=root.parent) as directory:
                view = Path(directory)
                if view.resolve().is_relative_to(root):
                    raise ValueError("The post-baseline checkpoint view must be outside the repository.")
                with (original_git_context() if context.get("bounded_origin_context") else nullcontext()):
                    reconstructed = _build_post_baseline_view(
                        root, view, context, migration, identities, excluded_post)
                    original_root, original_data = api.ROOT, api.DATA
                    try:
                        api.ROOT, api.DATA = view, view / "docs/audit"
                        result = api._run_snapshot(
                            False, inventory=tuple(reconstructed), selected_manifests=context["manifests"],
                            include_summary=False,
                            validator_roles={old: old for old in context["manifests"]})
                    finally:
                        api.ROOT, api.DATA = original_root, original_data
                _translate_post_baseline(result, commit, context, migration, identities, reconstructed)
            post_results.append(result)
            post_context_report.append({"source_commit": commit,
                "manifests": {old: context["paths"][old] for old in sorted(context["manifests"])},
                "source_file_count": len(context["entries"]),
                "excluded_current_manifests": sorted(excluded_post),
                "verification_scope": "historical-post-baseline-only",
                "current_source_acceptance_claimed": False})
            _release_post_context_entries(context)

        errors = _unchanged_inputs(root, migration, inventory, identities, manifest_bytes)
        if errors:
            return _failure(errors, structured)

        combined = {
            "schema_version": 2,
            "scope": "Physical current manifests and individually declared, byte-identical historical baseline receipts. Missing or live reference policies always use the physical current tree. Historical registry/schema and explicitly historical summary checks establish only provenance. The current Lean build, official kernel replay and axiom gates remain separate requirements.",
            "migration_validation": "passed",
            "migration_manifest": DEFAULT_MANIFEST,
            "migration_baseline_commit": migration.document["base_commit"],
            "baseline_file_count": len(baseline), "physical_input_count": len(inventory),
            "current_manifest_count": active["manifest_count"],
            "historical_manifest_count": historical_result["manifest_count"]
                                         + sum(result["manifest_count"] for result in post_results),
            "baseline_historical_manifest_count": historical_result["manifest_count"],
            "post_baseline_historical_manifest_count": sum(result["manifest_count"] for result in post_results),
            "post_baseline_contexts": post_context_report,
            "historical_excluded_manifests": sorted(excluded),
            "migration_errors": [], "structured_data": structured,
            "historical_structured_data": historical_result["structured_data"],
        }
        if "documentation_translation_provenance" in active:
            combined["documentation_translation_provenance"] = active["documentation_translation_provenance"]
            combined["historical_documentation_translation_provenance"] = {
                "baseline": historical_result.get("documentation_translation_provenance"),
                "post_baseline": {
                    context["source_commit"]: result["documentation_translation_provenance"]
                    for context, result in zip(post_context_report, post_results)
                    if "documentation_translation_provenance" in result},
            }
        for collection in _COLLECTIONS:
            combined[collection] = (active[collection] + historical_result[collection]
                                    + [row for result in post_results for row in result[collection]])
        combined["manifest_count"] = len(combined["manifests"])
        combined["file_record_count"] = len(combined["records"])
        combined["status_counts"] = dict(sorted(Counter(row["status"] for row in combined["records"]).items()))
        combined["failure_count"] = (active["failure_count"] + historical_result["failure_count"]
                                     + sum(result["failure_count"] for result in post_results))
        if post_results:
            combined["scope"] += " Explicit frozen new files also retain their separately bound original source contexts."
            combined["post_baseline_historical_structured_data"] = {
                context["source_commit"]: result["structured_data"]
                for context, result in zip(post_context_report, post_results)}
        return combined
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        return _failure(["Checkpoint migration audit could not complete: "
                         + type(error).__name__ + ": " + str(error)], structured)
