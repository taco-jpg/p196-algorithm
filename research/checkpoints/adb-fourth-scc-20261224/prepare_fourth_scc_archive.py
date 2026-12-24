#!/usr/bin/env python3
"""Create a source-bound Fourth-SCC checkpoint after all attempts are closed.

This program never invokes Lean, a checker, a solver, a network tool, or an upload.
Run only after the owning runner has stopped launching gates:

  python3 prepare_fourth_scc_archive.py --confirm-quiescent --output PACKAGE.zip

Use --check instead of --output for a read-only snapshot validation. Active or
unresolved attempts cause failure even with --confirm-quiescent. The latter is an
owner assertion about the launch queue, not an override for receipt checks.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import os
import re
import shutil
import stat
import sys
import tempfile
import zipfile
from pathlib import Path


BASE = Path(__file__).resolve().parent
DIRECTORIES = (
    "suffix_root", "second_cycle", "second_singletons", "third_support",
    "fourth_support", "fourth_count", "lean_env", "scc_analysis", "scc_gate",
    "review", "runtime",
)
ROOT_FILES = ("run_new_scc_gate.py", "run_new_scc_gate_v2.py", "prepare_fourth_scc_archive.py")
OPTIONAL_ROOT_FILES = ("run_scc_queue.py",)
RUNNER_FILES = ("run_new_scc_gate.py", "run_new_scc_gate_v2.py", "run_scc_queue.py")
PASS_STATUS = "PASS_LOCAL_STRICT_BUILD_OFFICIAL_REPLAY_IMPORTED_AUDIT"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FIXED_ZIP_DATE = (2026, 12, 24, 0, 0, 0)
MAX_FILE_BYTES = 64 * 1024**2
MAX_TOTAL_BYTES = 512 * 1024**2
TEXT_SUFFIXES = {".lean", ".py", ".json", ".md", ".txt", ".log", ".diff", ".patch", ".yml", ".yaml", ".csv"}
FORBIDDEN_PARTS = {".git", ".codex", ".ssh", "__pycache__", "node_modules", "recovered", "toolchains", "lean-4.19.0-linux"}
SECRET_PATTERNS = (
    ("private_key", re.compile(rb"-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----")),
    ("api_token", re.compile(rb"\b(?:sk-[A-Za-z0-9_-]{24,}|gh[pousr]_[A-Za-z0-9_]{24,})\b")),
    ("private_session", re.compile(rb"\bmcp_[A-Za-z0-9][A-Za-z0-9_-]{30,}\b")),
    ("bearer_token", re.compile(rb"(?i)\bBearer\s+[A-Za-z0-9._~-]{20,}")),
    ("signed_transfer_url", re.compile(rb"(?i)[?&](?:X-Amz-Signature|X-Goog-Signature|sig|access_token)=[A-Za-z0-9%+/=_-]{16,}")),
)


class PackagingError(RuntimeError):
    pass


def sha_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def json_bytes(value) -> bytes:
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=False) + "\n").encode("utf-8")


def read_json(path: Path):
    try:
        return json.loads(path.read_text())
    except (OSError, ValueError) as exc:
        raise PackagingError(f"Unreadable JSON: {path.relative_to(BASE)} ({type(exc).__name__})") from exc


def safe_relative(path: Path) -> str:
    try:
        return path.relative_to(BASE).as_posix()
    except ValueError as exc:
        raise PackagingError("An archive input escaped the selected workspace") from exc


def explicit_external_pins() -> dict[str, str]:
    """Only exact proof paths already authorized by import-recovery manifests."""
    pins = {}
    primary = BASE / "runtime/import_closure.json"
    if primary.exists():
        for module in read_json(primary).get("modules", []):
            for kind in ("source", "object"):
                entry = module.get(kind, {})
                if entry.get("path") and entry.get("sha256"):
                    pins[str(Path(entry["path"]).resolve())] = entry["sha256"]
    union = BASE / "runtime/scc_union_import_recovery.json"
    if union.exists():
        for entry in read_json(union).get("entries", []):
            if entry.get("target") and entry.get("sha256"):
                target = str(Path(entry["target"]).resolve())
                if target in pins and pins[target] != entry["sha256"]:
                    raise PackagingError("Conflicting explicit external proof pins")
                pins[target] = entry["sha256"]
    return pins


def denied_name(relative: str) -> bool:
    parts = Path(relative).parts
    if any(part in FORBIDDEN_PARTS for part in parts):
        return True
    name = parts[-1].lower()
    return (
        name in {".env", "credentials.json", "secrets.json", "id_rsa", "id_ed25519", "lean", "lake", "lean4checker"}
        or name.startswith("serotine")
        or name.endswith((".pem", ".key", ".partial", ".pyc"))
        or name == "archive_snapshot.lock"
    )


def enumerate_inputs() -> list[Path]:
    paths = []
    for directory in DIRECTORIES:
        root = BASE / directory
        if not root.is_dir() or root.is_symlink():
            raise PackagingError(f"Required real directory missing: {directory}")
        for current, dirs, files in os.walk(root, followlinks=False):
            current = Path(current)
            kept_dirs = []
            for name in sorted(dirs):
                child = current / name
                rel = safe_relative(child)
                if denied_name(rel):
                    continue
                if child.is_symlink():
                    raise PackagingError(f"Directory symlink requires explicit restructuring: {rel}")
                kept_dirs.append(name)
            dirs[:] = kept_dirs
            for name in sorted(files):
                path = current / name
                rel = safe_relative(path)
                if denied_name(rel):
                    continue
                if name.endswith(".tmp"):
                    if rel.startswith("scc_gate/"):
                        raise PackagingError(f"Gate temporary file indicates an unstable attempt: {rel}")
                    continue
                paths.append(path)
    for name in ROOT_FILES:
        path = BASE / name
        if not path.is_file():
            raise PackagingError(f"Required root file missing: {name}")
        paths.append(path)
    for name in OPTIONAL_ROOT_FILES:
        path = BASE / name
        if path.exists():
            if not path.is_file() or path.is_symlink():
                raise PackagingError(f"Optional queue runner must be a regular file: {name}")
            paths.append(path)
    if not (BASE / "runtime/gate_runner_v2_change.json").is_file():
        raise PackagingError("Missing exact v2 runner-change record")
    return sorted(set(paths), key=safe_relative)


def inspect_file(path: Path, external_pins: dict[str, str]) -> dict:
    relative = safe_relative(path)
    info = path.lstat()
    if not stat.S_ISREG(info.st_mode) and not stat.S_ISLNK(info.st_mode):
        raise PackagingError(f"Unsupported special file: {relative}")
    try:
        resolved = path.resolve(strict=True)
    except OSError as exc:
        raise PackagingError(f"Broken input link: {relative}") from exc
    if not resolved.is_file():
        raise PackagingError(f"Input does not resolve to a file: {relative}")
    outside = not resolved.is_relative_to(BASE)
    if outside and str(resolved) not in external_pins:
        raise PackagingError(f"Unpinned symlink outside workspace: {relative}")
    size = resolved.stat().st_size
    if size > MAX_FILE_BYTES:
        raise PackagingError(f"Unexpected large input; no toolchain binaries are permitted: {relative}")
    digest = sha_file(path)
    if outside and digest != external_pins[str(resolved)]:
        raise PackagingError(f"External proof target identity mismatch: {relative}")
    if path.suffix.lower() in TEXT_SUFFIXES:
        data = path.read_bytes()
        for kind, pattern in SECRET_PATTERNS:
            if pattern.search(data):
                raise PackagingError(f"Potential secret detected; archive refused: {relative} ({kind})")
    return {
        "path": relative,
        "bytes": size,
        "sha256": digest,
        "archive_mode": "0644",
        "source_kind": "resolved_symlink" if path.is_symlink() else "regular_file",
        "resolved_source": str(resolved),
        "external_resolution_explicitly_pinned": outside,
        "source_mtime_ns": resolved.stat().st_mtime_ns,
        "link_target": os.readlink(path) if path.is_symlink() else None,
    }


def matching_gate_processes() -> dict:
    """Read only command lines relevant to this exact Fourth-SCC runner."""
    found = []
    inaccessible = 0
    proc = Path("/proc")
    if not proc.is_dir():
        return {"available": False, "matching_processes": [], "inaccessible_entries": 0}
    runners = {str(BASE / name) for name in RUNNER_FILES}
    for entry in proc.iterdir():
        if not entry.name.isdigit() or int(entry.name) == os.getpid():
            continue
        try:
            args = (entry / "cmdline").read_bytes().split(b"\0")
        except OSError:
            inaccessible += 1
            continue
        decoded = [arg.decode("utf-8", "replace") for arg in args if arg]
        exact_runner = any(arg in runners for arg in decoded)
        if not exact_runner and any(arg in RUNNER_FILES for arg in decoded):
            try:
                exact_runner = (entry / "cwd").resolve(strict=True) == BASE
            except OSError:
                pass
        exact_scc_argument = any(arg.startswith("P196.NeutralNineCap.TransparentFourthScc") for arg in decoded)
        exact_scc_source = any(arg.startswith(str(BASE / "scc_analysis/lean_env/")) and "TransparentFourthScc" in arg for arg in decoded)
        if exact_runner or exact_scc_argument or exact_scc_source:
            found.append({"pid": int(entry.name), "kind": "runner" if exact_runner else "scc_compiler_or_checker"})
    return {"available": True, "matching_processes": sorted(found, key=lambda x: x["pid"]), "inaccessible_entries": inaccessible}


def check_attempts() -> tuple[list[dict], dict]:
    attempts = []
    for path in sorted((BASE / "scc_gate").glob("*/*/receipt.json")):
        data = read_json(path)
        directory = path.parent
        relative = safe_relative(path)
        status = data.get("status", "MISSING_STATUS")
        classification = None
        closure_evidence = None
        no_launch = directory / "launch_failure.json"
        if status == PASS_STATUS:
            by_phase = {phase.get("phase"): phase for phase in data.get("phases", [])}
            if set(by_phase) != {"build", "replay", "audit"}:
                raise PackagingError(f"Passed receipt lacks its complete three-stage evidence: {relative}")
            if any(phase.get("status") != "PASS" or phase.get("returncode") != 0 for phase in by_phase.values()):
                raise PackagingError(f"Passed receipt contains a failed stage: {relative}")
            inventories = data.get("axioms", {})
            if set(inventories) != set(data.get("endpoints", [])):
                raise PackagingError(f"Passed receipt endpoint inventories disagree: {relative}")
            if any(not set(axioms).issubset(ALLOWED_AXIOMS) for axioms in inventories.values()):
                raise PackagingError(f"Passed receipt contains disallowed axioms: {relative}")
            classification = "recorded_local_pass"
        elif status == "FAILED_OPERATOR_INTERRUPTION":
            interrupted = [phase for phase in data.get("phases", []) if phase.get("status") == "INTERRUPTED_EXEC_SESSION"]
            if not interrupted or any(phase.get("returncode") is not None or phase.get("exec_session_exit_code") != 130 for phase in interrupted):
                raise PackagingError(f"Operator interruption lacks the explicit unobserved compiler exit and session130 record: {relative}")
            if data.get("exec_session_exit_code") != 130 or data.get("verification_claim") is not False:
                raise PackagingError(f"Operator-interruption disposition is incomplete: {relative}")
            classification = "operator_interruption_compiler_verdict_unobserved"
        elif status.startswith("FAILED_"):
            classification = "recorded_failure"
        elif no_launch.is_file():
            launch = read_json(no_launch)
            if launch.get("status") != "NO_LEAN_LAUNCH" or launch.get("compiler_started") is not False:
                raise PackagingError(f"Nonterminal attempt lacks exact no-launch evidence: {relative}")
            classification = "closed_no_compiler_launch"
            closure_evidence = safe_relative(no_launch)
        else:
            raise PackagingError(f"Active or unresolved attempt blocks packaging: {relative} [{status}]")
        source_snapshot = directory / "source.lean"
        if not source_snapshot.is_file() or sha_file(source_snapshot) != data.get("source_sha256"):
            raise PackagingError(f"Attempt source snapshot mismatch: {relative}")
        for phase in data.get("phases", []):
            name = phase.get("phase", "")
            if name not in {"build", "replay", "audit"}:
                raise PackagingError(f"Unknown verification phase: {relative}")
            sidecar = directory / (name + ".json")
            log = directory / (name + ".log")
            if not sidecar.is_file() or not log.is_file():
                raise PackagingError(f"Missing phase receipt/log: {relative} [{name}]")
            if read_json(sidecar) != phase or sha_file(log) != phase.get("log_sha256"):
                raise PackagingError(f"Phase receipt/log identity mismatch: {relative} [{name}]")
        # A nonfinal sidecar must never be hidden by an otherwise terminal record.
        if classification != "closed_no_compiler_launch":
            for sidecar in directory.glob("*.json"):
                if sidecar.name in {"build.json", "replay.json", "audit.json"}:
                    if read_json(sidecar).get("status") == "STARTED":
                        raise PackagingError(f"Active phase blocks packaging: {safe_relative(sidecar)}")
        attempts.append({
            "receipt": relative,
            "receipt_sha256": sha_file(path),
            "module": data.get("module"),
            "attempt": directory.name,
            "recorded_status": status,
            "classification": classification,
            "closure_evidence": closure_evidence,
            "source_sha256": data.get("source_sha256"),
            "object_sha256": data.get("object_sha256"),
            "exec_session_exit_code": data.get("exec_session_exit_code"),
            "limits": data.get("limits", {}),
            "endpoints": data.get("endpoints", []),
            "axioms": data.get("axioms", {}),
            "phases": [{key: phase.get(key) for key in ("phase", "status", "returncode", "exec_session_exit_code", "disposition", "elapsed_seconds", "user_cpu_seconds", "system_cpu_seconds", "log_sha256", "peak_child_rss_upper_bound_kib")} for phase in data.get("phases", [])],
            "canonical_repository_gate": data.get("canonical_repository_gate", False),
        })
    if not attempts:
        raise PackagingError("No SCC attempt receipts were found")
    processes = matching_gate_processes()
    if processes["matching_processes"]:
        raise PackagingError("A matching SCC runner/compiler/checker process is still present")
    return attempts, processes


def current_module_status(attempts: list[dict]) -> list[dict]:
    statuses = []
    root = BASE / "scc_analysis/lean_env"
    for source in sorted((root / "P196/NeutralNineCap").glob("TransparentFourthScc*.lean")):
        if source.is_symlink():
            raise PackagingError(f"New SCC source unexpectedly became a symlink: {safe_relative(source)}")
        module = ".".join(source.relative_to(root).with_suffix("").parts)
        digest = sha_file(source)
        object_path = source.with_suffix(".olean")
        object_hash = sha_file(object_path) if object_path.is_file() else None
        matching = [item for item in attempts if item["module"] == module and item["source_sha256"] == digest]
        accepted = [item for item in matching if item["classification"] == "recorded_local_pass" and item["object_sha256"] == object_hash and object_hash is not None]
        if accepted:
            state = "LOCAL_STRICT_BUILD_REPLAY_AUDIT_PASS"
            chosen = accepted[-1]
        elif object_hash:
            state = "OBJECT_PRESENT_VERIFICATION_INCOMPLETE"
            chosen = None
        elif matching:
            state = "SOURCE_PRESENT_NO_ACCEPTED_OBJECT"
            chosen = None
        else:
            state = "SOURCE_ONLY_UNLAUNCHED"
            chosen = None
        statuses.append({
            "module": module,
            "source": safe_relative(source),
            "source_sha256": digest,
            "object": safe_relative(object_path) if object_hash else None,
            "object_sha256": object_hash,
            "status": state,
            "accepted_receipt": chosen["receipt"] if chosen else None,
            "accepted_endpoints": chosen["endpoints"] if chosen else [],
            "axioms": chosen["axioms"] if chosen else {},
            "all_matching_attempts": [item["receipt"] for item in matching],
        })
    return statuses


def build_status(attempts: list[dict], processes: dict, records: list[dict]) -> dict:
    runner_change = read_json(BASE / "runtime/gate_runner_v2_change.json")
    if sha_file(BASE / "run_new_scc_gate.py") != runner_change.get("old_runner_sha256") or sha_file(BASE / "run_new_scc_gate_v2.py") != runner_change.get("new_runner_sha256"):
        raise PackagingError("Preserved v1/v2 runner hashes disagree with the runner-change record")
    graph = read_json(BASE / "scc_analysis/SUMMARY.json")
    for relative, field in (
        ("fourth_support/fourth_graph.json", "source_graph_sha256"),
        ("scc_analysis/fourth_scc_certificate.json", "certificate_sha256"),
        ("scc_analysis/analyze_saved_fourth_scc.py", "script_sha256"),
    ):
        if sha_file(BASE / relative) != graph.get(field):
            raise PackagingError(f"Saved graph-analysis binding mismatch: {relative}")
    objects_by_hash = collections.defaultdict(list)
    for record in records:
        if record["path"].endswith(".olean"):
            objects_by_hash[record["sha256"]].append(record["path"])
    object_preservation = []
    for attempt in attempts:
        digest = attempt.get("object_sha256")
        paths = objects_by_hash.get(digest, []) if digest else []
        if attempt["classification"] == "recorded_local_pass" and not paths:
            raise PackagingError(f"Accepted historical object is missing from archive inputs: {attempt['receipt']}")
        object_preservation.append({
            "receipt": attempt["receipt"], "object_sha256": digest,
            "preserved_paths": paths,
            "status": "EXACT_OBJECT_PRESENT" if paths else "NO_OBJECT_HASH_RECORDED" if digest is None else "FAILED_ATTEMPT_OBJECT_NOT_AVAILABLE_IN_SELECTED_INPUTS",
        })
    modules = current_module_status(attempts)
    accepted = [item for item in modules if item["status"] == "LOCAL_STRICT_BUILD_REPLAY_AUDIT_PASS"]
    return {
        "schema": "p196-transparent-fourth-scc-checkpoint-status-v1",
        "P196": "UNRESOLVED",
        "canonical_repository_integration": "PENDING",
        "physical_cycle_witness": None,
        "scope": "Necessary restrictions for the original bounded head-zero TransparentCycle family. No arbitrary First228 claim, physical realization, or particular-orbit196 verdict.",
        "status_basis": "Source-bound actual local attempt receipts; archive creation performs no proof execution.",
        "saved_graph_computation": graph,
        "current_source_module_count": len(modules),
        "current_source_local_pass_count": len(accepted),
        "current_source_locally_audited_endpoint_count": sum(len(item["accepted_endpoints"]) for item in accepted),
        "current_modules": modules,
        "all_attempts": attempts,
        "attempt_object_preservation": object_preservation,
        "process_observation": processes,
        "runner_versions": {
            "old": "run_new_scc_gate.py", "new": "run_new_scc_gate_v2.py",
            "change_record": "runtime/gate_runner_v2_change.json",
            "queue": "run_scc_queue.py" if (BASE / "run_scc_queue.py").is_file() else None,
            "v2_change": runner_change,
        },
        "operator_interruptions_are_not_compiler_verdicts": True,
        "archive_source_naming": "Exact runnable .lean paths retained; .lean.txt applies only to unregistered Git research/checkpoints source snapshots.",
        "rc_minus9_cause": "UNDETERMINED; preserve runtime/count_rc9_memory_observation.json and original receipts.",
        "receipt_status_is_not_canonical_repository_acceptance": True,
        "historical_draft_status_files_are_preserved_without_relabeling": True,
        "proof_executions_by_packager": 0,
        "network_or_upload_operations_by_packager": 0,
    }


def readme(status: dict) -> bytes:
    graph = status["saved_graph_computation"]
    lines = [
        "# P196 transparent fourth-coordinate SCC checkpoint",
        "",
        "**P196 remains unresolved. Canonical repository integration remains pending.**",
        "No physical cycle witness or conclusion about the particular orbit of196 is supplied.",
        "",
        "This archive preserves the recovered original proofs, source/object bytes, saved graph,",
        "new SCC certificate, independent reviews, identity manifests, execution runner, and every",
        "recorded successful, failed, or explicit no-launch attempt. Archive creation executes no",
        "compiler, official checker, numerical search, network request, or upload.",
        "",
        "## Exact mathematical scope",
        "",
        "The intended new physical theorem retains the original `TransparentCycle.Cycle m Q`,",
        "positive m, width at least four, head zero, coefficient bounds18, and the actual full",
        "temporal closing edge. The proposed exclusions concern fourth-coordinate triples",
        "(4,9,0), (4,9,12), (4,9,15), (10,8,2), (10,8,6), (10,8,7), (10,8,11).",
        "These restrictions neither assert arbitrary First228 applicability nor realize a physical cycle.",
        "",
        "The preserved graph computation reports " + str(graph.get("vertices")) + " vertices, " + str(graph.get("edges")) + " edges,",
        str(graph.get("components")) + " strongly connected components, and cyclic component sizes " + str(graph.get("cyclic_component_sizes")) + ".",
        "It refines the previous " + str(graph.get("prior_two_sided_support")) + " retained triples to " + str(graph.get("directed_cycle_support")) + " directed-cycle-supported triples.",
        "These are saved computational observations. The actual Lean acceptance status of each",
        "current source is listed below; a numerical result is never promoted by packaging.",
        "",
        "## Receipt-derived current-source status",
        "",
        "Locally passed current modules: **" + str(status["current_source_local_pass_count"]) + "/" + str(status["current_source_module_count"]) + "**.",
        "Their imported endpoint audits: **" + str(status["current_source_locally_audited_endpoint_count"]) + "**.",
        "A local pass requires strict build0, official same-object replay0, imported audit0,",
        "permitted axiom inventories, and matching current source/object hashes. It does not",
        "mean the repository's canonical integration gate has run.",
        "",
        "| Current module | Receipt-derived status | Audited endpoints |",
        "| --- | --- | ---: |",
    ]
    for item in status["current_modules"]:
        lines.append("| `" + item["module"].rsplit(".", 1)[-1] + "` | " + item["status"] + " | " + str(len(item["accepted_endpoints"])) + " |")
    lines += [
        "", "## Preserved attempt history", "",
        "| Attempt | Classification | Recorded stage outcomes |", "| --- | --- | --- |",
    ]
    for item in status["all_attempts"]:
        stage_labels = []
        for phase in item["phases"]:
            if phase["status"] == "INTERRUPTED_EXEC_SESSION":
                stage_labels.append(str(phase["phase"]) + ": operator Ctrl-C; execution-session exit " + str(phase["exec_session_exit_code"]) + "; compiler exit unobserved")
            else:
                stage_labels.append(str(phase["phase"]) + ":" + str(phase["returncode"]))
        stages = "; ".join(stage_labels) or "no compiler launch"
        lines.append("| `" + item["receipt"] + "` | " + item["classification"] + " | " + stages + " |")
    lines += [
        "", "## Recovery and verification", "",
        "`MANIFEST.json` binds every payload file by SHA256 and byte count. It excludes itself",
        "and `MANIFEST.sha256` to avoid a circular digest; `MANIFEST.sha256` binds its exact bytes.",
        "All archive entries are ordinary files with fixed timestamps and deterministic ordering.",
        "Symlinks are resolved explicitly to verified file bytes; no executable toolchain is bundled.",
        "The six original package directories retain their original layouts and manifests.",
        "Private ZIP members retain exact runnable `.lean` source paths. The `.lean.txt` convention",
        "applies only to unregistered source snapshots staged in Git `research/checkpoints`; it",
        "does not rename source members in this standalone Library archive.",
        "The complete working import tree is under `scc_analysis/lean_env` with the older overlay",
        "under `lean_env`. Failed source variants and historical draft labels remain unchanged.",
        "",
        "Use an independently verified Lean4.19.0 runtime and official lean4checker commit",
        "`e11f65c651edd58d68ba260015d2bfde5102cd7f`. Runtime hashes and the original installation",
        "receipts are recorded in `runtime/runtime_recovery.json`; binaries are deliberately absent.",
        "After relocation set LEAN_SYSROOT to that runtime and LEAN_PATH to the archive's",
        "`scc_analysis/lean_env` followed by `lean_env`. The preserved runner contains historical",
        "absolute paths: inspect it before any separately authorized new execution.",
        "Do not rerun completed queries or accepted proof replays merely to restore this checkpoint.",
        "Canonical replay reuse still requires the exact accepted ledger keys and traces described",
        "in `runtime/README.md`; standalone logs are not replacement canonical ledger entries.",
        "The original runner, revised v2 runner, and exact change receipt are retained. V2 keeps",
        "one CPU/thread and the same per-process limits while selecting the recorded permitted",
        "CPU and recording per-phase user/system CPU deltas. An available queue runner is also",
        "preserved. These runner changes do not convert interrupted attempts into completed checks.",
        "",
        "## Failure interpretation", "",
        "The Count -9 outcomes establish SIGKILL termination. The recorded cumulative child-RSS",
        "upper bounds are not isolated replay memory traces. No available cgroup OOM counter delta",
        "or per-process OOM record establishes a cause. The exact read-only observation is preserved",
        "in `runtime/count_rc9_memory_observation.json`; missing controller files do not rule out OOM.",
        "Fast01's explicit operator Ctrl-C is a separate event: execution-session exit130 was",
        "observed, while the compiler exit code was not captured. Its interrupted intent and",
        "before-interruption snapshots remain preserved. This is not a compiler rejection or",
        "accepted theorem, and no missing compiler outcome is inferred from the session exit.",
        "",
        "`CHECKPOINT_STATUS.json` is the generated current summary. Source-review reports and older",
        "draft status files remain historical evidence and do not override actual gate receipts.",
        "All mathematical and canonical-integration limitations remain explicit.",
    ]
    return ("\n".join(lines) + "\n").encode("utf-8")


def zip_info(name: str) -> zipfile.ZipInfo:
    info = zipfile.ZipInfo(name, date_time=FIXED_ZIP_DATE)
    info.create_system = 3
    info.external_attr = (stat.S_IFREG | 0o644) << 16
    info.compress_type = zipfile.ZIP_DEFLATED
    return info


def validate_unchanged(records: list[dict], attempts: list[dict]) -> None:
    latest_attempts, _ = check_attempts()
    if latest_attempts != attempts:
        raise PackagingError("Attempt receipts changed during packaging; snapshot discarded")
    if [safe_relative(p) for p in enumerate_inputs()] != [item["path"] for item in records]:
        raise PackagingError("Selected input inventory changed during packaging; snapshot discarded")
    for record in records:
        path = BASE / record["path"]
        if str(path.resolve(strict=True)) != record["resolved_source"] or path.stat().st_size != record["bytes"] or sha_file(path) != record["sha256"]:
            raise PackagingError(f"Input changed during packaging: {record['path']}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("--output", type=Path, help="Fresh archive path; an existing destination is never overwritten")
    choice.add_argument("--check", action="store_true", help="Validate a quiescent snapshot without creating an archive")
    parser.add_argument("--confirm-quiescent", action="store_true", help="Owner confirms no further gates will launch during snapshot creation")
    args = parser.parse_args()
    if args.output and not args.confirm_quiescent:
        raise PackagingError("Archive writing requires --confirm-quiescent after the owning launch queue is stopped")
    attempts, processes = check_attempts()
    pins = explicit_external_pins()
    records = [inspect_file(path, pins) for path in enumerate_inputs()]
    total = sum(record["bytes"] for record in records)
    if total > MAX_TOTAL_BYTES:
        raise PackagingError("Selected payload exceeds512MiB; inspect the allowlist before packaging")
    status = build_status(attempts, processes, records)
    generated = {"ARCHIVE_README.md": readme(status), "CHECKPOINT_STATUS.json": json_bytes(status)}
    manifest_files = {record["path"]: {key: record[key] for key in ("bytes", "sha256", "archive_mode", "source_kind", "resolved_source", "external_resolution_explicitly_pinned", "link_target")} for record in records}
    for name, data in generated.items():
        manifest_files[name] = {"bytes": len(data), "sha256": sha_bytes(data), "archive_mode": "0644", "source_kind": "generated_from_actual_receipts"}
    manifest = {"schema": "p196-fourth-scc-archive-manifest-v1", "files": manifest_files, "payload_file_count": len(manifest_files), "payload_bytes": sum(x["bytes"] for x in manifest_files.values()), "self_digest_exclusions": ["MANIFEST.json", "MANIFEST.sha256"], "P196": "UNRESOLVED", "canonical_repository_integration": "PENDING", "proof_executions_by_packager": 0}
    generated["MANIFEST.json"] = json_bytes(manifest)
    generated["MANIFEST.sha256"] = (sha_bytes(generated["MANIFEST.json"]) + "  MANIFEST.json\n").encode()
    validate_unchanged(records, attempts)
    summary = {"status": "QUIESCENT_SNAPSHOT_VALIDATED", "payload_files": len(records), "payload_bytes": total, "attempts": len(attempts), "current_local_pass_modules": status["current_source_local_pass_count"], "current_modules": status["current_source_module_count"], "missing_active_attempts": 0, "manifest_sha256": sha_bytes(generated["MANIFEST.json"])}
    if args.check:
        print(json.dumps(summary, indent=2))
        return 0
    requested_output = args.output.expanduser().absolute()
    output = requested_output.parent.resolve(strict=True) / requested_output.name
    if not output.is_relative_to(BASE):
        raise PackagingError("Keep the checkpoint archive inside this task workspace before Library upload")
    relative_output = output.relative_to(BASE)
    if relative_output.parts[0] in DIRECTORIES or relative_output.as_posix() in ROOT_FILES + OPTIONAL_ROOT_FILES:
        raise PackagingError("Archive output must stay outside the selected input directories")
    if output.exists():
        raise PackagingError("Existing destination preserved; choose a new archive filename")
    if not output.parent.is_dir():
        raise PackagingError("Archive destination parent must already exist")
    if shutil.disk_usage(output.parent).free < total + 64 * 1024**2:
        raise PackagingError("Insufficient conservative disk reserve for this archive")
    fd, temporary_name = tempfile.mkstemp(prefix=".fourth-scc-", suffix=".partial", dir=output.parent)
    os.close(fd)
    temporary = Path(temporary_name)
    try:
        record_map = {record["path"]: record for record in records}
        with zipfile.ZipFile(temporary, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=6, allowZip64=True) as archive:
            for name in sorted(set(record_map) | set(generated)):
                if name in generated:
                    archive.writestr(zip_info(name), generated[name], compresslevel=6)
                    continue
                record = record_map[name]
                digest = hashlib.sha256()
                with (BASE / name).open("rb") as source, archive.open(zip_info(name), "w", force_zip64=True) as target:
                    for block in iter(lambda: source.read(1024 * 1024), b""):
                        digest.update(block)
                        target.write(block)
                if digest.hexdigest() != record["sha256"]:
                    raise PackagingError(f"Input changed while streaming: {name}")
        validate_unchanged(records, attempts)
        with zipfile.ZipFile(temporary) as archive:
            if archive.testzip() is not None:
                raise PackagingError("Generated archive failed its CRC check")
            for name, entry in manifest_files.items():
                if sha_bytes(archive.read(name)) != entry["sha256"]:
                    raise PackagingError(f"Archive member readback mismatch: {name}")
        # Atomic no-clobber publication on the same filesystem.
        os.link(temporary, output)
        temporary.unlink()
        summary.update(status="ARCHIVE_CREATED_NO_UPLOAD", archive=str(output), archive_bytes=output.stat().st_size, archive_sha256=sha_file(output))
        print(json.dumps(summary, indent=2))
        return 0
    finally:
        if temporary.exists():
            temporary.unlink()


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except PackagingError as error:
        print("Packaging refused: " + str(error), file=sys.stderr)
        raise SystemExit(2)
