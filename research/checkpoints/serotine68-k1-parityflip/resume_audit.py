#!/usr/bin/env python3
"""Resume only the remaining strict imported audit from actual run51658630343."""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import signal
import sys
import zipfile

ORIGINAL_COMMIT = "8ae6e20ff03cb9703c8dd09dce3e61a7a4b04f85"
ORIGINAL_RUN = 51658630343
ARTIFACT_SHA = "7693220fc4a02e14dadae1e355887934fd828352ba06f0b9a589493665dc5205"
ARTIFACT_BYTES = 1756237
RUN_SHA = "ca2578575f0e8f28b415398624ff9a988a40beff67d7db9f38803a3921625be2"
CANONICAL_SHA = "568d8b99cdc1c8a3d063f0750a8fd6e48303a1f76374b08c1a78e118ad9790da"
HELPER_SHA = "e6e08d105cdba4de54ee568013a282907296bddfd4beb8957789e7bf46dc5d2a"
AUDIT_SHA = "778ab8d6197acf22e448e292def3d27142b29fa25595909161824ef2d4ce0fc6"
CACHE_KEY = "serotine68-k1-8ae6e20ff03cb9703c8dd09dce3e61a7a4b04f85-51658630343-1"
PART_PREFIX = "research/checkpoints/serotine68-k1-parityflip/attempts/ci51658630343/original_artifact.zip.part"


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def load_helper(repo):
    path = repo / "research/checkpoints/serotine68-k1-parityflip/run_gate.py"
    require(path.is_file() and not path.is_symlink() and digest(path.read_bytes()) == HELPER_SHA,
            "Original reviewed gate helper changed")
    spec = importlib.util.spec_from_file_location("serotine68_original_gate", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def assemble_parts(repo, manifest_path, output, gate, receipt):
    raw = gate.checked_read(manifest_path, 1 << 20)
    manifest = json.loads(raw)
    require(manifest["run_id"] == ORIGINAL_RUN and manifest["source_commit"] == ORIGINAL_COMMIT
            and manifest["artifact_bytes"] == ARTIFACT_BYTES and manifest["artifact_sha256"] == ARTIFACT_SHA,
            "Original artifact parts manifest identity differs")
    require(len(manifest["parts"]) == 6, "Expected exactly six original binary parts")
    pieces = []
    for index, part in enumerate(manifest["parts"]):
        require(part["path"] == PART_PREFIX + f"{index:03d}", "Original part order/path differs")
        data = gate.checked_read(repo / part["path"], 300000)
        require(len(data) == part["bytes"] and digest(data) == part["sha256"],
                "Original binary part binding differs")
        pieces.append(data)
    artifact = b"".join(pieces)
    require(len(artifact) == ARTIFACT_BYTES and digest(artifact) == ARTIFACT_SHA,
            "Reassembled original artifact identity differs")
    target = output / "original_artifact.zip"
    target.write_bytes(artifact)
    require(target.read_bytes() == artifact, "Original artifact reconstruction readback differs")
    (output / "original_PARTS.json").write_bytes(raw)
    receipt["original_parts_manifest_sha256"] = digest(raw)
    receipt["original_artifact_id"] = manifest["artifact_id"]
    receipt["original_job_id"] = manifest["job_id"]
    return target


def read_artifact(path, output, gate):
    raw = gate.checked_read(path, 4 << 20)
    require(len(raw) == ARTIFACT_BYTES and digest(raw) == ARTIFACT_SHA,
            "Actual original artifact identity mismatch")
    members = {}
    with zipfile.ZipFile(path) as archive:
        infos = archive.infolist()
        require(len(infos) == 35 and len({x.filename for x in infos}) == 35,
                "Original artifact member count/uniqueness mismatch")
        require(sum(x.file_size for x in infos) == 5298918, "Original artifact size mismatch")
        for item in infos:
            name = item.filename
            require(not name.startswith("/") and ".." not in Path(name).parts and "\\" not in name,
                    "Invalid artifact member path")
            members[name] = archive.read(item)
    require(digest(members["run.json"]) == RUN_SHA and digest(members["canonical.json"]) == CANONICAL_SHA,
            "Original run/canonical report identity mismatch")
    previous = json.loads(members["run.json"])
    canonical = json.loads(members["canonical.json"])
    require(previous["source_commit"] == ORIGINAL_COMMIT and previous["status"] == "failed",
            "Wrong original run identity/status")
    require(previous["checker_source_commit"] == gate.CHECKER_COMMIT,
            "Previous official checker source mismatch")
    for name in ("01_rules", "02_build", "03_canonical"):
        stage = previous["stages"][name]
        require(stage["status"] == "passed" and stage["returncode"] == 0 and not stage["wall_timeout"],
                "Previously completed stage did not pass: " + name)
        require(digest(members[stage["log"]]) == stage["log_sha256"], "Original stage log mismatch")
    failed = previous["stages"]["04_imported_types"]
    require(failed["status"] == "failed" and failed["returncode"] == 1,
            "Original remaining-stage failure differs")
    require(digest(members[failed["log"]]) == failed["log_sha256"], "Original audit failure log mismatch")
    require(canonical["status"] == "passed" and canonical["mode"] == "changed"
            and canonical["source_commit"] == ORIGINAL_COMMIT and canonical["base"] == gate.BASE,
            "Original canonical report was not the required passed changed gate")
    require(canonical["compiler_version"] == gate.COMPILER_VERSION, "Original compiler version differs")
    require(not canonical["errors"] and set(canonical["requested_build_modules"]) == set(gate.MODULES)
            and canonical["requested_audit_projects"] == ["K1ParityFlip"], "Original canonical scope differs")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        require(canonical["phases"][phase]["status"] == "passed"
                and not canonical["phases"][phase].get("errors"), "Original canonical phase failed")
    replay = canonical["phases"]["kernel_replay"]
    require(replay["module_count"] == 4 and replay["incomplete_count"] == 0
            and set(replay["accepted_module_keys"]) == set(gate.MODULES), "Incomplete original replay")
    require(canonical["phases"]["axioms"]["endpoint_entries_checked"] == 16,
            "Original audit count differs")
    observed = canonical["endpoint_audits"]["K1ParityFlip"]["observed_axioms"]
    require(set(observed) == set(gate.ENDPOINTS) and all(set(v) <= gate.ALLOWED for v in observed.values()),
            "Original endpoint/axiom contract differs")
    for relative, pin in previous["retained_files"].items():
        data = members["selected/" + relative]
        require(len(data) == pin["bytes"] and digest(data) == pin["sha256"],
                "Original retained-file binding differs: " + relative)
    # Retain exact prior diagnostics and receipts. No old stage is executed again.
    destination = output / "prior"
    destination.mkdir()
    for name in ("run.json", "canonical.json", "logs/02_build.log", "logs/03_canonical.log",
                 "logs/04_imported_types.log", "selected/Audit.lean", "selected/kernel-replay-ok.json"):
        target = destination / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(members[name])
    return members, previous, canonical


def restore_accepted(repo, members, previous, canonical, gate, receipt):
    keys = canonical["phases"]["kernel_replay"]["accepted_module_keys"]
    old_ledger = json.loads(members["selected/kernel-replay-ok.json"])
    recovered = []
    for module in gate.MODULES:
        stem = module.replace(".", "/")
        source = gate.checked_read(gate.module_path(repo, module, ".lean"))
        require(source == members["selected/sources/" + stem + ".lean"],
                "Theorem source differs from accepted original: " + module)
        require(digest(source) == previous["source_sha256"][module]
                == canonical["source_modules_sha256"][module], "Accepted source/report binding differs")
        obj = members["selected/objects/" + stem + ".olean"]
        trace = members["selected/objects/" + stem + ".trace"]
        key = digest(gate.TOOLCHAIN.encode() + obj + trace)
        require(key == keys[module] == old_ledger[module], "Accepted exact object/trace key mismatch")
        for suffix, data in ((".olean", obj), (".trace", trace)):
            pin = previous["objects_after_canonical"][module][suffix]
            require(digest(data) == pin["sha256"] and len(data) == pin["bytes"],
                    "Original SAME-object replay binding mismatch")
        # Copy only the four exact accepted modules if the cache is missing or different.
        for suffix in (".olean", ".trace", ".ilean", ".olean.hash", ".ilean.hash"):
            member = "selected/objects/" + stem + suffix
            if member not in members:
                continue
            path = gate.module_path(repo, module, suffix)
            data = members[member]
            require(not path.is_symlink(), "Symlinked restored object")
            if not path.is_file() or path.read_bytes() != data:
                path.parent.mkdir(parents=True, exist_ok=True)
                temporary = path.with_name(path.name + ".accepted-recovery")
                temporary.write_bytes(data)
                os.replace(temporary, path)
                recovered.append(str(path.relative_to(repo)))
            require(path.read_bytes() == data, "Accepted object recovery readback differs")
    ledger_path = repo / "lean/.lake/kernel-replay-ok.json"
    ledger = json.loads(gate.checked_read(ledger_path, 8 << 20)) if ledger_path.is_file() else {}
    require(isinstance(ledger, dict), "Malformed restored ledger")
    modified = [m for m in gate.MODULES if ledger.get(m) != old_ledger[m]]
    if modified:
        for module in modified:
            ledger[module] = old_ledger[module]
        gate.dump(ledger_path, ledger)
    receipt["accepted_recovery"] = {
        "restored_files": recovered, "ledger_entries_restored_from_original_receipt": modified,
        "accepted_module_keys": keys, "cache_key": CACHE_KEY,
        "cache_hit": os.environ.get("P196_R68_CACHE_HIT", "unreported"),
        "source": "exact SHA256-bound original artifact; no new proof or synthetic key"}
    require(gate.object_snapshot(repo) == previous["objects_after_canonical"],
            "Recovered object set differs from actually replayed object set")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, required=True)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--accepted-artifact", type=Path)
    source.add_argument("--accepted-parts", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    repo, output = args.repo.resolve(), args.output.absolute()
    require(not output.exists(), "Use a fresh audit-resume evidence directory")
    output.mkdir(parents=True)
    (output / "logs").mkdir()
    gate = load_helper(repo)
    audit = repo / gate.CHECKPOINT / "Audit.lean"
    receipt = {"status": "incomplete", "started_at": gate.utc(), "base": gate.BASE,
               "modules": gate.MODULES, "endpoints": gate.ENDPOINTS,
               "stages": {"04_imported_types_resume": {"status": "not-started"}},
               "original_run": ORIGINAL_RUN, "original_commit": ORIGINAL_COMMIT,
               "original_artifact_sha256": ARTIFACT_SHA,
               "original_canonical_report_sha256": CANONICAL_SHA,
               "new_module_builds": 0, "new_official_replays": 0,
               "resumed_scope": "only strict imported16 type/axiom audit"}
    failure = None
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    for key in ("LEAN_PATH", "LEAN_SYSROOT", "LEAN4CHECKER"):
        env.pop(key, None)
    def interrupted(signum, frame):
        raise KeyboardInterrupt(f"Received signal {signum}")
    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    try:
        gate.dump(output / "run.json", receipt)
        artifact = args.accepted_artifact
        if args.accepted_parts is not None:
            artifact = assemble_parts(repo, args.accepted_parts, output, gate, receipt)
        members, previous, canonical = read_artifact(artifact, output, gate)
        require(digest(gate.checked_read(audit)) == AUDIT_SHA, "Reviewed binder-only audit repair differs")
        normalized = re.sub(r"\b_(h[A-Za-z0-9_]*)\b", r"\1", audit.read_text())
        require(normalized.encode() == members["selected/Audit.lean"],
                "Audit differs beyond the exact unused proof-binder renaming")
        require(gate.checked_read(repo / "lean/registry.d/K1ParityFlip.json") == members["selected/K1ParityFlip.json"],
                "Accepted endpoint registry changed")
        gate.preflight(repo, output, audit, receipt)
        restore_accepted(repo, members, previous, canonical, gate, receipt)
        receipt["reused_stages"] = {name: previous["stages"][name] for name in
                                   ("01_rules", "02_build", "03_canonical")}
        receipt["previous_checker_source_commit"] = previous["checker_source_commit"]
        receipt["previous_checker_binary_sha256"] = previous["checker_binary_sha256"]
        receipt["objects_before_resumed_audit"] = gate.object_snapshot(repo)
        gate.dump(output / "run.json", receipt)
        gate.run_stage("04_imported_types_resume", ["lake", "env", "lean", "-DwarningAsError=true", str(audit)],
                       repo / "lean", env, output, receipt)
        text = (output / "logs/04_imported_types_resume.log").read_text(errors="replace").replace("\n ", " ")
        got = {m.group(1): [x.strip() for x in (m.group(2) or "").split(",") if x.strip()]
               for m in gate.AX.finditer(text)}
        require(set(got) == set(gate.ENDPOINTS) and all(set(v) <= gate.ALLOWED for v in got.values()),
                "Resumed imported endpoint/axiom audit differs")
        require(gate.object_snapshot(repo) == receipt["objects_before_resumed_audit"],
                "Actually replayed objects changed during resumed audit")
        require(gate.source_hashes(repo) == previous["source_sha256"], "Accepted theorem source changed")
        require(digest(gate.checked_read(audit)) == AUDIT_SHA, "Audit changed during execution")
        receipt.update(status="passed", imported_type_axioms=got,
                       composed_acceptance="original exact canonical pass plus this strict imported audit")
    except BaseException as exc:
        failure = exc
        receipt.update(status="failed", error=type(exc).__name__ + ": " + str(exc))
    finally:
        try:
            gate.preserve(repo, audit, output, receipt)
        except BaseException as exc:
            failure = failure or exc
            receipt.update(status="failed", preservation_error=type(exc).__name__ + ": " + str(exc))
        receipt["finished_at"] = gate.utc()
        gate.dump(output / "run.json", receipt)
        print(json.dumps({"status": receipt["status"], "evidence": str(output), "error": receipt.get("error")}))
    return 0 if failure is None and receipt["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
