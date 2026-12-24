#!/usr/bin/env python3
"""Exact artifact intake; one changed-frame replay; one new standalone leaf gate.
No accepted P196 source is compiled. This is not a canonical Lake/full gate.
"""
import argparse, hashlib, importlib.util, json, os, pathlib, re, resource
import signal, stat, subprocess, sys, tempfile, time, urllib.request, zipfile
P = pathlib.Path
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def file_digest(path):
    return digest(P(path).read_bytes())

def atomic_bytes(path, raw):
    path = P(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(prefix="." + path.name + ".", dir=path.parent)
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(raw)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, path)
        dfd = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.fsync(dfd)
        finally:
            os.close(dfd)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)

def atomic_json(path, obj):
    atomic_bytes(path, (json.dumps(obj, sort_keys=True, indent=2) + "\n").encode())

def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)

def pinned_bytes(path, expected):
    raw = P(path).read_bytes()
    require(digest(raw) == expected, "Digest mismatch: " + str(path))
    return raw

def remote(pin):
    require(pin["url"].startswith(
        "https://raw.githubusercontent.com/taco-jpg/p196-algorithm/"),
        "Unexpected evidence host")
    req = urllib.request.Request(pin["url"], headers={"User-Agent": "p196-exact-intake"})
    with urllib.request.urlopen(req, timeout=90) as response:
        raw = response.read(8 * 1024 * 1024 + 1)
    require(len(raw) <= 8 * 1024 * 1024, "Evidence exceeds bound")
    require(digest(raw) == pin["sha256"], "Remote evidence digest mismatch")
    return raw

def check_config(c):
    require(c["module"] == "P196.UniformCapLeftTailDynamics.LeftForwardCheck",
            "Unexpected compatibility target")
    require(c["leaf"]["module"] ==
            "P196.UniformCapLeftTailDynamics.RootEightWidthSevenRejections",
            "Unexpected new target")
    require(c["dependency_count"] == 94, "Unexpected dependency count")
    require(c["toolchain"] == "leanprover/lean4:v4.19.0", "Unexpected toolchain")
    require(set(c["allowed_axioms"]) == ALLOWED, "Unexpected axiom policy")
    require(c["limits"] == {"address_space_bytes": 8589934592,
            "cpu_seconds": 1200, "wall_seconds": 1190, "lean_threads": 1},
            "Unexpected resource policy")
    require(c["no_unknown_phase2_retry"] is True, "Unknown phase2 retry is forbidden")

def expected_closure(c, manifest):
    modules = manifest["modules"]
    todo, seen = [c["dependency_seed"]], set()
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        require(m in modules, "Unbound dependency: " + m)
        seen.add(m)
        todo.extend(x for x in modules[m]["imports"] if x.startswith("P196."))
    require(len(seen) == 94 and c["module"] not in seen, "Unexpected recursive closure")
    rows = {}
    for m in sorted(seen):
        r = modules[m]
        rows[m] = {"source_sha256": r["source_sha256"],
                   "object_sha256": r["object_sha256"], "imports": r["imports"]}
    rows[c["module"]] = {"source_sha256": c["source_sha256"],
                         "object_sha256": c["object_sha256"],
                         "imports": [c["dependency_seed"]]}
    return rows

def intake(args, c):
    out = P(args.output).resolve()
    out.mkdir(parents=True, exist_ok=False)
    atomic_json(out / "intake_status.json", {"status": "INCOMPLETE", "proof_pass": False})
    original_raw = pinned_bytes(args.original_receipt, c["original_receipt_sha256"])
    original = json.loads(original_raw)
    require(original["module"] == c["module"] and original["passed"] is True
            and original["source_unchanged"] is True
            and original["axiom_audit_passed"] is True, "Original receipt is not complete")
    require(original["source_sha256"] == c["source_sha256"]
            and original["olean_sha256"] == c["object_sha256"], "Original pair mismatch")
    steps = original["steps"]
    require([s["name"] for s in steps] == ["compile", "official_kernel_replay"]
            and all(s["exit_code"] == 0 for s in steps), "Original steps incomplete")
    require(set(original["axioms"]) == set(c["old_endpoints"])
            and all(set(v) <= ALLOWED for v in original["axioms"].values()),
            "Original endpoint audit mismatch")
    atomic_bytes(out / "evidence/original_left_forward_receipt.json", original_raw)

    a = c["artifact"]
    meta_raw = P(args.artifact_metadata).read_bytes()
    run_raw = P(args.run_metadata).read_bytes()
    meta, run = json.loads(meta_raw), json.loads(run_raw)
    require(meta["id"] == a["id"] and meta["name"] == a["name"]
            and meta["size_in_bytes"] == a["bytes"] and not meta["expired"],
            "Artifact metadata mismatch")
    require(meta["digest"] == "sha256:" + a["sha256"], "Artifact API digest mismatch")
    require(meta["workflow_run"]["id"] == a["run_id"]
            and meta["workflow_run"]["head_sha"] == a["commit"], "Artifact origin mismatch")
    require(run["id"] == a["run_id"] and run["head_sha"] == a["commit"]
            and run["status"] == "completed", "Original run metadata mismatch")
    zip_path = P(args.artifact_zip)
    require(zip_path.stat().st_size == a["bytes"]
            and file_digest(zip_path) == a["sha256"], "Original ZIP mismatch")
    atomic_bytes(out / "evidence/artifact_metadata.json", meta_raw)
    atomic_bytes(out / "evidence/original_run_metadata.json", run_raw)

    evidence = {}
    for key, pin in c["evidence"].items():
        raw = remote(pin)
        name = "lean_source.py" if key == "source_parser" else key + ".json"
        atomic_bytes(out / "evidence" / name, raw)
        evidence[key] = raw
    manifest = json.loads(evidence["canonical_manifest"])
    completion = json.loads(evidence["canonical_completion"])
    review = json.loads(evidence["frame_review"])
    require(completion["status"] == "COMPLETE_EXACT_ACCEPTANCE_PLUS_OFFICIAL_FRAME_COMPATIBILITY"
            and completion["manifest_sha256"] == c["evidence"]["canonical_manifest"]["sha256"]
            and completion["total_source_object_pairs"] == 213
            and completion["same_objects_and_evidence_unchanged"] is True,
            "Canonical213 acceptance binding mismatch")
    require(review["status"] == "PASS_INDEPENDENT_STATIC_CURRENT_MAIN_FRAME_PROOF_MIGRATION"
            and review["old_source_sha256"] == c["frame"]["author_source_sha256"]
            and review["current_source_sha256"] == c["frame"]["canonical_source_sha256"]
            and review["public_statement_exact"] == "theorem frames_checked : ∀ t : Fin 76, actualFrame t.val = frames.getD t.val (actualFrame 0) := by"
            and review["unchanged_public_definitions_and_frame_data"] is True,
            "Frame proof-only migration evidence mismatch")
    expected = expected_closure(c, manifest)
    frame = expected[c["frame"]["module"]]
    require(frame["source_sha256"] == c["frame"]["canonical_source_sha256"]
            and frame["object_sha256"] == c["frame"]["canonical_object_sha256"],
            "A silent author-frame substitution is forbidden")
    spec = importlib.util.spec_from_file_location("p196_intake_source",
                                                 out / "evidence/lean_source.py")
    parser = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = parser
    spec.loader.exec_module(parser)

    with zipfile.ZipFile(zip_path) as z:
        infos = z.infolist()
        names = [i.filename for i in infos]
        require(len(names) == len(set(names)), "Duplicate ZIP entries")
        require(sum(i.file_size for i in infos) <= 2 * 1024 ** 3, "Unexpected ZIP expansion")
        for i in infos:
            p = pathlib.PurePosixPath(i.filename)
            require(not p.is_absolute() and ".." not in p.parts and "\\" not in i.filename
                    and "\x00" not in i.filename, "Unsafe archive path")
            require(not (i.flag_bits & 1), "Encrypted archive entry")
            require(not stat.S_ISLNK(i.external_attr >> 16), "Archive symlink")
            require(i.file_size <= 256 * 1024 ** 2, "Unexpected member size")
        require(z.testzip() is None, "ZIP integrity failure")
        candidates = []
        for name in names:
            if name.endswith("/manifest.json") or name == "manifest.json":
                raw = z.read(name)
                if len(raw) > 2 * 1024 ** 2:
                    continue
                try:
                    p = json.loads(raw)
                except (ValueError, UnicodeError):
                    continue
                if isinstance(p, dict) and p.get("status") == \
                        "SOURCE_BOUND_EXPORT_NOT_AN_ADDITIONAL_PROOF_RECEIPT" \
                        and p.get("source_commit") == a["commit"]:
                    candidates.append((name, raw, p))
        require(len(candidates) == 1, "Ambiguous/missing original closure manifest")
        manifest_name, export_raw, export = candidates[0]
        require(export["dependency_base"] == a["dependency_base"]
                and export["toolchain"] == c["toolchain"]
                and export["receipt_sha256"] == a["receipt_sha256"]
                and export["receipt_status"] == "passed", "Export receipt binding mismatch")
        receipt_names = [n for n in names if n.endswith("verification.json")
                         and digest(z.read(n)) == a["receipt_sha256"]]
        require(len(receipt_names) == 1, "Missing/ambiguous canonical receipt")
        canonical_raw = z.read(receipt_names[0])
        canonical = json.loads(canonical_raw)
        require(canonical["status"] == "passed" and canonical["errors"] == []
                and canonical["source_commit"] == a["commit"]
                and canonical["base"] == a["dependency_base"]
                and canonical["toolchain"] == c["toolchain"], "Canonical proof receipt mismatch")
        targets = set(export["target_modules"])
        require(len(targets) == 6 and c["module"] not in targets
                and set(canonical["requested_build_modules"]) == targets,
                "Old leaf-only receipt scope mismatch")
        for phase in ["rules", "build", "kernel_replay", "axioms"]:
            require(canonical["phases"][phase]["status"] == "passed",
                    "Original proof phase did not pass")
        kr = canonical["phases"]["kernel_replay"]
        require(kr["incomplete_count"] == 0 and kr["requested_replay_count"] == 6
                and kr["accepted_unchanged_count"] == 0
                and set(kr["accepted_module_keys"]) == targets,
                "Original fresh-replay scope mismatch")
        require(canonical["phases"]["axioms"]["endpoint_entries_checked"] == 6,
                "Original axiom audit scope mismatch")
        for audit in canonical["endpoint_audits"].values():
            require(set(audit["requested"]) == set(audit["observed_axioms"])
                    and all(v == [] for v in audit["observed_axioms"].values()),
                    "Original six certificates must be axiom-free")
        records = {r["module"]: r for r in export["records"]}
        require(len(records) == len(export["records"]) == 101
                and set(records) == set(expected) | targets, "Unexpected exported closure")
        prefix = pathlib.PurePosixPath(manifest_name).parent
        copied, frozen = {}, []
        for m in sorted(expected):
            e, r = expected[m], records[m]
            require(canonical["source_modules_sha256"][m] == e["source_sha256"],
                    "Canonical source receipt mismatch: " + m)
            require(r["source"]["sha256"] == e["source_sha256"]
                    and r["olean"] is not None
                    and r["olean"]["sha256"] == e["object_sha256"], "Source/object mismatch: " + m)
            imported = None
            copied[m] = {}
            for field, suffix in [("source", ".lean"), ("olean", ".olean"), ("trace", ".trace")]:
                item = r.get(field)
                if item is None:
                    require(field == "trace", "Missing required exported pair")
                    continue
                rel = pathlib.PurePosixPath(item["path"])
                require(not rel.is_absolute() and ".." not in rel.parts, "Bad manifest member")
                member = str(prefix / rel)
                raw = z.read(member)
                require(len(raw) == item["bytes"] and digest(raw) == item["sha256"],
                        "Exported bytes mismatch: " + m + suffix)
                if field == "source":
                    imported = list(parser.imports(raw.decode("utf-8")))
                    require(imported == r["imports"] == e["imports"], "Import mismatch: " + m)
                dst = out / "lean" / (m.replace(".", "/") + suffix)
                atomic_bytes(dst, raw)
                dst.chmod(0o444)
                row = {"path": str(dst.relative_to(out)), "sha256": digest(raw),
                       "bytes": len(raw), "original_zip_member": member}
                copied[m][field] = row
                frozen.append(row)
        atomic_bytes(out / "evidence/original_export_manifest.json", export_raw)
        atomic_bytes(out / "evidence/original_canonical_verification.json", canonical_raw)

    registry_raw = pinned_bytes(args.registry, c["target_registry_sha256"])
    registry = json.loads(registry_raw)
    require(list(registry) == ["UniformCapRootEightWidthSevenRejections"], "Registry project mismatch")
    rp = registry["UniformCapRootEightWidthSevenRejections"]
    require(rp["modules"] == rp["roots"] == [c["leaf"]["module"]]
            and rp["endpoints"] == [c["leaf"]["endpoint"]]
            and rp["endpoint_modules"] == {c["leaf"]["endpoint"]: c["leaf"]["module"]},
            "Registry endpoint/module mismatch")
    atomic_bytes(out / "evidence/new_target_registry.json", registry_raw)
    leaf = c["leaf"]
    leaf_raw = pinned_bytes(leaf["source_path"], leaf["source_sha256"])
    clean = parser.strip(leaf_raw.decode())
    require(list(parser.imports(clean)) == [c["module"]], "Unexpected new leaf imports")
    require(not list(parser.banned_matches(clean)) and not list(parser.meta_matches(clean)),
            "New leaf violates source rules")
    leaf_dst = out / "lean" / (leaf["module"].replace(".", "/") + ".lean")
    atomic_bytes(leaf_dst, leaf_raw)
    leaf_dst.chmod(0o444)
    frozen.append({"path": str(leaf_dst.relative_to(out)), "sha256": digest(leaf_raw),
                   "bytes": len(leaf_raw), "role": "NEW_UNCOMPILED_TARGET"})
    intake_receipt = {
        "schema": 1, "status": "EXACT_BYTES_INTAKE_COMPLETE_NOT_NEW_PROOF_PASS",
        "config_sha256": file_digest(args.config), "artifact": a,
        "original_run_conclusion": run["conclusion"],
        "original_canonical_proof_status": canonical["status"],
        "original_d0_receipt_sha256": c["original_receipt_sha256"],
        "canonical_manifest_sha256": c["evidence"]["canonical_manifest"]["sha256"],
        "module_count": 95, "canonical_dependency_pairs_reused": 94,
        "pair_records": copied, "frozen_files": frozen,
        "compatibility_replay_required": [c["module"]],
        "compatibility_reason": "Original d0/93a415 was accepted under author Frame999; imported exact closure is canonical Frame784. The six-leaf CI receipt did not explicitly replay d0.",
        "new_compilation_modules": [leaf["module"]],
        "new_official_replay_modules": [leaf["module"]],
        "dependency_compilations": 0, "dependency_replays_performed_during_intake": 0,
        "new_leaf_status": "NOT_RUN", "p196_decided": False}
    atomic_json(out / "intake.json", intake_receipt)
    atomic_json(out / "intake_status.json", {"status": "COMPLETE", "proof_pass": False,
                "intake_sha256": file_digest(out / "intake.json")})
    print("EXACT_INTAKE_95_COMPLETE: compatibility replay and new leaf remain pending", flush=True)

def verify_frozen(out, intake_receipt):
    for row in intake_receipt["frozen_files"]:
        p = out / row["path"]
        require(p.is_file() and not p.is_symlink()
                and p.stat().st_size == row["bytes"]
                and file_digest(p) == row["sha256"], "Frozen input changed: " + str(p))

def terminate_group(proc):
    if proc is None:
        return
    try:
        os.killpg(proc.pid, signal.SIGTERM)
    except ProcessLookupError:
        pass
    try:
        proc.wait(timeout=5)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        proc.wait(timeout=10)

def run_step(out, c, name, command, env, intake_receipt, tools):
    directory = out / "gate" / name
    directory.mkdir(parents=True, exist_ok=False)
    log = directory / "output.log"
    result = {"schema": 1, "name": name, "status": "INCOMPLETE",
              "command": [str(x) for x in command], "exit_code": None,
              "limits": c["limits"], "tools": tools, "passed": False,
              "intake_sha256": file_digest(out / "intake.json")}
    atomic_json(directory / "receipt.json", result)
    verify_frozen(out, intake_receipt)
    require(file_digest(tools["lean"]) == tools["lean_sha256"]
            and file_digest(tools["checker"]) == tools["checker_sha256"],
            "Tool bytes changed")
    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (8589934592, 8589934592))
        resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    started, proc, problem = time.monotonic(), None, None
    try:
        with open(log, "xb", buffering=0) as stream:
            proc = subprocess.Popen(command, cwd=out / "lean", env=env,
                                    stdout=stream, stderr=subprocess.STDOUT,
                                    start_new_session=True, preexec_fn=limits)
            result["pid"] = proc.pid
            atomic_json(directory / "receipt.json", result)
            try:
                result["exit_code"] = proc.wait(timeout=1190)
            except subprocess.TimeoutExpired:
                problem = "WALL_TIMEOUT_1190"
                terminate_group(proc)
                result["exit_code"] = proc.returncode
    except BaseException as exc:
        problem = type(exc).__name__ + ": " + str(exc)
        # Logging is deliberately not a prerequisite to process cleanup.
        try:
            terminate_group(proc)
        finally:
            if proc is not None:
                result["exit_code"] = proc.returncode
    result["seconds"] = time.monotonic() - started
    result["maxrss_children_cumulative_kib"] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    result["problem"] = problem
    result["log_sha256"] = file_digest(log) if log.is_file() else None
    result["passed"] = problem is None and result["exit_code"] == 0
    result["status"] = "PASSED" if result["passed"] else "FAILED_OR_INTERRUPTED"
    verify_frozen(out, intake_receipt)
    require(file_digest(tools["lean"]) == tools["lean_sha256"]
            and file_digest(tools["checker"]) == tools["checker_sha256"],
            "Tool bytes changed during step")
    result["frozen_inputs_unchanged"] = True
    atomic_json(directory / "receipt.json", result)
    require(result["passed"], name + " failed; exact receipt and log retained")
    return result

def gate(args, c):
    out = P(args.output).resolve()
    iraw = (out / "intake.json").read_bytes()
    intake_receipt = json.loads(iraw)
    require(intake_receipt["status"] == "EXACT_BYTES_INTAKE_COMPLETE_NOT_NEW_PROOF_PASS"
            and intake_receipt["config_sha256"] == file_digest(args.config)
            and intake_receipt["module_count"] == 95, "Invalid intake cursor")
    require(not (out / "gate").exists(), "A prior gate exists; no implicit restart is allowed")
    (out / "gate").mkdir()
    proof = {"schema": 1, "status": "INCOMPLETE", "passed": False,
             "scope": "STANDALONE_NEW_LEAF_WITH_ONE_EXPLICIT_FRAME_COMPATIBILITY_REPLAY",
             "not_a_canonical_lake_or_full_repository_gate": True,
             "module": c["leaf"]["module"], "source_sha256": c["leaf"]["source_sha256"],
             "endpoint": c["leaf"]["endpoint"], "intake_sha256": digest(iraw),
             "dependency_compilations": 0, "other94_dependency_replays": 0,
             "compatibility_module": c["module"], "compatibility_steps": [],
             "new_leaf_steps": [], "p196_decided": False}
    atomic_json(out / "gate/verification.json", proof)
    verify_frozen(out, intake_receipt)
    lean, checker, checker_source = P(args.lean).resolve(), P(args.checker).resolve(), P(args.checker_source).resolve()
    require(lean.is_file() and checker.is_file(), "Missing official tools")
    require(file_digest(lean) == c["lean_binary_sha256"], "Pinned Lean binary mismatch")
    checker_head = subprocess.check_output(
        ["git", "-C", str(checker_source), "rev-parse", "HEAD"], text=True).strip()
    require(checker_head == c["checker_commit"], "Official checker source commit mismatch")
    subprocess.run(["git", "-C", str(checker_source), "diff", "--exit-code", "HEAD", "--"],
                   check=True, stdout=subprocess.DEVNULL)
    version = subprocess.check_output([str(lean), "--version"], text=True, timeout=30).strip()
    require("version 4.19.0" in version and "6caaee842e94" in version, "Lean version mismatch")
    tools = {"lean": str(lean), "lean_sha256": file_digest(lean), "lean_version": version,
             "checker": str(checker), "checker_sha256": file_digest(checker),
             "checker_source_commit": checker_head,
             "checker_origin": "Official leanprover/lean4checker v4.19.0 source; built as a tool only"}
    proof["tools"] = tools
    atomic_json(out / "gate/verification.json", proof)
    env = dict(os.environ, LEAN_NUM_THREADS="1",
               LEAN_SYSROOT=str(lean.parent.parent),
               LEAN_PATH=str(out / "lean") + os.pathsep +
                         str(checker_source / ".lake/build/lib/lean"))
    target = c["leaf"]["module"]
    source = out / "lean" / (target.replace(".", "/") + ".lean")
    obj = source.with_suffix(".olean")
    require(not obj.exists(), "The new target already has an object")
    try:
        step = run_step(out, c, "left_forward_frame_compatibility",
                        [str(checker), c["module"]], env, intake_receipt, tools)
        proof["compatibility_steps"].append(step)
        proof["compatibility_status"] = "PASSED_SAME_D0_SOURCE_OBJECT_CANONICAL784_CONTEXT"
        proof["compatibility_reason"] = intake_receipt["compatibility_reason"]
        atomic_json(out / "gate/verification.json", proof)

        step = run_step(out, c, "new_leaf_compile",
                        [str(lean), "-j1", "-DwarningAsError=true", "-o", str(obj), str(source)],
                        env, intake_receipt, tools)
        proof["new_leaf_steps"].append(step)
        require(obj.is_file() and obj.stat().st_size > 0, "No new target object")
        object_hash = file_digest(obj)
        proof["object_sha256"] = object_hash
        proof["object_bytes"] = obj.stat().st_size
        atomic_json(out / "gate/verification.json", proof)
        compile_log = (out / "gate/new_leaf_compile/output.log").read_text(errors="replace")
        require("sorryAx" not in compile_log and "declaration uses 'sorry'" not in compile_log,
                "Forbidden compile diagnostic")
        obj.chmod(0o444)

        step = run_step(out, c, "new_leaf_official_kernel_replay",
                        [str(checker), target], env, intake_receipt, tools)
        proof["new_leaf_steps"].append(step)
        require(file_digest(obj) == object_hash, "New object changed during replay")
        atomic_json(out / "gate/verification.json", proof)

        audit = out / "gate/AuditRootEightWidthSevenRejections.lean"
        audit_raw = ("import " + target + "\n#print axioms " + c["leaf"]["endpoint"] + "\n").encode()
        atomic_bytes(audit, audit_raw)
        step = run_step(out, c, "new_leaf_endpoint_audit",
                        [str(lean), "-j1", "-DwarningAsError=true", str(audit)],
                        env, intake_receipt, tools)
        proof["new_leaf_steps"].append(step)
        require(file_digest(obj) == object_hash and audit.read_bytes() == audit_raw,
                "Object or audit source changed")
        audit_text = (out / "gate/new_leaf_endpoint_audit/output.log").read_text().replace("\n ", " ")
        pattern = r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
        matches = list(re.finditer(pattern, audit_text, re.M))
        require(len(matches) == 1 and matches[0].group(1) == c["leaf"]["endpoint"],
                "Missing/ambiguous exact endpoint audit")
        axioms = [v.strip() for v in (matches[0].group(2) or "").split(",") if v.strip()]
        require(set(axioms) <= ALLOWED, "Unapproved axiom")
        verify_frozen(out, intake_receipt)
        proof["axioms"] = {c["leaf"]["endpoint"]: axioms}
        proof["axiom_audit_passed"] = True
        proof["frozen95_pairs_and_leaf_source_unchanged"] = True
        proof["status"] = "PASSED"
        proof["passed"] = True
        atomic_json(out / "gate/verification.json", proof)
        print("ONE_COMPATIBILITY_REPLAY_AND_ONE_NEW_LEAF_PASS", flush=True)
    except BaseException as exc:
        proof["status"] = "FAILED_OR_INTERRUPTED"
        proof["passed"] = False
        proof["failure"] = type(exc).__name__ + ": " + str(exc)
        atomic_json(out / "gate/verification.json", proof)
        raise

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["intake", "gate"])
    ap.add_argument("--config", required=True)
    ap.add_argument("--output", required=True)
    ap.add_argument("--original-receipt")
    ap.add_argument("--registry")
    ap.add_argument("--artifact-zip")
    ap.add_argument("--artifact-metadata")
    ap.add_argument("--run-metadata")
    ap.add_argument("--lean")
    ap.add_argument("--checker")
    ap.add_argument("--checker-source")
    args = ap.parse_args()
    c = json.loads(P(args.config).read_text())
    check_config(c)
    def stop(signum, frame):
        raise InterruptedError("Received signal " + str(signum))
    signal.signal(signal.SIGTERM, stop)
    if args.mode == "intake":
        existed_before = P(args.output).exists()
        try:
            intake(args, c)
        except BaseException as exc:
            out = P(args.output)
            if not existed_before and out.is_dir():
                atomic_json(out / "intake_status.json",
                            {"status": "FAILED_OR_INTERRUPTED", "proof_pass": False,
                             "failure": type(exc).__name__ + ": " + str(exc)})
            raise
    else:
        gate(args, c)

if __name__ == "__main__":
    main()
