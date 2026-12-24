#!/usr/bin/env python3
"""Strict source/object/replay binding after the unchanged canonical verifier."""
from pathlib import Path
import datetime, hashlib, json, os, re, subprocess, sys, time, traceback

ROOT = Path(__file__).resolve().parents[3]
LEAN = ROOT / "lean"
MANIFEST = ROOT / "research/ci/d13_spatial4_phase45/source_pins.json"
EVIDENCE = Path(sys.argv[1]).resolve()
EXPECTED_MANIFEST = sys.argv[2]
EVIDENCE.mkdir(parents=True, exist_ok=True)
REPORT = {"schema": 1, "status": "incomplete", "modules": [], "endpoint_audits": []}
REPORT_PATH = EVIDENCE / "strict-object-verification.json"

def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()

def atomic(path, value):
    temp = Path(str(path) + ".tmp")
    with temp.open("w") as f:
        json.dump(value, f, indent=2, sort_keys=True)
        f.write("\n")
        f.flush()
        os.fsync(f.fileno())
    temp.replace(path)

def save():
    REPORT["updated_at_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    atomic(REPORT_PATH, REPORT)

def need(condition, message):
    if not condition:
        raise RuntimeError(message)

def capture(command, cwd=LEAN, env=None):
    return subprocess.run(command, cwd=cwd, env=env, check=True,
                          capture_output=True, text=True).stdout.strip()

def check_pins(config):
    actual = {}
    for path, expected in config["file_sha256"].items():
        value = sha(ROOT / path)
        need(value == expected, "SHA256 mismatch: " + path + ": " + value)
        actual[path] = value
    return actual

def run_action(name, command, env, timeout=1800):
    log = EVIDENCE / (name + ".log")
    started = time.monotonic()
    record = {"name": name, "command": command, "log": str(log), "status": "incomplete"}
    REPORT.setdefault("actions", []).append(record)
    save()
    with log.open("w") as stream:
        try:
            child = subprocess.run(command, cwd=LEAN, env=env, stdout=stream,
                                   stderr=subprocess.STDOUT, timeout=timeout)
            record["exit_code"] = child.returncode
        except subprocess.TimeoutExpired:
            record["exit_code"] = None
            record["status"] = "timeout"
    record["seconds"] = time.monotonic() - started
    record["log_sha256"] = sha(log)
    if record["status"] != "timeout":
        record["status"] = "passed" if record["exit_code"] == 0 else "failed"
    save()
    need(record["status"] == "passed", "Strict gate failed: " + name)
    return record

def main():
    need(sha(MANIFEST) == EXPECTED_MANIFEST, "Manifest binding mismatch")
    config = json.loads(MANIFEST.read_text())
    need(os.environ.get("GITHUB_REF_NAME") == config["branch"], "Wrong publication branch")
    pins_before = check_pins(config)
    canonical_path = EVIDENCE / "canonical.json"
    canonical = json.loads(canonical_path.read_text())
    need(canonical["status"] == "passed", "Canonical gate has not passed")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        need(canonical["phases"][phase]["status"] == "passed", "Canonical phase failed: " + phase)
    need(canonical["source_commit"] == os.environ["GITHUB_SHA"], "Canonical commit mismatch")
    need(set(canonical["requested_build_modules"]) == set(config["module_order"]),
         "Unexpected canonical module selection")
    for module in config["module_order"]:
        path = "lean/" + module.replace(".", "/") + ".lean"
        need(canonical["source_modules_sha256"][module] == config["file_sha256"][path],
             "Canonical source mismatch: " + module)
    need(canonical["verification_script_sha256"] == config["file_sha256"]["tools/verify.py"],
         "Canonical verifier mismatch")
    need(set(canonical["allowed_axioms"]) == {"propext", "Classical.choice", "Quot.sound"},
         "Allowed-axiom policy mismatch")
    prefix = Path(capture(["lake", "env", "lean", "--print-prefix"]))
    compiler = prefix / "bin/lean"
    canonical_lean_path = capture(["lake", "env", "printenv", "LEAN_PATH"])
    checker_root = LEAN / ".lake/lean4checker"
    checker = checker_root / ".lake/build/bin/lean4checker"
    need(checker.is_file(), "Canonical official checker binary unavailable")
    checker_commit = capture(["git", "-C", str(checker_root), "rev-parse", "HEAD"], cwd=ROOT)
    checker_tag = capture(["git", "-C", str(checker_root), "rev-parse", "v4.19.0^{commit}"], cwd=ROOT)
    need(checker_commit == checker_tag == "e11f65c651edd58d68ba260015d2bfde5102cd7f",
         "Official checker checkout is not the exact v4.19.0 commit")
    subprocess.run(["git", "-C", str(checker_root), "diff", "--exit-code", "HEAD", "--"], cwd=ROOT, check=True)
    overlay = EVIDENCE / "strict-overlay/lib/lean"
    overlay.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1",
               LEAN_PATH=str(overlay) + os.pathsep + canonical_lean_path,
               LEAN_SYSROOT=str(prefix))
    version = capture([str(compiler), "--version"], env=env)
    need(re.search(r"version 4\.19\.0\b", version) is not None, "Unexpected compiler version")
    REPORT.update({
        "source_commit": os.environ["GITHUB_SHA"], "branch": config["branch"],
        "manifest_sha256": EXPECTED_MANIFEST, "source_pins": pins_before,
        "canonical_receipt_sha256": sha(canonical_path),
        "canonical_report": str(canonical_path), "compiler": str(compiler),
        "compiler_sha256": sha(compiler), "compiler_version": version,
        "checker": str(checker), "checker_sha256": sha(checker),
        "checker_commit": checker_commit, "checker_tag": "v4.19.0",
        "LEAN_NUM_THREADS": "1", "LEAN_PATH": env["LEAN_PATH"],
        "strict_overlay": str(overlay), "scope": config["scope"],
        "old_local_object_receipts_rebound": False,
    })
    save()
    for module in config["module_order"]:
        relative = Path(*module.split("."))
        source = LEAN / relative.with_suffix(".lean")
        obj = overlay / relative.with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        need(not obj.exists(), "Strict overlay unexpectedly contains a previous target")
        expected = config["file_sha256"]["lean/" + relative.as_posix() + ".lean"]
        need(sha(source) == expected, "Source changed before strict build")
        imports_before = {r["module"]: r["object_sha256"] for r in REPORT["modules"]}
        for r in REPORT["modules"]:
            need(sha(r["object"]) == r["object_sha256"], "Prior strict dependency object changed")
        row = {"module": module, "source": str(source), "source_sha256": expected,
               "object": str(obj), "status": "incomplete", "prior_overlay_objects": imports_before}
        REPORT["modules"].append(row)
        save()
        row["compile"] = run_action("strict-" + module,
            [str(compiler), "-j1", "-DwarningAsError=true", "-o", str(obj), str(source)], env)
        need(obj.is_file(), "Strict build produced no object")
        row["object_sha256"] = sha(obj)
        canonical_obj = LEAN / ".lake/build/lib/lean" / relative.with_suffix(".olean")
        row["canonical_object_sha256"] = sha(canonical_obj)
        row["strict_canonical_objects_byte_identical"] = row["object_sha256"] == row["canonical_object_sha256"]
        save()
        row["replay"] = run_action("replay-" + module, [str(checker), module], env)
        need(sha(obj) == row["object_sha256"], "Object changed during replay")
        need(sha(source) == expected, "Source changed during replay")
        for prior in REPORT["modules"][:-1]:
            need(sha(prior["object"]) == prior["object_sha256"], "Dependency changed during replay")
        row["source_and_object_unchanged"] = True
        row["status"] = "passed"
        save()
    axiom_pattern = re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.M)
    grouped = {}
    for endpoint, module in config["endpoint_modules"].items():
        grouped.setdefault(module, []).append(endpoint)
    for index, (module, endpoints) in enumerate(sorted(grouped.items())):
        audit = EVIDENCE / ("Audit" + str(index) + ".lean")
        audit.write_text("prelude\nimport " + module + "\n" +
                         "".join("#print axioms " + endpoint + "\n" for endpoint in endpoints))
        action = run_action("audit-" + module,
                            [str(compiler), "-j1", "-DwarningAsError=true", str(audit)], env)
        text = Path(action["log"]).read_text().replace("\n ", " ")
        observed = {m.group(1): [a.strip() for a in (m.group(2) or "").split(",") if a.strip()]
                    for m in axiom_pattern.finditer(text)}
        for endpoint in endpoints:
            need(endpoint in observed, "Endpoint missing from strict audit: " + endpoint)
            need(set(observed[endpoint]) <= {"propext", "Classical.choice", "Quot.sound"},
                 "Unapproved axiom: " + endpoint)
        REPORT["endpoint_audits"].append({"module": module, "requested": endpoints,
            "observed_axioms": observed, "audit_source_sha256": sha(audit), "action": action})
        save()
    need(check_pins(config) == pins_before, "Package files changed during verification")
    for row in REPORT["modules"]:
        need(sha(row["object"]) == row["object_sha256"], "Final strict object mismatch")
    need(sha(compiler) == REPORT["compiler_sha256"], "Compiler changed during verification")
    need(sha(checker) == REPORT["checker_sha256"], "Official checker changed during verification")
    REPORT["status"] = "passed"
    REPORT["all_six_sources_strict_compiled_and_exact_objects_replayed"] = True
    REPORT["all_registered_endpoints_audited"] = True
    save()
    print(json.dumps({"status": "passed", "receipt": str(REPORT_PATH),
                      "receipt_sha256": sha(REPORT_PATH), "module_count": len(REPORT["modules"])}))

try:
    main()
except BaseException as error:
    REPORT["status"] = "failed"
    REPORT["failure"] = repr(error)
    save()
    traceback.print_exc()
    raise
