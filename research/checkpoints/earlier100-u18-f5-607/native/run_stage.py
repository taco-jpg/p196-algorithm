import argparse, datetime, hashlib, json, os, re, resource, shutil, signal, subprocess, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MODULE = "P196.Direct196Nongrowth.Earlier100U18RankRestriction"
REL = Path(*MODULE.split("."))
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def write(path, value):
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2) + "\n")
    temporary.replace(path)

def limits():
    resource.setrlimit(resource.RLIMIT_CPU, (180, 180))
    resource.setrlimit(resource.RLIMIT_AS, (6 * 1024**3, 6 * 1024**3))

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("stage", choices=["compile", "replay", "audit"])
    parser.add_argument("attempt")
    parser.add_argument("--object-sha")
    args = parser.parse_args()
    plan = json.loads((ROOT / "INPUT.json").read_text())
    attempt = ROOT / "attempts" / args.attempt
    attempt.mkdir(parents=True, exist_ok=False)
    source = ROOT / REL.with_suffix(".lean")
    obj = ROOT / REL.with_suffix(".olean")
    audit = ROOT / "AuditU18RankRestriction.lean"
    source_pin, audit_pin = sha(source), sha(audit)
    assert source_pin == plan["source_sha256"]
    assert audit_pin == plan["audit_sha256"]
    assert sha(Path(plan["compiler"])) == plan["compiler_sha256"]
    assert sha(Path(plan["checker"])) == plan["checker_sha256"]
    for provider in plan["providers"]:
        assert sha(Path(provider["source_path"])) == provider["source_sha256"]
        assert sha(Path(provider["object_path"])) == provider["object_sha256"]
    shutil.copyfile(source, attempt / "source.lean")
    shutil.copyfile(audit, attempt / "audit.lean")
    if args.stage == "compile":
        assert not obj.exists(), "Preserve any prior object before a fresh compile"
        command = [plan["compiler"], "-j1", "-s65536", "-DElab.async=false",
                   "-DwarningAsError=true", "-DautoImplicit=false",
                   "-o", str(REL.with_suffix(".olean")), str(REL.with_suffix(".lean"))]
    elif args.stage == "replay":
        assert args.object_sha and sha(obj) == args.object_sha
        command = [plan["checker"], MODULE]
    else:
        assert args.object_sha and sha(obj) == args.object_sha
        command = [plan["compiler"], "-j1", "-s65536", "-DElab.async=false",
                   "-DwarningAsError=true", "-DautoImplicit=false", audit.name]
    record = {"stage": args.stage, "attempt": args.attempt, "status": "STARTED",
              "source_sha256": source_pin, "audit_sha256": audit_pin,
              "expected_object_sha256": args.object_sha, "command": command,
              "cwd": str(ROOT), "LEAN_PATH": str(ROOT),
              "compiler_sha256": plan["compiler_sha256"],
              "checker_sha256": plan["checker_sha256"],
              "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
              "limits": {"wall_seconds": 240, "cpu_seconds": 180, "address_space_gib": 6},
              "provider_count": len(plan["providers"]), "provider_native_calls": 0}
    write(attempt / "started.json", record)
    environment = os.environ.copy()
    environment["LEAN_PATH"] = str(ROOT)
    environment["PATH"] = str(Path(plan["compiler"]).parent) + os.pathsep + environment.get("PATH", "")
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    start = time.monotonic()
    timed_out = False
    with (attempt / "output.log").open("wb") as log:
        try:
            process = subprocess.Popen(command, cwd=ROOT, env=environment, stdout=log,
                                       stderr=subprocess.STDOUT, start_new_session=True,
                                       preexec_fn=limits)
        except Exception as error:
            record.update(status="FAILED_TO_LAUNCH", native_invocations=0,
                          error=type(error).__name__ + ": " + str(error))
            write(attempt / "result.json", record)
            raise
        record["pid"] = process.pid
        write(attempt / "started.json", record)
        try:
            returncode = process.wait(timeout=240)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGKILL)
            returncode = process.wait()
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    text = (attempt / "output.log").read_text(errors="replace")
    matches = list(re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text, re.S))
    axiom_lines = [match.group(0) for match in matches]
    permitted = True
    for match in matches:
        names = {part.strip() for part in match.group(2).split(",") if part.strip()}
        permitted = permitted and names <= ALLOWED
        permitted = permitted and match.group(1) == MODULE + ".actual196_u18_fourth_fifth_restriction"
    unchanged = sha(source) == source_pin and sha(audit) == audit_pin
    for provider in plan["providers"]:
        unchanged = unchanged and sha(Path(provider["source_path"])) == provider["source_sha256"]
        unchanged = unchanged and sha(Path(provider["object_path"])) == provider["object_sha256"]
    object_pin = sha(obj) if obj.exists() else None
    if args.stage != "compile":
        unchanged = unchanged and object_pin == args.object_sha
    accepted = returncode == 0 and not timed_out and permitted and unchanged
    if args.stage in ["compile", "audit"]:
        accepted = accepted and len(axiom_lines) == 1
    if args.stage == "compile":
        accepted = accepted and object_pin is not None
    record.update(status="PASS" if accepted else "FAIL", returncode=returncode,
                  timeout=timed_out, wall_seconds=time.monotonic()-start,
                  child_user_seconds=after.ru_utime-before.ru_utime,
                  child_system_seconds=after.ru_stime-before.ru_stime,
                  max_rss_kib=after.ru_maxrss, native_invocations=1,
                  log_sha256=sha(attempt / "output.log"),
                  object_sha256=object_pin, object_bytes=obj.stat().st_size if obj.exists() else None,
                  axiom_lines=axiom_lines, permitted_axioms=permitted,
                  source_audit_providers_unchanged=unchanged,
                  finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat())
    if obj.exists() and args.stage == "compile":
        shutil.copyfile(obj, attempt / "emitted.olean")
    write(attempt / "result.json", record)
    print(json.dumps(record, indent=2))
    if not accepted:
        raise SystemExit(1)

if __name__ == "__main__":
    main()
