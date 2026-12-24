"""Publication-only recovery. No compiler, Lake, checker, or verifier is invoked."""
import hashlib, json, os, re, runpy, subprocess, sys
from pathlib import Path

ROOT = Path(os.environ["GATE_ROOT"])
CONFIG = (ROOT / "INPUTS.json").read_bytes()
assert hashlib.sha256(CONFIG).hexdigest() == os.environ["INPUTS_SHA256"]
CFG = json.loads(CONFIG)
assert CFG["ready"] is True and CFG["mode"] == "publication-only"
for relative, pin in CFG["support_files"].items():
    data = (ROOT / relative).read_bytes()
    assert len(data) == pin["bytes"] and hashlib.sha256(data).hexdigest() == pin["sha256"]
P = runpy.run_path(str(ROOT / "paired37.py"))
OUT = Path("reports/research/W20DownstreamPublication")
REPORT = Path(CFG["accepted37"]["report"])

def guard(initial=True):
    current = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    P["need"](current == os.environ["GITHUB_SHA"], "Checkout differs from current run")
    P["need"](os.environ["GITHUB_REF_NAME"] == P["ORIGINAL_BRANCH"], "Publication branch differs")
    now = subprocess.check_output(["git", "rev-parse", "HEAD:lean"], text=True).strip()
    old = subprocess.check_output(["git", "rev-parse", P["ORIGINAL_SOURCE"] + ":lean"],
                                  text=True).strip()
    P["need"](now == old, "Mathematical source or registry tree changed")
    for name in CFG["protected_paths"]:
        P["need"](Path(name).read_bytes() == P["git_bytes"](P["ORIGINAL_SOURCE"], name),
                  "Protected verifier or policy changed: " + name)
    for path, pin in (CFG["report_repairs"].items() if initial else []):
        P["need"](Path(path).stat().st_size == pin["bytes"] and P["sha"](path) == pin["sha256"],
                  "Reviewed report repair differs: " + path)
    P["need"](not Path("lean/.lake").exists() and not Path("lean/.lake").is_symlink(),
              "Publication recovery must not use or mutate a Lean cache")
    return current

def historical_commits():
    tracked = subprocess.check_output(["git", "ls-files", "-z"]).split(b"\0")
    commits = {P["ORIGINAL_SOURCE"], P["RETENTION_COMMIT"]}
    for raw in tracked:
        if not raw:
            continue
        path = Path(os.fsdecode(raw))
        if path.suffix == ".json" and "manifest" in path.name.lower():
            try:
                data = json.loads(path.read_bytes())
            except (ValueError, OSError):
                continue
            if isinstance(data, dict):
                commit = data.get("source_commit")
                if isinstance(commit, str) and re.fullmatch(r"[0-9a-f]{40}", commit):
                    commits.add(commit)
    for commit in sorted(commits):
        P["fetch_commit"](commit)
    return sorted(commits)

def report_updates(final):
    receipt = P["json_read"](REPORT / "verification.json")
    label = ("passed" if final else "pending")
    for project in receipt["requested_audit_projects"]:
        path = Path("reports", project + ".md")
        source = path.read_text()
        P["need"](len(re.findall(r"^Status:.*$", source, flags=re.M)) == 1,
                  "Expected one canonical report status")
        status = ("Status: Lean-verified for this exact changed-source cohort "
                  "(37 modules / 105 endpoints); original canonical run passed all "
                  "mathematical and resource checks; publication-only maintenance " + label + ".")
        source = re.sub(r"^Status:.*$", status, source, count=1, flags=re.M)
        begin, end = "<!-- accepted37-publication-start -->", "<!-- accepted37-publication-end -->"
        block = (
            begin + "\n\n"
            "## Accepted mathematical evidence and publication recovery\n\n"
            "Original source ccbf3ecfc80499ac180441c4b80ec8a8f921669d passed all37 "
            "selected builds,35 fresh official kernel replays,2 exact-key reuses, "
            "and105 endpoint axiom audits. Every observed axiom was allowed. "
            "The cumulative compile-plus-replay limit was met for each new object; "
            "the largest recorded total was640.578810531 seconds. "
            "The original Actions run51600787017 remains recorded as failed because "
            "its later repository-reference maintenance step failed. No proof is rerun "
            "by this publication recovery.\n\n"
            "[Original canonical receipt](research/W20DownstreamIntegration/verification.json) · "
            "[Original resource receipt](research/W20DownstreamIntegration/resource-monitor.json) · "
            "[Publication recovery](research/W20DownstreamPublication/publication.json)\n\n"
            "The lower-level Terminal53 profile/discharge APIs retain their stated "
            "premises; the accepted Terminal53Caps endpoints use the separately "
            "accepted original-cap boundary theorem. No cap witness or P196 decision "
            "is asserted by this cohort.\n\n" + end + "\n")
        if begin in source:
            P["need"](source.count(begin) == source.count(end) == 1, "Malformed recovery block")
            source = source[:source.index(begin)] + block + source[source.index(end)+len(end):].lstrip("\n")
        else:
            source = source.rstrip() + "\n\n" + block
        path.write_text(source)

def prepare():
    current = guard()
    commits = historical_commits()
    P["materialize_original"]()
    result, _ = P["authenticate_math"]()
    result.update({"publication_source_commit": current, "historical_commits_fetched": commits})
    P["write_json"](OUT / "prepare.json", result)
    P["write_json"](OUT / "publication.json", {
        "schema": "w20-original-math-publication-recovery-v1", "status": "maintenance-pending",
        "source_commit": current, "original_run": result["original_run"],
        "new_lean_invocations": [], "source_registry_unchanged": True})
    report_updates(False)
    print("Original mathematical acceptance authenticated; only repository maintenance follows.")


def maintenance(final):
    stage = "final" if final else "first"
    commands = CFG["accepted37_publication"]["maintenance_commands"]
    if final:
        commands = commands[1:]
    log = Path(os.environ["RUNNER_TEMP"], "w20-publication-maintenance-" + stage + ".log")
    result = {"stage": stage, "commands": commands, "results": [], "status": "running"}
    target = log.with_suffix(".json")
    with log.open("w") as stream:
        for command in commands:
            print("+ " + " ".join(command), file=stream, flush=True)
            completed = subprocess.run(command, stdout=subprocess.PIPE,
                                       stderr=subprocess.STDOUT, text=True, timeout=600)
            stream.write(completed.stdout)
            stream.flush()
            print(completed.stdout, end="", flush=True)
            result["results"].append({"command": command, "returncode": completed.returncode})
            if completed.returncode:
                result["status"] = "failed"
                P["write_json"](target, result)
                raise SystemExit(completed.returncode)
    result["status"] = "passed"
    result["log_sha256"] = P["sha"](log)
    P["write_json"](target, result)

def finalize():
    current = guard(False)
    prepared = P["json_read"](OUT / "prepare.json")
    P["need"](prepared["publication_source_commit"] == current, "Preparation source differs")
    result, _ = P["authenticate_math"]()
    P["need"](prepared["accepted_module_keys"] == result["accepted_module_keys"]
              and prepared["prior_resource"] == result["prior_resource"],
              "Mathematical evidence changed during maintenance")
    log = Path(os.environ["RUNNER_TEMP"], "w20-publication-maintenance-first.log")
    P["need"](log.is_file(), "First maintenance evidence missing")
    maintenance_result = P["json_read"](log.with_suffix(".json"))
    P["need"](maintenance_result["status"] == "passed"
              and maintenance_result["commands"] == CFG["accepted37_publication"]["maintenance_commands"]
              and all(x["returncode"] == 0 for x in maintenance_result["results"]),
              "First maintenance did not pass")
    receipt = dict(result)
    receipt.update({
        "schema": "w20-original-math-publication-recovery-v1",
        "status": "maintenance-passed-original-math-preserved",
        "source_commit": current, "run_id": int(os.environ["GITHUB_RUN_ID"]),
        "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
        "workflow": P["RECOVERY_WORKFLOW"], "branch": P["ORIGINAL_BRANCH"],
        "workflow_sha256": P["sha"](P["RECOVERY_WORKFLOW"]),
        "publication_script_sha256": P["sha"](ROOT / "publication.py"),
        "adapter_sha256": P["sha"](ROOT / "paired37.py"),
        "inputs_sha256": hashlib.sha256(CONFIG).hexdigest(),
        "maintenance_commands": CFG["accepted37_publication"]["maintenance_commands"],
        "maintenance_log_sha256": P["sha"](log),
        "source_registry_unchanged": True, "new_lean_invocations": [],
        "whole_original_run_reclassified": False,
        "publication_run_must_finish_successfully_for_reuse": True,
    })
    P["write_json"](OUT / "publication.json", receipt)
    report_updates(True)
    print("Original mathematical evidence retained; final maintenance validation follows.")

def publish():
    guard(False)
    final_check = P["json_read"](Path(os.environ["RUNNER_TEMP"], "w20-publication-maintenance-final.json"))
    P["need"](final_check["status"] == "passed"
              and final_check["commands"] == CFG["accepted37_publication"]["maintenance_commands"][1:]
              and all(x["returncode"] == 0 for x in final_check["results"]),
              "Final maintenance did not pass")
    receipt = P["json_read"](OUT / "publication.json")
    P["need"](receipt["status"] == "maintenance-passed-original-math-preserved",
              "Final publication receipt missing")
    allowed_reports = {str(REPORT / name) for name in CFG["accepted37"]["files"]}
    allowed_reports |= {str(OUT / name) for name in ("prepare.json", "publication.json")}
    allowed_reports |= {"reports/" + name + ".md" for name in CFG["accepted37"]["projects"]}
    sys.path.insert(0, str(Path("tools").resolve()))
    from research_catalog import OUTPUTS
    allowed = set(OUTPUTS) | {"docs/audit/checkpoint_audit.json", "docs/audit/frozen_source_map.tsv"} | allowed_reports
    changes = subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=all", "-z"]).split(b"\0")
    for raw in changes:
        if not raw:
            continue
        path = os.fsdecode(raw[3:])
        P["need"](path in allowed,
                  "Unexpected publication working-tree change: " + path)
    branch = P["ORIGINAL_BRANCH"]
    remote = subprocess.check_output(["git", "ls-remote", "origin",
                                      "refs/heads/" + branch], text=True).split()
    P["need"](remote and remote[0] == os.environ["GITHUB_SHA"],
              "Branch advanced; publication must not overwrite another contribution")
    subprocess.run(["git", "config", "user.name", "github-actions[bot]"], check=True)
    subprocess.run(["git", "config", "user.email",
                    "41898282+github-actions[bot]@users.noreply.github.com"], check=True)
    subprocess.run(["git", "add", "--", *sorted(allowed)], check=True)
    P["need"](subprocess.run(["git", "diff", "--cached", "--quiet"]).returncode == 1,
              "No publication evidence staged")
    staged = subprocess.check_output(["git", "diff", "--cached", "--name-only"], text=True).splitlines()
    P["need"](all(path in allowed for path in staged),
              "Unexpected staged publication path")
    subprocess.run(["git", "commit", "-m",
                    "Publish original W20 accepted37 evidence after maintenance-only recovery [skip ci]"],
                   check=True)
    subprocess.run(["git", "push", "origin", "HEAD:refs/heads/" + branch], check=True)

if __name__ == "__main__":
    commands = {"prepare": prepare, "finalize": finalize, "publish": publish,
                "maintenance-first": lambda: maintenance(False),
                "maintenance-final": lambda: maintenance(True)}
    P["need"](len(sys.argv) == 2 and sys.argv[1] in commands, "Expected prepare|maintenance-first|finalize|maintenance-final|publish")
    commands[sys.argv[1]]()
