#!/usr/bin/env python3
"""Refresh metadata for an already accepted immutable Lean closure.
Only the named temporary publication branch is written. Main is never written.
"""
from __future__ import annotations
import hashlib, json, os, pathlib, re, resource, subprocess, sys, time

ROOT = pathlib.Path(__file__).resolve().parents[3]
HERE = pathlib.Path(__file__).resolve().parent
BRANCH = "research/aaec-canonical-right-publication-20261224"
REPO = "taco-jpg/p196-algorithm"
EVIDENCE = pathlib.Path(os.environ["RUNNER_TEMP"]) / "aaec-canonical-right-publication"
SHA = re.compile(r"[0-9a-f]{40}\Z")
START = time.monotonic()

def digest(data):
    return hashlib.sha256(data).hexdigest()

def write(name, value):
    p = EVIDENCE / name
    p.parent.mkdir(parents=True, exist_ok=True)
    tmp = p.with_name(p.name + ".tmp")
    tmp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    os.replace(tmp, p)

def git(*args, check=True, input=None):
    r = subprocess.run(["git", *args], cwd=ROOT, input=input,
                       capture_output=True, text=True, timeout=300)
    if check and r.returncode:
        raise RuntimeError("Git operation failed: " + args[0] + " exit " + str(r.returncode))
    return r

def remote_head(branch):
    rows = git("ls-remote", "--heads", "origin", "refs/heads/" + branch).stdout.splitlines()
    if len(rows) != 1:
        raise RuntimeError("Expected exactly one remote branch")
    sha, ref = rows[0].split("\t")
    if not SHA.fullmatch(sha) or ref != "refs/heads/" + branch:
        raise RuntimeError("Invalid remote branch advertisement")
    return sha

def root_entries(commit):
    r = git("ls-tree", "-z", commit).stdout
    return {row.split("\t", 1)[1]: row.split("\t", 1)[0]
            for row in r.split("\0") if row}

def names(*args):
    return set(filter(None, git(args[0], "-z", *args[1:]).stdout.split("\0")))

def verify_inputs(m, report):
    for name, pin in m["source_files"].items():
        b = (ROOT / name).read_bytes()
        assert digest(b) == pin["sha256"] and len(b) == pin["bytes"], name
    for name, sha in m["protected_source_pins"].items():
        assert digest((ROOT / name).read_bytes()) == sha, name
    current = names("ls-files", "--", "lean")
    current_modules = {p[5:-5].replace("/", ".") for p in current if p.endswith(".lean")}
    assert current_modules == set(report["source_modules_sha256"])
    for module, sha in report["source_modules_sha256"].items():
        p = ROOT / "lean" / (module.replace(".", "/") + ".lean")
        assert digest(p.read_bytes()) == sha, module
    assert not git("diff", "--name-only", m["accepted_source_commit"], "--",
                   "lean", "tools", "AGENTS.md").stdout.strip()
    return len(current_modules)

def run_gate(index, command):
    if time.monotonic() - START >= 1500:
        raise RuntimeError("Metadata job wall budget exhausted")
    log = EVIDENCE / ("gate-%02d.log" % index)
    begin = time.monotonic()
    with log.open("wb") as stream:
        p = subprocess.run(command, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT,
                           timeout=min(1200, max(1, 1500-(time.monotonic()-START))))
    row = {"command":command, "native_returncode":p.returncode,
           "wall_seconds":time.monotonic()-begin,
           "log":log.name, "log_sha256":digest(log.read_bytes())}
    if p.returncode:
        write("GATE_FAILURE.json", row)
        raise RuntimeError("Metadata gate " + str(index) + " failed, exit " + str(p.returncode))
    return row

def main():
    EVIDENCE.mkdir(parents=True, exist_ok=False)
    result = {"schema":"p196.canonical_publication.metadata_result.v1",
              "status":"RUNNING", "main_modified":False, "P196_decided":False,
              "new_Lean_compiles":0, "new_kernel_replays":0}
    write("RESULT.json", result)
    try:
        resource.setrlimit(resource.RLIMIT_AS, (8*1024**3, 8*1024**3))
        resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))
        if hasattr(os, "sched_getaffinity"):
            os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
        assert os.environ.get("GITHUB_REPOSITORY") == REPO
        assert os.environ.get("GITHUB_REF_NAME") == BRANCH
        head = git("rev-parse", "HEAD").stdout.strip()
        assert head == os.environ["GITHUB_SHA"] and SHA.fullmatch(head)
        assert not git("status", "--porcelain", "--untracked-files=all").stdout
        m = json.loads((HERE / "manifest.json").read_bytes())
        assert m["temporary_branch"] == BRANCH
        assert m["accepted_source_commit"] == "3f9c7b11fd03445bef34094afc33fdd6512778e1"
        assert m["base_main"] == "46709adaf956489187c3854b4c4370ed0cc55297"
        for name, pin in m["support_files"].items():
            b = (ROOT / name).read_bytes()
            assert digest(b) == pin["sha256"] and len(b) == pin["bytes"], name
        report = json.loads((HERE / "verification_report.json").read_bytes())
        assert report["status"] == "passed" and not report["errors"]
        assert report["source_commit"] == m["accepted_source_commit"]
        assert report["base"] == m["base_main"]
        assert report["mode"] == "changed"
        assert all(x["status"] == "passed" for x in report["phases"].values())
        assert report["phases"]["kernel_replay"]["requested_replay_count"] == 51
        assert report["phases"]["kernel_replay"]["incomplete_count"] == 0
        assert report["phases"]["axioms"]["endpoint_entries_checked"] == 124
        git("merge-base", "--is-ancestor", m["accepted_source_commit"], head)
        initial_delta = names("diff", "--name-only", m["accepted_source_commit"], head, "--")
        assert all(p.startswith("research/") or p in m["publication_files"] for p in initial_delta), initial_delta
        assert remote_head(BRANCH) == head
        main_head = remote_head("main")
        git("fetch", "--no-tags", "origin", main_head)
        git("merge-base", "--is-ancestor", m["base_main"], main_head)
        base_roots, live_roots = root_entries(m["base_main"]), root_entries(main_head)
        assert set(base_roots) == set(live_roots)
        assert all(v == live_roots[k] for k,v in base_roots.items() if k != "research"), "Main changed outside research"
        git("restore", "--source=" + main_head, "--staged", "--worktree", "--", "research")
        staged_tree = git("write-tree").stdout.strip()
        assert root_entries(staged_tree)["research"] == live_roots["research"]
        modules = verify_inputs(m, report)
        write("INPUT_BINDING.json", {"status":"PASS", "draft_commit":head,
            "observed_main":main_head, "accepted_source_commit":m["accepted_source_commit"],
            "proof_source_modules_unchanged":modules, "source_intake_files_unchanged":49,
            "research_tree":live_roots["research"], "other_main_root_entries_match_base":True,
            "actual_accepted_report_sha256":digest((HERE/"verification_report.json").read_bytes())})
        sys.path.insert(0, str(ROOT/"tools"))
        import research_catalog
        outputs = tuple(research_catalog.OUTPUTS)
        assert len(outputs) == 14
        commands = [
            [sys.executable,"-B","-m","unittest","discover","-s","tools","-p","test_*.py"],
            [sys.executable,"-B","tools/research_catalog.py","--write"],
            [sys.executable,"-B","tools/research_catalog.py","--check"],
            [sys.executable,"-B","tools/check_references.py","--check"],
            [sys.executable,"-B","tools/audit_checkpoints.py","--check"],
            [sys.executable,"-B","tools/audit_preservation.py","--check"],
            [sys.executable,"-B","calculation/new_structures/U44/test_alert_check.py"],
            [sys.executable,"-B","tools/verify.py","--changed",m["accepted_source_commit"]],
        ]
        steps = []
        for i, command in enumerate(commands):
            steps.append(run_gate(i, command))
            write("STEPS.json", {"status":"RUNNING", "steps":steps})
        verify_log = (EVIDENCE/"gate-07.log").read_text()
        assert "0 new/changed Lean file(s), 0 removed module(s); building 0 module(s); auditing 0 project(s)" in verify_log
        assert "ALL CHECKS PASSED (changed files only" in verify_log
        assert verify_inputs(m, report) == modules
        changed = names("diff","--name-only","HEAD","--") | names("ls-files","--others","--exclude-standard")
        assert all(p in outputs or p.startswith("research/") for p in changed), changed
        git("add", "--", *outputs)
        tree = git("write-tree").stdout.strip()
        assert root_entries(tree)["research"] == live_roots["research"]
        permitted = set(outputs) | set(m["source_files"]) | set(m["root_report_paths"]) | set(m["accepted_gate_paths"]) | set(m["publication_files"])
        publication_delta = names("diff","--name-only",main_head,tree,"--")
        assert publication_delta <= permitted, sorted(publication_delta-permitted)
        candidate = git("-c","user.name=github-actions[bot]",
                        "-c","user.email=41898282+github-actions[bot]@users.noreply.github.com",
                        "commit-tree",tree,"-p",main_head,"-p",head,
                        input="Integrate the accepted right-cap closure and refreshed canonical catalog\n").stdout.strip()
        assert SHA.fullmatch(candidate)
        assert git("rev-parse",candidate+"^1").stdout.strip() == main_head
        git("merge-base","--is-ancestor",m["accepted_source_commit"],candidate)
        hooks=EVIDENCE/"push-hooks";hooks.mkdir()
        hook=hooks/"pre-push"
        hook.write_text("#!/usr/bin/env python3\nimport sys\nrows=[x.split() for x in sys.stdin]\n"
            +"expected="+repr(head)+"\nref="+repr("refs/heads/"+BRANCH)+"\n"
            +"sys.exit(0 if len(rows)==1 and len(rows[0])==4 and rows[0][2]==ref and rows[0][3]==expected else 1)\n")
        hook.chmod(0o700)
        assert remote_head(BRANCH)==head
        result.update(status="TEMP_BRANCH_PUSH_IN_FLIGHT", candidate_commit=candidate,
                      candidate_tree=tree, observed_main=main_head, draft_commit=head,
                      steps=steps, source_inputs_unchanged=True,
                      changed_from_main=sorted(publication_delta),
                      generated_catalog={p:{"sha256":digest((ROOT/p).read_bytes()),"bytes":(ROOT/p).stat().st_size} for p in outputs},
                      main_modified=False)
        write("RESULT.json",result)
        pushed=git("-c","core.hooksPath="+str(hooks),"push","--porcelain","origin",
                   candidate+":refs/heads/"+BRANCH,check=False)
        observed=remote_head(BRANCH)
        result.update(push_native_returncode=pushed.returncode, observed_temporary_head=observed)
        if observed!=candidate:
            raise RuntimeError("Temporary-branch publication not confirmed; no automatic retry")
        observed_main_after=remote_head("main")
        result.update(status="CATALOG_CANDIDATE_PUBLISHED_TO_TEMP_BRANCH",
            main_snapshot_still_current=observed_main_after==main_head,
            observed_main_after=observed_main_after,
            main_ref_update_requires_final_expected_head_review=True,
            new_Lean_compiles=0,new_kernel_replays=0,
            wall_seconds=time.monotonic()-START)
        write("STEPS.json",{"status":"PASS","steps":steps})
        write("RESULT.json",result)
        print(json.dumps({k:result[k] for k in ["status","candidate_commit","observed_main","main_snapshot_still_current","main_modified","new_Lean_compiles","new_kernel_replays"]},sort_keys=True))
        return 0
    except Exception as exc:
        result.update(status="FAILED_OR_UNCONFIRMED",error=type(exc).__name__+": "+str(exc),
                      wall_seconds=time.monotonic()-START)
        write("RESULT.json",result)
        print(json.dumps({"status":result["status"],"error":result["error"]},sort_keys=True))
        return 1

if __name__=="__main__":
    raise SystemExit(main())
