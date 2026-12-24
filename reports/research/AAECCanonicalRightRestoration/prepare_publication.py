#!/usr/bin/env python3
"""Restore accepted source files on current main and refresh its metadata.
Retain a local unreferenced candidate and exact object pack; write no remote refs.
"""
from __future__ import annotations
import hashlib, json, os, pathlib, re, resource, subprocess, sys, time

ROOT = pathlib.Path(__file__).resolve().parents[3]
HERE = pathlib.Path(__file__).resolve().parent
BRANCH = "research/aaec-canonical-source-restoration-01"
REPO = "taco-jpg/p196-algorithm"
EVIDENCE = pathlib.Path(os.environ["RUNNER_TEMP"]) / "aaec-canonical-source-restoration"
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

def object_id(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def checked_path(name):
    p = pathlib.PurePosixPath(name)
    assert isinstance(name, str) and name and not p.is_absolute()
    assert str(p) == name and ".." not in p.parts and "\0" not in name
    return name

def file_at(commit, name):
    checked_path(name)
    rows = git("ls-tree", "-z", commit, "--", name).stdout.split("\0")
    rows = [x for x in rows if x]
    if not rows:
        return None
    assert len(rows) == 1
    meta, found = rows[0].split("\t", 1)
    mode, kind, sha = meta.split()
    assert found == name and mode == "100644" and kind == "blob"
    assert SHA.fullmatch(sha)
    return sha

def subtree(commit, name):
    value = git("rev-parse", commit + ":" + name).stdout.strip()
    assert SHA.fullmatch(value)
    return value

def check_file(name, pin):
    checked_path(name)
    p = ROOT / name
    assert p.is_file() and not p.is_symlink(), name
    raw = p.read_bytes()
    assert len(raw) == pin["bytes"] and object_id(raw) == pin["git_blob"], name
    if pin.get("sha256"):
        assert digest(raw) == pin["sha256"], name
    return raw

def check_accepted_report(report, specification):
    assert report["status"] == "passed" and not report["errors"]
    assert report["mode"] == "changed"
    assert report["source_commit"] == specification["commit"]
    assert report["base"] == specification["base"]
    assert all(x["status"] == "passed" for x in report["phases"].values())
    assert report["phases"]["build"]["returncode"] == 0
    assert report["phases"]["kernel_replay"]["requested_replay_count"] == specification["requested_replays"]
    assert report["phases"]["kernel_replay"]["incomplete_count"] == 0
    assert report["phases"]["axioms"]["endpoint_entries_checked"] == specification["endpoint_entries"]
    assert report["verification_script_sha256"] == "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
    assert report["verification_support_sha256"]["lean_source.py"] == "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
    assert report["allowed_axioms"] == ["Classical.choice", "Quot.sound", "propext"]

def accepted_union(m, report):
    spec = m["foreign_accepted_W20"]
    git("fetch", "--no-tags", "origin", spec["commit"])
    foreign = json.loads(check_file(spec["report_path"], m["support_files"][spec["report_path"]]))
    ledger = json.loads(check_file(spec["actual_ledger_path"], m["support_files"][spec["actual_ledger_path"]]))
    check_accepted_report(foreign, spec)
    assert foreign["toolchain"] == report["toolchain"] == "leanprover/lean4:v4.19.0"
    assert foreign["compiler_version"] == report["compiler_version"] == "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"
    resources = json.loads(check_file(spec["resource_path"], m["support_files"][spec["resource_path"]]))
    assert resources["status"] == "passed" and resources["canonical_returncode"] == 0
    assert resources["source_commit"] == spec["commit"] and resources["violations"] == []
    assert resources["termination"] is None and resources["replay_ledger_modified_by_monitor"] is False
    assert resources["canonical_verifier_sha256"] == foreign["verification_script_sha256"]
    assert resources["command"][:4] == ["python3","tools/verify.py","--changed",spec["base"]]
    assert resources["module_limit_seconds"] == resources["invocation_limit_seconds"] == 1200
    assert resources["memory_limit_bytes"] <= 8*1024**3
    replays = [x for x in resources["invocations"] if x["kind"] == "replay" and x["module"] in spec["modules"]]
    assert {x["module"] for x in replays} == set(spec["first_replay_modules"])
    assert len(replays) == 10
    assert all(x["mode"] == "compiled" and x["executable"].endswith("/lean/.lake/lean4checker/.lake/build/bin/lean4checker")
               and x["command"] == [x["executable"],x["module"]] for x in replays)
    assert foreign["phases"]["kernel_replay"]["accepted_unchanged_count"] == 40
    assert foreign["phases"]["kernel_replay"]["module_count"] == 50
    assert set(foreign["requested_build_modules"]) == set(spec["modules"])
    assert set(foreign["requested_audit_projects"]) == set(spec["projects"])
    assert set(foreign["phases"]["kernel_replay"]["accepted_module_keys"]) == set(spec["modules"])
    assert all(ledger[k] == v for k,v in foreign["phases"]["kernel_replay"]["accepted_module_keys"].items())
    expected = dict(report["source_modules_sha256"])
    sys.path.insert(0, str(ROOT / "tools"))
    import lean_source
    graph = {}
    for module, pin in spec["import_closure"].items():
        raw = check_file(pin["path"], pin)
        assert digest(raw) == foreign["source_modules_sha256"][module]
        assert file_at(spec["commit"], pin["path"]) == pin["git_blob"]
        if module in expected:
            assert expected[module] == pin["sha256"]
        graph[module] = lean_source.imports(raw.decode())
        assert graph[module] == pin["imports"]
        assert all(not d.startswith("P196.") or d in spec["import_closure"] for d in graph[module])
    closure, todo = set(), list(spec["modules"])
    while todo:
        module = todo.pop()
        if module in closure:
            continue
        closure.add(module)
        todo.extend(d for d in graph[module] if d.startswith("P196."))
    assert closure == set(spec["import_closure"]) and len(closure) == 87
    assert len(set(report["source_modules_sha256"]) & closure) == 39
    for name, pin in spec["source_files"].items():
        check_file(name, pin)
        assert file_at(spec["commit"], name) == pin["git_blob"]
        module = name[5:-5].replace("/", ".")
        assert module in spec["modules"] and pin["sha256"] == foreign["source_modules_sha256"][module]
        if module in expected:
            assert expected[module] == pin["sha256"]
        expected[module] = pin["sha256"]
    for name, pin in spec["registry_files"].items():
        check_file(name, pin)
        assert file_at(spec["commit"], name) == pin["git_blob"]
    assert len(expected) == 7000
    assert set(expected) - set(report["source_modules_sha256"]) == set(spec["added_modules"])
    return expected

def verify_inputs(m, report, main_head, metadata_before):
    for name, pin in m["restored_files"].items():
        check_file(name, pin)
    for name, pin in m["support_files"].items():
        check_file(name, pin)
    for name, sha in m["protected_source_pins"].items():
        assert digest((ROOT / name).read_bytes()) == sha, name
    current = names("ls-files", "--", "lean/P196")
    current_modules = {p[5:-5].replace("/", ".") for p in current if p.endswith(".lean")}
    expected_sources = accepted_union(m, report)
    assert current_modules == set(expected_sources)
    for module, sha in expected_sources.items():
        p = ROOT / "lean" / (module.replace(".", "/") + ".lean")
        assert p.is_file() and not p.is_symlink() and digest(p.read_bytes()) == sha, module
    assert names("diff", "--name-only", m["accepted_four"]["commit"], "--", "lean") == set(m["foreign_accepted_W20"]["added_paths"])
    assert not git("diff", "--name-only", main_head, "--", "tools", "AGENTS.md",
                   ".github/workflows/verify.yml").stdout.strip()
    tree = git("write-tree").stdout.strip()
    assert subtree(tree, "lean") == m["reconciled_Lean_tree"]
    assert subtree(tree, "tools") == m["current_tools_tree"]
    assert subtree(tree, "research") == subtree(main_head, "research")
    merged = json.loads((ROOT / m["preservation_metadata_path"]).read_bytes())
    assert merged[m["preservation_owned_key"]] == m["preservation_owned_value"]
    foreign = dict(merged)
    foreign.pop(m["preservation_owned_key"])
    assert foreign == {k:v for k,v in metadata_before.items() if k != m["preservation_owned_key"]}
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

def retain_candidate_pack(candidate, main_head, head):
    assert SHA.fullmatch(candidate) and SHA.fullmatch(main_head) and SHA.fullmatch(head)
    assert git("rev-parse", candidate + "^1").stdout.strip() == main_head
    assert git("rev-parse", candidate + "^2").stdout.strip() == head
    pack = EVIDENCE / "candidate.pack"
    error_log = EVIDENCE / "candidate-pack.log"
    remaining = 1500 - (time.monotonic() - START)
    if remaining <= 0:
        raise RuntimeError("Metadata job wall budget exhausted before candidate retention")
    with pack.open("xb") as out, error_log.open("xb") as err:
        process = subprocess.run(
            ["git", "pack-objects", "--revs", "--stdout"],
            input=(candidate + "\n^" + main_head + "\n^" + head + "\n").encode("ascii"),
            cwd=ROOT, stdout=out, stderr=err, timeout=min(180, remaining))
    assert process.returncode == 0, "Candidate pack creation failed"
    assert 0 < pack.stat().st_size <= 32 * 1024**2, "Candidate pack exceeds its retention bound"
    remaining = 1500 - (time.monotonic() - START)
    if remaining <= 0:
        raise RuntimeError("Metadata job wall budget exhausted before candidate pack validation")
    verified = subprocess.run(
        ["git", "index-pack", "--strict", str(pack)], cwd=ROOT,
        capture_output=True, text=True, timeout=min(180, remaining))
    assert verified.returncode == 0, "Candidate pack validation failed"
    assert SHA.fullmatch(verified.stdout.strip()), "Unexpected candidate pack identity"
    index = pack.with_suffix(".idx")
    assert index.is_file() and not index.is_symlink() and index.stat().st_size <= 1024**2
    return {
        "status":"PASS", "native_pack_returncode":process.returncode,
        "native_index_returncode":verified.returncode,
        "pack_sha1":verified.stdout.strip(),
        "pack":{"file":pack.name,"sha256":digest(pack.read_bytes()),"bytes":pack.stat().st_size},
        "index":{"file":index.name,"sha256":digest(index.read_bytes()),"bytes":index.stat().st_size},
        "excluded_existing_parents":[main_head,head], "remote_ref_mutations":0
    }

def main():
    EVIDENCE.mkdir(parents=True, exist_ok=False)
    result = {"schema":"p196.canonical_restoration.metadata_result.v1",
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
        assert m["accepted_four"]["commit"] == "bda1a0c169131c1970327fdbf53c553123af75a8"
        assert m["accepted_51"]["commit"] == "3f9c7b11fd03445bef34094afc33fdd6512778e1"
        assert m["accepted_Lean_tree"] == "474263adf52c3fde990a5e3e54cc3b36012416dc"
        assert m["reconciled_Lean_tree"] == "84dff00761c79cb12a77cf689159bd5e85198115"
        assert subtree(head, "lean") == m["reconciled_Lean_tree"]
        assert m["metadata_comparison_base"] == "authenticated_frozen_union_draft_head"
        for name, pin in m["support_files"].items():
            check_file(name, pin)
        for name, pin in m["restored_files"].items():
            check_file(name, pin)
        report = json.loads((HERE / "evidence/accepted4_verification_report.json").read_bytes())
        old_report = json.loads((HERE / "evidence/accepted51_verification_report.json").read_bytes())
        check_accepted_report(report, m["accepted_four"])
        check_accepted_report(old_report, m["accepted_51"])
        assert len(report["source_modules_sha256"]) == 6952
        assert len(old_report["source_modules_sha256"]) == 6948
        assert all(report["source_modules_sha256"].get(k) == v
                   for k,v in old_report["source_modules_sha256"].items())
        assert set(report["source_modules_sha256"]) - set(old_report["source_modules_sha256"]) == set(m["new_four_modules"])
        git("merge-base", "--is-ancestor", m["accepted_four"]["commit"], head)
        git("merge-base", "--is-ancestor", m["main_snapshot"], head)
        initial_delta = names("diff", "--name-only", m["main_snapshot"], head, "--")
        allowed_payload = set(m["restored_files"]) | set(m["publication_files"]) | {m["preservation_metadata_path"]}
        assert initial_delta <= allowed_payload, sorted(initial_delta-allowed_payload)
        assert m["publication_mode"] == "local_unreferenced_candidate"
        assert m["temporary_branch_write"] is False and m["main_ref_mutations"] == 0
        assert m["input_commit_selection"] == "reviewed_exact_GITHUB_SHA_in_native_launcher"

        main_head = remote_head("main")
        git("fetch", "--no-tags", "origin", main_head)
        git("merge-base", "--is-ancestor", m["main_snapshot"], main_head)
        assert subtree(main_head, "tools") == m["current_tools_tree"], "Current owner tools advanced; review the new tree"
        assert file_at(main_head, "AGENTS.md") == m["protected_git_blobs"]["AGENTS.md"]
        assert file_at(main_head, ".github/workflows/verify.yml") == m["protected_git_blobs"][".github/workflows/verify.yml"]
        preimages = {}
        for name, pin in m["restored_files"].items():
            actual = file_at(main_head, name)
            permitted = {None, pin["git_blob"]} | set(pin.get("accepted_old_preimages", []))
            assert actual in permitted, "Unreviewed current-main conflict: " + name
            preimages[name] = actual
        for name in m["publication_files"]:
            actual = file_at(main_head, name)
            expected = file_at(head, name)
            assert expected and actual in (None, expected), "Publication path already changed: " + name
        metadata_before = json.loads(git("show", main_head + ":" + m["preservation_metadata_path"]).stdout)
        key = m["preservation_owned_key"]
        assert key not in metadata_before or metadata_before[key] == m["preservation_owned_value"], "Owned preservation entry conflicts"
        metadata_after = dict(metadata_before)
        metadata_after[key] = m["preservation_owned_value"]

        git("read-tree", "--reset", "-u", main_head)
        payload = sorted(set(m["restored_files"]) | set(m["publication_files"]))
        git("restore", "--source=" + head, "--staged", "--worktree", "--", *payload)
        (ROOT / m["preservation_metadata_path"]).write_text(json.dumps(metadata_after, indent=2) + "\n")
        git("add", "--", m["preservation_metadata_path"])
        modules = verify_inputs(m, report, main_head, metadata_before)
        input_tree = git("write-tree").stdout.strip()
        assert names("diff", "--name-only", main_head, input_tree, "--") <= allowed_payload
        write("INPUT_BINDING.json", {
            "status":"PASS", "draft_commit":head, "observed_main":main_head,
            "accepted_old_commit":m["accepted_51"]["commit"], "accepted_four_commit":m["accepted_four"]["commit"],
            "accepted_full_Lean_tree":m["accepted_Lean_tree"], "reconciled_Lean_tree":m["reconciled_Lean_tree"],
            "source_modules_unchanged":modules, "metadata_comparison_commit":head,
            "W20_acceptance_commit":m["foreign_accepted_W20"]["commit"],
            "W20_report_sha256":m["foreign_accepted_W20"]["report_sha256"],
            "combined_native_acceptance_claimed":False,
            "current_tools_tree_preserved":m["current_tools_tree"], "current_research_tree_preserved":subtree(main_head,"research"),
            "restored_file_preimages":preimages, "preservation_foreign_keys_preserved":True,
            "accepted_four_report_sha256":digest((HERE/"evidence/accepted4_verification_report.json").read_bytes()),
            "accepted_old_report_sha256":digest((HERE/"evidence/accepted51_verification_report.json").read_bytes()),
            "ancestry_is_not_active_source_presence":True
        })
        sys.path.insert(0, str(ROOT/"tools"))
        import research_catalog
        outputs = tuple(research_catalog.OUTPUTS)
        assert len(outputs) == 14 and all(p.startswith("docs/") for p in outputs)
        commands = [
            [sys.executable,"-B","-m","unittest","discover","-s","tools","-p","test_*.py"],
            [sys.executable,"-B","tools/research_catalog.py","--write"],
            [sys.executable,"-B","tools/research_catalog.py","--check"],
            [sys.executable,"-B","tools/check_references.py","--check"],
            [sys.executable,"-B","tools/audit_checkpoints.py","--check"],
            [sys.executable,"-B","tools/audit_preservation.py","--check"],
            [sys.executable,"-B","calculation/new_structures/U44/test_alert_check.py"],
            [sys.executable,"-B","tools/verify.py","--changed",head],
        ]
        steps = []
        for i, command in enumerate(commands):
            steps.append(run_gate(i, command))
            write("STEPS.json", {"status":"RUNNING", "steps":steps})
        verify_log = (EVIDENCE/"gate-07.log").read_text()
        assert "0 new/changed Lean file(s), 0 removed module(s); building 0 module(s); auditing 0 project(s)" in verify_log
        assert "[axioms] 0 endpoints checked" in verify_log
        assert "ALL CHECKS PASSED (changed files only" in verify_log
        assert verify_inputs(m, report, main_head, metadata_before) == modules
        worktree_changes = names("diff","--name-only","--") | names("ls-files","--others","--exclude-standard")
        assert worktree_changes <= set(outputs), sorted(worktree_changes-set(outputs))
        git("add", "--", *outputs)
        tree = git("write-tree").stdout.strip()
        assert subtree(tree,"lean") == m["reconciled_Lean_tree"]
        assert subtree(tree,"tools") == m["current_tools_tree"]
        assert subtree(tree,"research") == subtree(main_head,"research")
        publication_delta = names("diff","--name-only",main_head,tree,"--")
        assert publication_delta <= allowed_payload | set(outputs), sorted(publication_delta-allowed_payload-set(outputs))
        candidate = git("-c","user.name=github-actions[bot]",
                        "-c","user.email=41898282+github-actions[bot]@users.noreply.github.com",
                        "commit-tree",tree,"-p",main_head,"-p",head,
                        input="Restore the accepted right-cap sources with current-main metadata\n").stdout.strip()
        assert SHA.fullmatch(candidate)
        assert git("rev-parse",candidate+"^1").stdout.strip() == main_head
        git("merge-base","--is-ancestor",head,candidate)
        pack = retain_candidate_pack(candidate, main_head, head)
        observed_main_after = remote_head("main")
        result.update(status="VERIFIED_UNREFERENCED_CANDIDATE", candidate_commit=candidate,
            candidate_tree=tree, observed_main=main_head, draft_commit=head,
            steps=steps, complete_accepted_source_union_unchanged=True, current_owner_tools_unchanged=True,
            accepted_AAEC_Lean_tree=m["accepted_Lean_tree"], reconciled_Lean_tree=m["reconciled_Lean_tree"],
            metadata_comparison_commit=head, combined_native_acceptance_claimed=False,
            current_research_preserved=True, changed_from_main=sorted(publication_delta),
            generated_catalog={p:{"sha256":digest((ROOT/p).read_bytes()),"bytes":(ROOT/p).stat().st_size} for p in outputs},
            candidate_pack=pack, remote_ref_mutations=0, git_push_invocations=0,
            main_snapshot_still_current=observed_main_after==main_head,
            observed_main_after=observed_main_after,
            main_ref_update_requires_final_expected_head_review=True,
            candidate_commit_is_local_until_exact_object_export=True,
            wall_seconds=time.monotonic()-START)
        write("STEPS.json",{"status":"PASS","steps":steps})
        write("RESULT.json",result)
        print(json.dumps({k:result[k] for k in ["status","candidate_commit","candidate_tree","observed_main",
            "main_snapshot_still_current","main_modified","new_Lean_compiles","new_kernel_replays",
            "remote_ref_mutations"]},sort_keys=True), flush=True)
        return 0
    except Exception as exc:
        result.update(status="FAILED_OR_UNCONFIRMED", error=type(exc).__name__+": "+str(exc),
                      wall_seconds=time.monotonic()-START)
        write("RESULT.json",result)
        print(json.dumps({"status":result["status"],"error":result["error"]},sort_keys=True))
        return 1

if __name__=="__main__":
    raise SystemExit(main())
