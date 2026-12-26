#!/usr/bin/env python3
"""Publish frozen accepted report snapshots through unchanged metadata gates.
Produce only a local candidate and exact pack. No remote ref is written.
"""
from __future__ import annotations
import base64, gzip, hashlib, json, os, pathlib, re, resource, subprocess, sys, time, zipfile

ROOT = pathlib.Path(__file__).resolve().parents[3]
HERE = pathlib.Path(__file__).resolve().parent
BRANCH = "local/aaec-accepted-report-intake-01"
REPO = "taco-jpg/p196-algorithm"
EVIDENCE = pathlib.Path(os.environ["RUNNER_TEMP"]) / "aaec-accepted-report-intake"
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

def verify_evidence(m):
    observations = []
    for spec in m["accepted_report_evidence"]:
        if spec["storage"] == "zip":
            archive = ROOT / spec["archive_path"]
            assert spec["archive_path"] in m["publication_files"]
            with zipfile.ZipFile(archive) as z:
                assert len(z.infolist()) <= 128
                assert len({p.filename for p in z.infolist()}) == len(z.infolist())
                assert sum(p.file_size for p in z.infolist()) <= 8*1024**2
                payload = {checked_path(p.filename):z.read(p) for p in z.infolist()}
        else:
            assert spec["storage"] == "files"
            payload = {checked_path(k):check_file(v,m["publication_files"][v])
                       for k,v in spec["file_map"].items()}
        assert set(payload) == set(spec["members"])
        for name,raw in payload.items():
            assert len(raw) == spec["members"][name]["bytes"]
            assert digest(raw) == spec["members"][name]["sha256"]
        raw = payload[spec["report_member"]]
        assert digest(raw) == spec["report_sha256"]
        report = json.loads(raw)
        assert set(report["targets"]) == {spec["module"]}
        target = report["targets"][spec["module"]]
        assert report["status"] == "passed" and not report["errors"]
        assert target["passed"] and target["source_unchanged"]
        assert target["source_sha256"] == spec["source_sha256"]
        assert target["compiled_olean_sha256"] == target["post_replay_olean_sha256"] == target["olean_sha256"] == spec["object_sha256"]
        assert [x["step"] for x in target["steps"]] == ["compile","kernel_replay"]
        assert all(x["exit"] == x["native_returncode"] == 0 for x in target["steps"])
        assert target["axioms"] == spec["axioms"]
        assert all(set(a) <= {"propext","Quot.sound","Classical.choice"} for a in target["axioms"].values())
        assert report["dependency_rebuilds"] == 0 and report["previous_dependencies_unchanged"]
        assert report["validated_previous_dependency_objects"] == spec["prior_pairs"]
        assert report["target_endpoints_audited"] == spec["endpoints"] == len(target["axioms"])
        assert report["compiler_binary_sha256"] == "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
        assert report["official_checker_binary_sha256"] == "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
        assert report["input_manifest_sha256"] == spec["manifest_sha256"]
        if spec["manifest_member"] is not None:
            assert digest(payload[spec["manifest_member"]]) == spec["manifest_sha256"]
            assert set(spec["log_members"]) == {"compile","kernel_replay"}
            for step in target["steps"]:
                assert digest(payload[spec["log_members"][step["step"]]]) == step["log_sha256"]
        else:
            # This fixed historical handoff retains its source, actual report,
            # independent review and object. Full logs/manifest stay in its Library archive.
            assert spec["module"] == "P196.UniformCapGluing.RightPrefixThree"
            assert spec["log_members"] == {} and spec["full_manifest_logs_library_id"] == "libfile_5d97b76a4b08819198e004e4e37e3a52"
            review = json.loads(payload[spec["actual_review_member"]])
            assert review["status"] == "PASS_ACTUAL_COMPILE0_OFFICIAL_SAME_OBJECT_REPLAY0"
            for key in ["source_sha256","object_sha256","report_sha256","manifest_sha256"]:
                assert review[key] == spec[key]
            assert review["native_steps"] == target["steps"] and review["axioms"] == target["axioms"]
            assert review["prior_source_object_pairs_independently_hashed"] == spec["prior_pairs"]
        assert digest(payload[spec["source_member"]]) == spec["source_sha256"]
        if spec.get("object_member"):
            compressed = base64.b64decode(b"".join(payload[spec["object_member"]].split()),validate=True)
            decoded = gzip.decompress(compressed)
            assert 0 < len(decoded) <= 8*1024**2 and digest(decoded) == spec["object_sha256"]
        assert digest((ROOT/spec["source_snapshot"]).read_bytes()) == spec["source_sha256"]
        observations.append({"module":spec["module"],"source_sha256":spec["source_sha256"],
            "object_sha256":spec["object_sha256"],"actual_report_sha256":spec["report_sha256"],
            "manifest_log_bytes_checked_here":spec["manifest_member"] is not None,
            "object_bytes_rehashed_here":bool(spec.get("object_member")),
            "native_exits":[0,0],"verification_scope":"previous standalone acceptance; evidence checked without rerun"})
    return observations

def verify_inputs(m, main_head):
    for name,pin in {**m["publication_files"],**m["control_files"]}.items():
        check_file(name,pin)
    assert (HERE/"manifest.json").read_bytes() == MANIFEST_BYTES
    tree = git("write-tree").stdout.strip()
    for path,sha in m["protected_subtrees"].items():
        assert subtree(tree,path) == subtree(main_head,path) == sha, path
    for name,sha in m["protected_git_blobs"].items():
        assert file_at(tree,name) == file_at(main_head,name) == sha, name
    assert not names("diff","--name-only",main_head,tree,"--","lean","tools","research","AGENTS.md",".github")
    return tree

def main():
    global MANIFEST_BYTES
    EVIDENCE.mkdir(parents=True,exist_ok=False)
    result={"schema":"p196.accepted_reports.metadata_result.v1","status":"RUNNING",
            "main_modified":False,"P196_decided":False,"new_Lean_compiles":0,"new_kernel_replays":0}
    write("RESULT.json",result)
    try:
        resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
        resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
        if hasattr(os,"sched_getaffinity"):
            os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
        assert os.environ.get("GITHUB_REPOSITORY") == REPO
        assert os.environ.get("GITHUB_REF_NAME") == BRANCH
        head=git("rev-parse","HEAD").stdout.strip()
        assert head == os.environ["GITHUB_SHA"] and SHA.fullmatch(head)
        assert not git("status","--porcelain","--untracked-files=all").stdout
        MANIFEST_BYTES=(HERE/"manifest.json").read_bytes()
        m=json.loads(MANIFEST_BYTES)
        assert m["schema"] == "p196.accepted_reports.no_ref_input.v1"
        assert m["publication_mode"] == "local_unreferenced_candidate"
        assert m["remote_ref_mutations"] == 0 and m["active_Lean_additions"] == []
        manifest_path=str((HERE/"manifest.json").relative_to(ROOT))
        allowed_payload=set(m["publication_files"])|set(m["control_files"])|{manifest_path}
        assert all(p.startswith("reports/research/") for p in allowed_payload)
        assert all(not p.endswith(".lean") for p in allowed_payload)
        for name,pin in {**m["publication_files"],**m["control_files"]}.items():
            check_file(name,pin)
        git("merge-base","--is-ancestor",m["main_snapshot"],head)
        assert names("diff","--name-only",m["main_snapshot"],head,"--") == allowed_payload
        for path,sha in m["protected_subtrees"].items():
            assert subtree(head,path) == sha,path
        acceptance=verify_evidence(m)
        main_head=remote_head("main")
        git("fetch","--no-tags","origin",main_head)
        git("merge-base","--is-ancestor",m["main_snapshot"],main_head)
        for path,sha in m["protected_subtrees"].items():
            assert subtree(main_head,path) == sha,"Owner source tree advanced: "+path
        for name,sha in m["protected_git_blobs"].items():
            assert file_at(main_head,name) == sha,"Owner policy file advanced: "+name
        preimages={}
        for name in sorted(allowed_payload):
            expected=file_at(head,name)
            actual=file_at(main_head,name)
            assert expected and actual in (None,expected),"Publication conflict: "+name
            preimages[name]=actual
        git("read-tree","--reset","-u",main_head)
        git("restore","--source="+head,"--staged","--worktree","--",*sorted(allowed_payload))
        input_tree=verify_inputs(m,main_head)
        assert names("diff","--name-only",main_head,input_tree,"--") <= allowed_payload
        write("INPUT_BINDING.json",{"status":"PASS","draft_commit":head,"observed_main":main_head,
            "manifest_sha256":digest(MANIFEST_BYTES),"protected_subtrees":m["protected_subtrees"],
            "report_preimages":preimages,"actual_standalone_evidence":acceptance,
            "active_Lean_sources_unchanged":True,"current_owner_tools_unchanged":True,
            "source_object_evidence_not_reexecuted":True})
        sys.path.insert(0,str(ROOT/"tools"))
        import research_catalog
        outputs=tuple(research_catalog.OUTPUTS)
        assert len(outputs)==14 and all(p.startswith("docs/") for p in outputs)
        commands=[
            [sys.executable,"-B","-m","unittest","discover","-s","tools","-p","test_*.py"],
            [sys.executable,"-B","tools/research_catalog.py","--write"],
            [sys.executable,"-B","tools/research_catalog.py","--check"],
            [sys.executable,"-B","tools/check_references.py","--check"],
            [sys.executable,"-B","tools/audit_checkpoints.py","--check"],
            [sys.executable,"-B","tools/audit_preservation.py","--check"],
            [sys.executable,"-B","calculation/new_structures/U44/test_alert_check.py"],
            [sys.executable,"-B","tools/verify.py","--changed",head],
        ]
        steps=[]
        for i,command in enumerate(commands):
            steps.append(run_gate(i,command))
            write("STEPS.json",{"status":"RUNNING","steps":steps})
        verify_log=(EVIDENCE/"gate-07.log").read_text()
        assert "0 new/changed Lean file(s), 0 removed module(s); building 0 module(s); auditing 0 project(s)" in verify_log
        assert "[axioms] 0 endpoints checked" in verify_log
        assert "ALL CHECKS PASSED (changed files only" in verify_log
        verify_inputs(m,main_head)
        worktree_changes=names("diff","--name-only","--")|names("ls-files","--others","--exclude-standard")
        assert worktree_changes <= set(outputs),sorted(worktree_changes-set(outputs))
        git("add","--",*outputs)
        tree=verify_inputs(m,main_head)
        publication_delta=names("diff","--name-only",main_head,tree,"--")
        assert publication_delta <= allowed_payload|set(outputs),sorted(publication_delta-allowed_payload-set(outputs))
        candidate=git("-c","user.name=github-actions[bot]",
            "-c","user.email=41898282+github-actions[bot]@users.noreply.github.com",
            "commit-tree",tree,"-p",main_head,"-p",head,
            input="Publish accepted prefix reports with current-main metadata\n").stdout.strip()
        assert SHA.fullmatch(candidate)
        pack=retain_candidate_pack(candidate,main_head,head)
        observed_after=remote_head("main")
        result.update(status="VERIFIED_UNREFERENCED_CANDIDATE",candidate_commit=candidate,
            candidate_tree=tree,observed_main=main_head,draft_commit=head,steps=steps,
            changed_from_main=sorted(publication_delta),protected_subtrees=m["protected_subtrees"],
            current_owner_tools_unchanged=True,active_Lean_sources_unchanged=True,
            actual_standalone_evidence=acceptance,source_object_evidence_not_reexecuted=True,
            generated_catalog={p:{"sha256":digest((ROOT/p).read_bytes()),"bytes":(ROOT/p).stat().st_size} for p in outputs},
            candidate_pack=pack,remote_ref_mutations=0,git_push_invocations=0,
            main_snapshot_still_current=observed_after==main_head,observed_main_after=observed_after,
            main_ref_update_requires_final_expected_head_review=True,
            candidate_commit_is_local_until_exact_object_export=True,wall_seconds=time.monotonic()-START)
        write("STEPS.json",{"status":"PASS","steps":steps});write("RESULT.json",result)
        print(json.dumps({k:result[k] for k in ["status","candidate_commit","candidate_tree","observed_main",
            "main_snapshot_still_current","main_modified","new_Lean_compiles","new_kernel_replays","remote_ref_mutations"]},sort_keys=True),flush=True)
        return 0
    except Exception as exc:
        result.update(status="FAILED_OR_UNCONFIRMED",error=type(exc).__name__+": "+str(exc),
                      wall_seconds=time.monotonic()-START)
        write("RESULT.json",result)
        print(json.dumps({"status":result["status"],"error":result["error"]},sort_keys=True),flush=True)
        return 1

if __name__=="__main__":
    raise SystemExit(main())
