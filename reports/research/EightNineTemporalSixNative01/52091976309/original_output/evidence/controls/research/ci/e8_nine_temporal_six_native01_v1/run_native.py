#!/usr/bin/env python3
"""Native invocation for six reviewed modules and eighteen endpoints from the exact admitted Native9-derived625 forest; all accepted modules are input only."""
from pathlib import Path
from types import SimpleNamespace
import argparse, hashlib, importlib.util, json, os, re, resource, shutil, signal
import subprocess, sys, time, urllib.parse, urllib.request

REPO = "taco-jpg/p196-algorithm"
BASE = "d788998ed6ac44d7ec5c3549ab48990e47ec417d"
GATE = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
INTAKE = "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26"
UTILITY = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
RUNTIME_SHA = "2f1439952fabfd420096a1392c1466d1e2dea76d3ee9e5858f9f94559d5041e0"
RUNTIME_BYTES = 964151560
NATIVE9_INPUT = {
    "pairs": 625,
    "source_plan_sha256": "c9785612d80ef3d79a7870ee2203a186a32989ab493089bb5c0fbcbf1e2c405b",
    "intake_receipt_sha256": "9f12640b7c5c30ef17fae1bc04b510996a74821f8c1e27b54a39221620eea9b3",
    "modules_sha256": "68150b4ffec4dc88801d12bec4c9ceacdac337f396634e3dbe6f9961b20b36c3"
}
TARGET_ORDER = [
    "P196.NeutralNineCap.EightBulkNineIntervalExactProfile",
    "P196.NeutralNineCap.EightBulkNineIntervalExceptionalPredecessor",
    "P196.NeutralNineCap.EightBulkNineIntervalTemporalCarry",
    "P196.NeutralNineCap.EightBulkNineIntervalTemporalCarryAllParameters",
    "P196.NeutralNineCap.EightBulkPhaseSixFiveCellExclusion",
    "P196.NeutralNineCap.EightBulkPhaseSixResidueTwoSevenBound"
]
B = 1048576
sys.dont_write_bytecode = True

def sha(p):
    h = hashlib.sha256()
    with Path(p).open("rb") as f:
        for b in iter(lambda: f.read(B), b""): h.update(b)
    return h.hexdigest()

def atomic(p, value):
    tmp = p.with_name(p.name + ".tmp")
    tmp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n"); tmp.replace(p)

def load(name, path, digest):
    assert path.is_file() and not path.is_symlink() and sha(path) == digest
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
    return module

def clean_env():
    env = dict(os.environ)
    for key in list(env):
        u = key.upper()
        if u.startswith(("GITHUB_", "ACTIONS_", "GIT_CONFIG_", "GIT_TRACE")) or any(x in u for x in ("TOKEN", "PASSWORD", "SECRET", "CREDENTIAL", "AUTHORIZATION")):
            env.pop(key, None)
    env.update(PYTHONDONTWRITEBYTECODE="1", PYTHONNOUSERSITE="1", LEAN_NUM_THREADS="1")
    return env

def pinned(controls, b):
    p = controls / b["path"]
    assert p.resolve().is_relative_to(controls) and not p.is_symlink() and p.is_file()
    assert p.stat().st_size == b["bytes"] and sha(p) == b["sha256"]
    return p

def common(a):
    if not __debug__:
        raise RuntimeError("Python optimization is not permitted.")
    controls = Path(a.controls).resolve(); pp = Path(a.plan).resolve()
    assert pp.is_relative_to(controls) and sha(pp) == a.plan_sha256
    p = json.loads(pp.read_text())
    assert p["schema"] == "e8-hosted-native-fixed-native9625-six18-wrapper-plan-v1" and p["binding_status"] == "FROZEN_READY"
    assert p["repository"] == REPO and p["proof"]["base_commit"] == BASE
    assert p["proof"]["controller_sha256"] == GATE and p["proof"]["intake_sha256"] == INTAKE
    assert p["proof"]["utility_sha256"] == UTILITY
    assert type(p["proof"]["accepted_input_pairs"]) is int and p["proof"]["accepted_input_pairs"] == 625
    assert p["proof"]["accepted_input_pairs"] == p["accepted_input"]["pairs"] and p["accepted_input"] == NATIVE9_INPUT
    assert type(p["proof"]["target_count"]) is int and p["proof"]["target_count"] == 6
    assert p["proof"]["target_count"] == len(p["proof"]["target_order"])
    assert len(set(p["proof"]["target_order"])) == len(p["proof"]["target_order"])
    assert p["proof"]["target_order"] == TARGET_ORDER
    assert isinstance(p["cohort_id"], str) and re.fullmatch(r"[a-z][a-z0-9_]{0,31}", p["cohort_id"])
    assert p["runtime_artifact"] == {"id":17787232837,"run_id":51633570641,"bytes":RUNTIME_BYTES,"sha256":RUNTIME_SHA}
    assert sha(Path(__file__)) == p["wrapper"]["sha256"]
    for b in [p["wrapper"], *p["helpers"].values(), p["intake_transport"]["archive"], p["intake_transport"]["delta_archive"], p["proof"]["source_bundle"]]: pinned(controls, b)
    assert os.environ["GITHUB_REPOSITORY"] == REPO
    assert os.environ["GITHUB_REF_NAME"] == p["branch"] and os.environ["GITHUB_RUN_ATTEMPT"] == "1"
    root = Path(a.root).absolute(); assert root == root.resolve() and not root.is_symlink()
    root.mkdir(parents=True, exist_ok=True); (root / "evidence").mkdir(exist_ok=True)
    context = {"execution_host":"github_actions", "repository":REPO,
      "run_id":os.environ["GITHUB_RUN_ID"], "run_attempt":os.environ["GITHUB_RUN_ATTEMPT"],
      "workflow_source_commit":os.environ["GITHUB_SHA"], "branch":os.environ["GITHUB_REF_NAME"],
      "workflow_path":p["workflow_path"], "wrapper_plan_sha256":a.plan_sha256}
    return controls, p, root, context

def begin(root, phase, context):
    p = root / "evidence" / (phase + ".json"); assert not p.exists()
    atomic(p, {"status":"STARTED", "phase":phase, "context":context}); return p

def alarm(signum, frame): raise TimeoutError("bounded transport deadline")

def transport(a):
    controls, plan, root, ctx = common(a); receipt = begin(root, "transport", ctx)
    started = time.monotonic(); rec = {"status":"RUNNING", "context":ctx}
    try:
        h = plan["helpers"]["download"]
        old = load("unchanged_runtime_download", pinned(controls, h), h["sha256"])
        token = os.environ.pop("GH_TOKEN"); assert token
        opener = urllib.request.build_opener(old.NoRedirect())
        signal.signal(signal.SIGALRM, alarm); signal.setitimer(signal.ITIMER_REAL, 600)
        def api(suffix):
            req = urllib.request.Request("https://api.github.com/repos/" + REPO + suffix,
                headers={"Authorization":"Bearer " + token,"Accept":"application/vnd.github+json","User-Agent":"e8-hosted-native-depth4-partition","X-GitHub-Api-Version":"2022-11-28"})
            with opener.open(req, timeout=30) as response:
                assert response.status == 200; raw = response.read(2097153)
            assert len(raw) <= 2097152; return json.loads(raw)
        current = api("/actions/runs/" + ctx["run_id"])
        assert current["head_sha"] == ctx["workflow_source_commit"] and current["head_branch"] == plan["branch"]
        assert current["run_attempt"] == 1 and current["path"] == plan["workflow_path"]
        runs = api("/actions/workflows/" + str(current["workflow_id"]) + "/runs?branch=" + urllib.parse.quote(plan["branch"], safe="") + "&per_page=100")
        assert runs["total_count"] == len(runs["workflow_runs"]) <= 100
        assert {str(x["id"]) for x in runs["workflow_runs"]} == {ctx["run_id"]}, "Prior branch attempt exists"
        atomic(root / "evidence/FIRST_ATTEMPT_GUARD.json", {"status":"PASS", "current_run":current["id"], "workflow_id":current["workflow_id"], "observed_runs":[x["id"] for x in runs["workflow_runs"]]})
        atomic(root / "evidence/ORIGINAL_RUNTIME_ARTIFACT.json", old.metadata(opener, token))
        inputs = root / "inputs"; inputs.mkdir(); archive = inputs / "original.zip"
        rec["archive_locator_requests"] = 1; atomic(receipt, rec)
        response = old.download_response(opener, token); del token
        hsh = hashlib.sha256(); count = 0
        with response, archive.open("xb") as out:
            for block in iter(lambda: response.read(B), b""):
                count += len(block); assert count <= RUNTIME_BYTES; hsh.update(block); out.write(block)
        assert count == RUNTIME_BYTES and hsh.hexdigest() == RUNTIME_SHA
        signal.setitimer(signal.ITIMER_REAL, 0)
        rec.update(status="EXACT_RUNTIME_TRANSPORT_PASS", bytes=count, sha256=hsh.hexdigest(), proof_actions=0)
    except BaseException as error:
        rec.update(status="FAILED_NO_GATE", error_type=type(error).__name__)
        raise RuntimeError("Bounded runtime transport failed; see status record") from None
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        rec["seconds"] = time.monotonic() - started; atomic(receipt, rec)

def native_bundle(installer, root, controls, plan):
    b = plan["proof"]["source_bundle"]; bundle = pinned(controls, b)
    with bundle.open("rb") as stream:
        assert stream.readline() == b"# v2 git bundle\n"; header = []
        for _ in range(100):
            line = stream.readline(); assert line
            if line == b"\n": break
            assert len(line) <= 10000; header.append(line.decode().rstrip("\n"))
        else: raise ValueError("bundle header bound")
    prerequisites = [x[1:].split(" ",1)[0] for x in header if x.startswith("-")]
    heads = [x.split(" ",1) for x in header if not x.startswith("-")]
    assert prerequisites == [BASE] and len(heads) == 1
    assert heads[0][0] == plan["proof"]["source_commit"] and heads[0][1].startswith("refs/heads/")
    repo = root / "repo"
    installer.git_command("native-bundle-verify", ["bundle","verify",str(bundle)], repo)
    installer.git_command("native-fetch", ["fetch","--no-tags","--no-recurse-submodules",str(bundle),heads[0][1]+":refs/heads/native-frozen"], repo)
    installer.git_command("native-checkout", ["checkout","--detach",heads[0][0]], repo)
    assert installer.git_command("native-head", ["rev-parse","HEAD"], repo).strip() == plan["proof"]["source_commit"]
    assert installer.git_command("native-tree", ["rev-parse","HEAD^{tree}"], repo).strip() == plan["proof"]["source_tree"]
    assert installer.git_command("native-status", ["status","--porcelain=v1","--untracked-files=all"], repo) == ""
    proof_plan = repo / plan["proof"]["plan_path"]
    assert proof_plan.stat().st_size == plan["proof"]["plan_bytes"] and sha(proof_plan) == plan["proof"]["plan_sha256"]
    return repo, json.loads(proof_plan.read_text())

def restore(a):
    controls, plan, root, ctx = common(a); receipt = begin(root, "restore", ctx)
    rec = {"status":"RUNNING", "context":ctx, "proof_actions":0}; started = time.monotonic()
    try:
        assert json.loads((root / "evidence/transport.json").read_text())["status"] == "EXACT_RUNTIME_TRANSPORT_PASS"
        assert sha(root / "inputs/original.zip") == RUNTIME_SHA
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
        resource.setrlimit(resource.RLIMIT_CORE, (0,0))
        resource.setrlimit(resource.RLIMIT_AS, (8*1024**3,8*1024**3))
        resource.setrlimit(resource.RLIMIT_CPU, (1200,1200))
        assert shutil.disk_usage(root).free >= 8_000_000_000
        (root / "receipts").mkdir()
        b = plan["helpers"]["installer"]
        old = load("unchanged_runtime_installer", pinned(controls,b), b["sha256"])
        old.ROOT = root  # Only the deployment location changes; helper bytes remain pinned.
        exported, export_receipt = old.export_files()
        runtime = old.runtime_files(exported)
        checker = old.checkout(exported,"checker",export_receipt["bundles"]["checker"],
            "e11f65c651edd58d68ba260015d2bfde5102cd7f","2153faeae5e2e0fd2a8bc04bde47f0c81174dc20","checker-source")
        old.checkout(exported,"p196",export_receipt["bundles"]["p196"],BASE,
            "920207a90fd9c0209ec66ab9059bd149e27a532f","repo")
        repo, proof_plan = native_bundle(old,root,controls,plan)
        assert proof_plan["runner_sha256"] == GATE and proof_plan["intake_sha256"] == INTAKE
        assert proof_plan["utility_sha256"] == UTILITY and proof_plan["native_input"] == plan["accepted_input"]
        assert len(proof_plan["target_order"]) == plan["proof"]["target_count"] and proof_plan["target_order"] == plan["proof"]["target_order"]
        b = plan["helpers"]["content_transport"]
        assert b["sha256"] == "a0b48d107fc983b6b2b5ac8c387f1af675cce058cbb8b824b21313923a8b8390"
        cas = load("exact_delta_intake_content_transport",pinned(controls,b),b["sha256"])
        base_helper = plan["helpers"]["base_content_transport"]
        assert base_helper["sha256"] == "fb9186c679848c7cdee03a5ec9c1978755eb71194f6af9a2284bee90b253e7e8"
        base_helper_path = pinned(controls,base_helper)
        archive = pinned(controls,plan["intake_transport"]["archive"])
        delta_archive = pinned(controls,plan["intake_transport"]["delta_archive"])
        contract = plan["accepted_input"]; assert contract["pairs"] == plan["proof"]["accepted_input_pairs"]
        cas.restore(SimpleNamespace(
            base_archive=str(archive),base_archive_bytes=archive.stat().st_size,
            base_archive_sha256=plan["intake_transport"]["archive"]["sha256"],
            base_manifest_sha256=plan["intake_transport"]["manifest_sha256"],
            base_helper=str(base_helper_path),base_helper_sha256=base_helper["sha256"],
            delta_archive=str(delta_archive),delta_archive_bytes=delta_archive.stat().st_size,
            delta_archive_sha256=plan["intake_transport"]["delta_archive"]["sha256"],
            delta_manifest_sha256=plan["intake_transport"]["delta_manifest_sha256"],
            accepted_pairs=contract["pairs"],source_plan_sha256=contract["source_plan_sha256"],
            intake_receipt_sha256=contract["intake_receipt_sha256"],
            modules_sha256=contract["modules_sha256"],output=str(root/"accepted_parent")))
        accepted = root / "accepted_parent/intake"
        for name,key in [("source_pins.json","source_plan_sha256"),("modules.json","modules_sha256"),("intake_receipt.json","intake_receipt_sha256")]:
            assert sha(accepted/name) == contract[key]
        os.chdir(repo)
        helper = load("fixed_native9625_parent_recovered",repo/proof_plan["intake_path"],INTAKE)
        input_plan = json.loads((accepted/"source_pins.json").read_text())
        assert contract == NATIVE9_INPUT
        assert input_plan["schema"] == "e8-native-passed-prefix-intake-plan-v1"
        assert input_plan["status"] == "ORIGINAL_ADJACENT18_NINE_INTERVAL_ACTUAL_NATIVE_RESULT_INPUT_PLAN"
        assert input_plan["intake_path"] == "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py"
        assert input_plan["intake_sha256"] == INTAKE
        for key in ("intake_path", "intake_sha256", "utility_path", "utility_sha256",
                    "legacy_intake_path", "legacy_intake_sha256", "runtime", "limits"):
            assert proof_plan[key] == input_plan[key]
        utility = helper.utility(repo,input_plan)
        recovered = helper.recovered(accepted,input_plan,utility)
        assert len(recovered["modules"]) == contract["pairs"] and set(recovered["modules"]).isdisjoint(proof_plan["modules"])
        assert sha(recovered["receipt_path"]) == contract["intake_receipt_sha256"]
        history = root / "history"; history.mkdir()
        prior = {}
        for p in sorted(accepted.rglob("execution.json")):
            assert p.is_file() and not p.is_symlink(); digest = sha(p)
            if digest in prior: continue
            target = history / ("prior-" + digest) / "execution.json"; target.parent.mkdir()
            shutil.copyfile(p,target); assert sha(target) == digest; prior[digest] = str(p.relative_to(accepted))
        atomic(root/"evidence/PRIOR_EXECUTION_BINDINGS.json",prior)
        assert old.git_command("restored-final-clean",["status","--porcelain=v1","--untracked-files=all"],repo) == ""
        rec.update(status="EXACT_RUNTIME_SOURCE_AND_PARENT_RESTORED",runtime=runtime,checker=checker,
            accepted_input=contract,actual_intake_validator_sha256=INTAKE,actual_parent_recovered_invoked=True,
            original_receipts_rewritten=False,prior_unique_masters=len(prior),
            compiler_invocations=0,checker_invocations=0,source_commit=plan["proof"]["source_commit"],source_tree=plan["proof"]["source_tree"])
    except BaseException as error:
        rec.update(status="FAILED_NO_GATE",error_type=type(error).__name__,error=str(error)[:1000]); raise
    finally:
        rec["seconds"] = time.monotonic()-started; atomic(receipt,rec)

def process(argv, cwd, logfile, wall):
    started = time.monotonic(); timed_out = False
    with logfile.open("xb") as stream:
        child = subprocess.Popen(argv,cwd=cwd,env=clean_env(),stdin=subprocess.DEVNULL,
            stdout=stream,stderr=subprocess.STDOUT,start_new_session=True)
        try: child.wait(timeout=wall)
        except subprocess.TimeoutExpired:
            timed_out = True; os.killpg(child.pid,signal.SIGTERM)
            try: child.wait(timeout=30)
            except subprocess.TimeoutExpired: os.killpg(child.pid,signal.SIGKILL); child.wait()
        finally:
            if child.poll() is None:
                os.killpg(child.pid,signal.SIGTERM)
                try: child.wait(timeout=30)
                except subprocess.TimeoutExpired: os.killpg(child.pid,signal.SIGKILL); child.wait()
    return {"argv":argv,"cwd":str(cwd),"exit_code":child.returncode,"outer_wall_timeout":timed_out,
        "seconds":time.monotonic()-started,"wall_limit_seconds":wall,"log_sha256":sha(logfile)}

def gate(a):
    controls, plan, root, ctx = common(a); receipt = begin(root,"gate_wrapper",ctx)
    assert json.loads((root/"evidence/restore.json").read_text())["status"] == "EXACT_RUNTIME_SOURCE_AND_PARENT_RESTORED"
    assert plan["limits"]["gate_outer_wall_seconds"] == 18000
    run_id = "e8-native-fixed-native9625-" + plan["cohort_id"] + "-" + ctx["run_id"]
    history = root/"history"; out = history/run_id; assert not out.exists()
    proof = plan["proof"]; repo = root/"repo"; pins = repo/proof["plan_path"]
    assert sha(pins) == proof["plan_sha256"]
    pp = json.loads(pins.read_text()); runner = repo/pp["runner_path"]
    assert sha(runner) == GATE
    native = {"schema":"e8-native-proof-context-v1","execution_mode":"native","native_run_id":run_id,
        "source_commit":proof["source_commit"],"source_tree":proof["source_tree"],
        "native_history_root":str(history),"source_plan_sha256":proof["plan_sha256"],
        "controller_sha256":GATE,"source_bundle_sha256":proof["source_bundle"]["sha256"],"source_bundle_base_commit":BASE}
    context_path = root/"native_context.json"; assert not context_path.exists(); atomic(context_path,native)
    argv = [sys.executable,str(runner),"--intake",str(root/"accepted_parent/intake"),"--out",str(out),
        "--pins",str(pins),"--compiler",str(root/"runtime/lean-4.19.0-linux/bin/lean"),
        "--checker",str(root/"runtime/bin/lean4checker"),"--source-commit",proof["source_commit"],
        "--pins-sha256",proof["plan_sha256"],"--context",str(context_path),"--context-sha256",sha(context_path),
        "--native-run-id",run_id,"--history-root",str(history),"--checker-source-root",str(root/"checker-source")]
    atomic(root/"evidence/GATE_INVOCATION_STARTED.json",{"argv":argv,"native_context_sha256":sha(context_path),"job_provenance":ctx})
    result = process(argv,repo,root/"evidence/gate-driver.log",18000)
    result.update(native_run_id=run_id,gate_path=str(out),job_provenance=ctx,native_context_sha256=sha(context_path))
    passed = result["exit_code"] == 0 and not result["outer_wall_timeout"]
    if (out/"execution.json").exists():
        master = json.loads((out/"execution.json").read_text())
        result["master_sha256"] = sha(out/"execution.json"); result["actual_master_status"] = master["status"]
        result["completed_targets"] = master.get("completed_targets",[])
        passed = passed and master["status"] == "passed" and master["completed_targets"] == proof["target_order"]
    else: passed = False
    result["status"] = "GATE_PASSED" if passed else "GATE_FAILED_OR_INCOMPLETE"
    atomic(receipt,result)
    if not passed: raise RuntimeError("Gate failed or incomplete; original receipts remain authoritative")

def package(a):
    controls,plan,root,ctx = common(a); receipt = begin(root,"package",ctx)
    gate_root = root/"history"/("e8-native-fixed-native9625-"+plan["cohort_id"]+"-"+ctx["run_id"])
    master,manifest = gate_root/"execution.json",gate_root/"artifact_files.json"
    if not master.is_file() or not manifest.is_file():
        atomic(receipt,{"status":"INCOMPLETE_GATE_RAW_EVIDENCE_ONLY","job_provenance":ctx})
        raise RuntimeError("No complete gate manifest; preserve raw evidence")
    helper = plan["helpers"]["packer"]; packer = pinned(controls,helper)
    assert helper["sha256"] == "64f35453a278e4700e68a8a5ecf4ef2e88b5caf1380602e58a3e0009322da6b7"
    argv = [sys.executable,str(packer),"--repo",str(root/"repo"),"--gate",str(gate_root),
        "--gate-manifest-sha256",sha(manifest),"--execution-sha256",sha(master),
        "--parent-intake",str(root/"accepted_parent/intake"),"--source-plan-path",plan["proof"]["plan_path"],
        "--source-bundle",str(pinned(controls,plan["proof"]["source_bundle"])),"--out",str(root/"result_packet")]
    result = process(argv,root/"repo",root/"evidence/packer.log",600)
    result.update(job_provenance=ctx,status="PACKER_PASSED" if result["exit_code"]==0 and not result["outer_wall_timeout"] else "PACKER_FAILED_RAW_EVIDENCE_RETAINED")
    atomic(receipt,result)
    if result["status"] != "PACKER_PASSED": raise RuntimeError("Packer failed; preserve raw gate")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase",choices=["transport","restore","gate","package"])
    for n in ["controls","plan","plan-sha256","root"]: parser.add_argument("--"+n,required=True)
    args = parser.parse_args()
    try: globals()[args.phase](args)
    except BaseException as error:
        root = Path(args.root).absolute(); evidence = root/"evidence"
        if evidence.is_dir(): atomic(evidence/(args.phase+"-exception.json"),{"status":"FAILED","phase":args.phase,"error_type":type(error).__name__})
        raise

if __name__ == "__main__": main()
