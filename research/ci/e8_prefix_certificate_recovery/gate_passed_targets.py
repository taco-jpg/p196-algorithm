#!/usr/bin/env python3
"""Proof-only continuation from exact individually accepted pairs; literal-data credit is explicit."""
from pathlib import Path
import argparse, hashlib, importlib.util, json, os, re, shutil, signal, subprocess, sys, traceback
sys.dont_write_bytecode = True
BRANCH = "research/e8-prefix-certificate-recovery"
UTILITY_SHA = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
RESTORATION = "EXACT_CHECKED_SOURCE_OBJECT_RESTORATION_ONLY"
NEW = "NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE"
LITERAL = "EXACT_RECOVERED_LITERAL_DATA_DEFINITIONS_PENDING_KERNEL"
LITERAL_SOURCES = {
    "P196.NeutralNineCap.RankDataRecovered.Depth2": "0774f49dca6f1cfadfc37f778c6ee0ccc9b7221d6bc716508068d63351eebf74",
    "P196.NeutralNineCap.RankDataRecovered.Depth3": "4dbcd2c873b8b18b4cd9f9727e5da63512993b97b8d4bf0f7c9d253a7461c69b",
    "P196.NeutralNineCap.RankDataRecovered.Depth4": "f29801e379f6037f3637261ce46ace0055018fdd730252d5dbf0e2e954912c1a",
    "P196.NeutralNineCap.RankDataRecovered.Depth5": "b16b3690bc84c84210669993d6255e5f5d8210fc29eab92f05a6d01430966e9a",
    "P196.NeutralNineCap.RankDataRecovered.Depth6": "de39f3fa17d67f1e314476cd27703b83c3eb2ea8144e142ba5e47a9415eedb51",
    "P196.NeutralNineCap.RankDataRecovered.Depth7": "6cd69697d9b7b46e7147f000d750d811118551acd21c5a06236de1be848fbde7",
}
DATA_PRODUCER_SHA = "4745656a701453b2f137d69e1e0cb538318c4c7cd1caa9d20c7b8d1f797562b2"
DATA_RECOVERY_FILES_SHA = "1e9399b74894f91f51fa95674b8948d85c8bccab0f8827c15c9313fd1dcfb420"

def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            h.update(block)
    return h.hexdigest()

def atomic(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + ".tmp")
    temp.write_text(json.dumps(value, indent=2) + "\n")
    temp.replace(path)

def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result

def query(args, cwd, env):
    return subprocess.check_output(args, cwd=cwd, env=env, text=True).strip()

def interrupted(signum, frame):
    raise InterruptedError("Proof runner interrupted by signal " + str(signum))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--intake", required=True)
    parser.add_argument("--out", required=True)
    parser.add_argument("--pins", required=True)
    parser.add_argument("--compiler", required=True)
    parser.add_argument("--checker", required=True)
    parser.add_argument("--source-commit", required=True)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Python optimization is not permitted.")
    signal.signal(signal.SIGTERM, interrupted)
    repo = Path.cwd().resolve()
    out = Path(args.out).resolve()
    assert not out.exists(), "Preserve every prior attempt."
    out.mkdir(parents=True)
    receipt = out / "execution.json"
    record = {
        "schema": 1, "status": "starting", "proof_gate_status": "not_started",
        "source_commit": args.source_commit, "actions": [], "targets": {}, "completed_targets": [],
        "workflow_run": os.environ.get("GITHUB_RUN_ID"),
        "workflow_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "existing_pairs_compilation": False, "existing_pairs_replay": False,
        "graph_query_invoked": False, "normalization_export_invoked": False,
        "p196_status": "UNDECIDED", "native_rank_outcome": "UNKNOWN_SEPARATE_ATTEMPT",
    }
    atomic(receipt, record)
    generated = {}
    try:
        env = dict(os.environ)
        for key in ("GH_TOKEN", "GITHUB_TOKEN", "ACTIONS_RUNTIME_TOKEN", "ACTIONS_ID_TOKEN_REQUEST_TOKEN",
                    "PYTHONPATH", "PYTHONHOME", "LEAN_PATH", "LEAN_SYSROOT"):
            env.pop(key, None)
        env.update(LEAN_NUM_THREADS="1", PYTHONNOUSERSITE="1", PYTHONHASHSEED="0",
                   PYTHONDONTWRITEBYTECODE="1", ELAN_TOOLCHAIN="leanprover/lean4:v4.19.0")
        assert os.environ["GITHUB_REF_NAME"] == BRANCH and os.environ["GITHUB_RUN_ATTEMPT"] == "1"
        assert os.environ["GITHUB_SHA"] == args.source_commit
        assert query(["git", "rev-parse", "HEAD"], repo, env) == args.source_commit
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
        plan_path = Path(args.pins).resolve()
        assert sha(plan_path) == os.environ["PINS_SHA256"]
        plan = json.loads(plan_path.read_text())
        assert plan["branch"] == BRANCH and sha(__file__) == plan["runner_sha256"]
        assert plan["scope"]["graph_query"] is False
        assert plan["limits"] == {
            "cpu_affinity_count": 1, "threads": 1, "address_space_bytes": 8 * 1024**3,
            "proof_action_cpu_seconds": 1200, "proof_action_wall_seconds": 1210,
            "workflow_attempt_must_equal": 1,
        }
        subprocess.run(["git", "merge-base", "--is-ancestor", plan["base_commit"], args.source_commit],
                       cwd=repo, env=env, check=True)
        helper_path = repo / plan["intake_path"]
        utility_path = repo / plan["utility_path"]
        assert sha(helper_path) == plan["intake_sha256"]
        assert sha(utility_path) == plan["utility_sha256"] == UTILITY_SHA
        intake = load_module("individually_accepted_target_intake", helper_path)
        util = intake.utility(repo, plan)
        # An earlier successful hosted target must be restored instead of repeated.
        reports = repo / "reports/research/EightPrefixCertificateRecovery"
        previous_receipts = set(reports.glob("*/execution.json")) | set(reports.glob("*/gate/execution.json"))
        for previous in sorted(previous_receipts):
            old = intake.read_json(previous)
            for name, target in old.get("targets", {}).items():
                if target.get("status") == "passed" and name in plan["modules"]:
                    assert target["source_sha256"] != plan["modules"][name]["sha256"], (
                        "Already accepted hosted object: restore it and revise the explicit input plan.", name, str(previous))
        imported = intake.recovered(Path(args.intake).resolve(), plan, util)
        modules = imported["modules"]
        assert len(modules) == plan["transport_artifact"]["accepted_pair_count"]
        assert len(modules) == plan["scope"]["reused_pairs"]
        assert imported["receipt"]["source_plan_sha256"] == sha(plan_path)
        intake_receipt_sha = sha(imported["receipt_path"])
        intake_modules_sha = sha(Path(args.intake).resolve() / "modules.json")
        payload = out / "payload"
        shutil.copytree(imported["payload"], payload, symlinks=False)
        inputs = out / "inputs"
        inputs.mkdir()
        frozen = {}
        items = list(plan["modules"].values()) + list(plan["evidence"]) + list(plan["support_files"])
        for item in items:
            source = intake.file_at(repo, item["path"])
            assert source.is_file() and not source.is_symlink()
            assert sha(source) == item["sha256"] and source.stat().st_size == item["bytes"]
            target = intake.file_at(inputs, item["path"])
            assert not target.exists()
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target); target.chmod(0o444)
            assert sha(target) == item["sha256"]
            frozen[item["path"]] = item["sha256"]
        for source, name in ((plan_path, "source_pins.json"), (helper_path, "intake_passed_targets.py"),
                             (utility_path, "gate_utility.py"), (Path(__file__).resolve(), "gate_controller.py")):
            shutil.copyfile(source, out / name)
        shutil.copyfile(imported["receipt_path"], out / "accepted_input_intake_receipt.json")
        shutil.copyfile(Path(args.intake).resolve() / "modules.json", out / "accepted_input_modules.json")
        order = plan["target_order"]
        assert 0 < len(order) == len(set(order)) and set(order) == set(plan["modules"])
        assert all(plan["modules"][name]["classification"] in (NEW, RESTORATION, LITERAL) for name in order)
        restoration_order = [name for name in order if plan["modules"][name]["classification"] == RESTORATION]
        new_order = [name for name in order if plan["modules"][name]["classification"] == NEW]
        literal_order = [name for name in order if plan["modules"][name]["classification"] == LITERAL]
        counts = {
            "modules": len(order), "restoration_modules": len(restoration_order),
            "new_proof_modules": len(new_order), "literal_data_modules": len(literal_order),
            "printed_endpoints": sum(len(plan["modules"][name]["endpoints"]) for name in order),
            "restored_endpoints": sum(len(plan["modules"][name]["endpoints"]) for name in restoration_order),
            "new_endpoints": sum(len(plan["modules"][name]["endpoints"]) for name in new_order),
        }
        assert counts == plan["target_counts"]
        ready, bindings = set(modules), {}
        for name in order:
            item = plan["modules"][name]
            assert re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", name)
            assert item["module"] == name and name not in ready
            source = intake.file_at(repo, item["path"])
            assert intake.imports(source) == item["imports"]
            assert all(dep in ready for dep in item["imports"] if dep.startswith("P196."))
            assert not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b", source.read_text())
            assert len(item["endpoints"]) == len(set(item["endpoints"]))
            if item["classification"] == LITERAL:
                assert item["sha256"] == LITERAL_SOURCES[name]
                assert item["endpoints"] == [] and item["new_mathematical_credit"] is False
                assert item["definition_only"] is True
                assert item["literal_evidence"] == {
                    "producer_sha256": DATA_PRODUCER_SHA,
                    "recovery_files_sha256": DATA_RECOVERY_FILES_SHA,
                    "source_sha256": item["sha256"],
                    "mathematical_endpoint_count": 0,
                }
                assert not re.search(r"^\s*#print\s+axioms\b", source.read_text(), re.M)
            else:
                assert len(item["endpoints"]) > 0
                assert item["new_mathematical_credit"] is (item["classification"] == NEW)
            binding = {
                "source": "sources/" + name.replace(".", "/") + ".lean",
                "object": "lib/" + name.replace(".", "/") + ".olean",
                "source_sha256": item["sha256"], "imports": item["imports"], "endpoints": item["endpoints"],
            }
            target = intake.file_at(payload, binding["source"])
            assert not target.exists() and not intake.file_at(payload, binding["object"]).exists()
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target); target.chmod(0o444)
            bindings[name] = binding
            ready.add(name)
        compiler, checker = Path(args.compiler).resolve(), Path(args.checker).resolve()
        runtime = plan["runtime"]
        assert compiler.is_file() and sha(compiler) == runtime["compiler_sha256"]
        assert checker.is_file() and sha(checker) == runtime["checker_sha256"]
        checker_root = repo / "lean/.lake/lean4checker"
        assert checker == (checker_root / ".lake/build/bin/lean4checker").resolve()
        assert query(["git", "rev-parse", "HEAD"], checker_root, env) == runtime["checker_commit"]
        assert query(["git", "remote", "get-url", "origin"], checker_root, env).removesuffix(".git") == runtime["checker_repository"]
        subprocess.run(["git", "diff", "--exit-code", "HEAD", "--"], cwd=checker_root, env=env, check=True)
        version = query([str(compiler), "--version"], repo, env)
        assert "4.19.0" in version
        env.update(LEAN_PATH=str(payload / "lib"), LEAN_SYSROOT=str(compiler.parent.parent))
        def check_inputs():
            assert sha(plan_path) == os.environ["PINS_SHA256"] == sha(out / "source_pins.json")
            assert sha(__file__) == plan["runner_sha256"] == sha(out / "gate_controller.py")
            assert sha(helper_path) == plan["intake_sha256"] == sha(out / "intake_passed_targets.py")
            assert sha(utility_path) == UTILITY_SHA == sha(out / "gate_utility.py")
            assert sha(imported["receipt_path"]) == intake_receipt_sha == sha(out / "accepted_input_intake_receipt.json")
            assert sha(Path(args.intake).resolve() / "modules.json") == intake_modules_sha
            assert sha(out / "accepted_input_modules.json") == intake_modules_sha
            assert sha(compiler) == runtime["compiler_sha256"] and sha(checker) == runtime["checker_sha256"]
            for path, digest in frozen.items():
                assert sha(intake.file_at(repo, path)) == digest == sha(intake.file_at(inputs, path))
            for binding in modules.values():
                assert sha(intake.file_at(payload, binding["source"])) == binding["source_sha256"]
                assert sha(intake.file_at(payload, binding["object"])) == binding["object_sha256"]
            for name, binding in bindings.items():
                assert sha(intake.file_at(payload, binding["source"])) == binding["source_sha256"]
                obj = intake.file_at(payload, binding["object"])
                if name in generated:
                    assert obj.is_file() and sha(obj) == generated[name]
                    if plan["modules"][name]["classification"] == RESTORATION:
                        assert generated[name] == plan["modules"][name]["expected_restored_object_sha256"], (
                            "Restored object differs from its recorded accepted object", name)
                else:
                    assert not obj.exists()
            expected = {binding["object"] for binding in modules.values()}
            expected.update(bindings[name]["object"] for name in generated)
            assert {p.relative_to(payload).as_posix() for p in (payload / "lib").rglob("*.olean")} == expected
        check_inputs()
        record.update(
            status="running", proof_gate_status="running", source_plan_sha256=sha(plan_path),
            input_artifact=plan["transport_artifact"], input_intake_receipt_sha256=intake_receipt_sha,
            reused_source_object_pairs=len(modules), verified_import_bindings=modules,
            new_source_bindings=plan["modules"], historical_attempts=plan["historical_attempts"],
            restoration_only_targets=restoration_order, new_mathematical_targets=new_order,
            literal_data_targets=literal_order, proposed_target_counts=counts,
            compiler_sha256=sha(compiler), checker_sha256=sha(checker),
            checker_commit=runtime["checker_commit"], compiler_version=version,
            python_version=sys.version, python_executable=sys.executable, python_sha256=sha(sys.executable),
        )
        atomic(receipt, record)
        config = {"modules": modules, "targets": bindings, "target_order": order}
        util.run_targets(config, out, payload, compiler, checker, env, receipt, record, generated, check_inputs)
        check_inputs()
        assert record["completed_targets"] == order
        assert all(record["targets"][name]["status"] == "passed" for name in order)
        record.update(status="passed", proof_gate_status="passed",
                      restoration_modules_accepted=restoration_order, new_mathematical_modules_accepted=new_order,
                      literal_data_modules_accepted=literal_order,
                      restored_endpoint_count=counts["restored_endpoints"], new_endpoint_count=counts["new_endpoints"],
                      source_and_object_inputs_unchanged=True,
                      scope="Only explicit new targets were gated. All existing accepted input pairs were reused without compilation or replay. "
                            "Exact recovered literal-data modules retain zero mathematical-endpoint credit; their original bytes received strict compilation, "
                            "official same-object replay and an import-only audit. Every proof target retains its printed endpoint audit. "
                            "No graph query, full finite census, HeadRigid7 theorem, physical cap, First228 witness or P196 verdict is claimed.")
    except BaseException as error:
        record.update(status="failed", error=repr(error), traceback=traceback.format_exc())
        if any(t.get("status") == "failed" for t in record["targets"].values()):
            record["proof_gate_status"] = "failed"
        raise
    finally:
        # The terminal proof outcome is durable before optional inventory work.
        atomic(receipt, record)
        try:
            compact = {
                "status": record["status"], "proof_gate_status": record["proof_gate_status"],
                "source_commit": record["source_commit"], "existing_pairs_compilation": False,
                "existing_pairs_replay": False, "reused_source_object_pairs": record.get("reused_source_object_pairs"),
                "graph_query_invoked": False,
                "targets": [{
                    "module": name, "status": target.get("status"),
                    "accepted": target.get("status") == "passed",
                    "source_sha256": target.get("source_sha256"),
                    "object_sha256": target.get("object_sha256"),
                    "receipt_sha256": sha(out / ("target-" + str(index) + ".json")),
                    "exits": {key: target.get(key, {}).get("exit_code")
                              for key in ("build", "replay", "endpoint_audit")},
                    "axioms": target.get("axioms"),
                    "classification": record.get("new_source_bindings", {}).get(name, {}).get("classification"),
                    "new_mathematical_credit": record.get("new_source_bindings", {}).get(name, {}).get("new_mathematical_credit"),
                    "printed_endpoint_count": len(target.get("endpoints", [])),
                    "expected_restored_object_sha256": record.get("new_source_bindings", {}).get(name, {}).get("expected_restored_object_sha256"),
                } for index, (name, target) in enumerate(record["targets"].items())],
                "blocked_targets": record.get("blocked_targets", []),
                "p196_status": "UNDECIDED",
            }
            atomic(out / "target_summary.json", compact)
            print(json.dumps(compact, sort_keys=True), flush=True)
            atomic(out / "artifact_files.json", {
                p.relative_to(out).as_posix(): sha(p) for p in out.rglob("*")
                if p.is_file() and p != out / "artifact_files.json"
            })
        except BaseException as error:
            record["artifact_manifest_error"] = repr(error)
            atomic(receipt, record)
        print(json.dumps({"status": record["status"], "proof_gate_status": record["proof_gate_status"],
                          "receipt": str(receipt)}, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
