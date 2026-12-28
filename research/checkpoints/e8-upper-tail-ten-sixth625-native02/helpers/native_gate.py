#!/usr/bin/env python3
"""Fixed Depth4 literal partition profile; original native/hosted controllers stay unchanged."""
from pathlib import Path
import argparse, hashlib, importlib.util, json, os, re, shutil, signal, subprocess, sys, traceback
sys.dont_write_bytecode = True
NATIVE_SCHEMA = 'e8-native-depth4-partitioned-literal-gate-v1'
COMPILER_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
CHECKER_TREE = "2153faeae5e2e0fd2a8bc04bde47f0c81174dc20"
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

# This fixed profile records a new source representation, not new producer output.
DEPTH4_PARTITION_PROFILE = {'schema': 'e8-fixed-depth4-partitioned-literal-profile-v1', 'original_source_sha256': 'f29801e379f6037f3637261ce46ace0055018fdd730252d5dbf0e2e954912c1a', 'literal_module_count': 23, 'mathematical_endpoint_count': 0, 'files': {'candidate_modules.json': {'path': 'research/ci/e8_prefix_certificate_recovery/depth4_literal_partition_v1/candidate_modules.json', 'sha256': '642051117a35152b37b6eb1cb36602ebc1fa4302c5093b42f6537031c1426885', 'bytes': 45004}, 'transformation_receipt.json': {'path': 'research/ci/e8_prefix_certificate_recovery/depth4_literal_partition_v1/transformation_receipt.json', 'sha256': 'c6bd1ddd664d19f5682d7fe939b169d1cfef324549005a988b6c30a58777c82c', 'bytes': 6495}, 'subtree_bindings.json': {'path': 'research/ci/e8_prefix_certificate_recovery/depth4_literal_partition_v1/subtree_bindings.json', 'sha256': '42c039ba8bcfdd5d50a20f454a1bb3f4b9e3c3debe28ebe2a02f52134b4fe7f6', 'bytes': 34533}, 'PARTITION_SPECIFICATION.json': {'path': 'research/ci/e8_prefix_certificate_recovery/depth4_literal_partition_v1/PARTITION_SPECIFICATION.json', 'sha256': '111c1e3a81531affa6e9f0ce6148ccc9fff8bd0520b2b4aecc83b714105db40f', 'bytes': 12103}, 'split_depth4_literal.py': {'path': 'research/ci/e8_prefix_certificate_recovery/depth4_literal_partition_v1/split_depth4_literal.py', 'sha256': '01aecd4b642db8a4cbd26650f8efb4aaf6468f59f57f0da49a193cad01e5c952', 'bytes': 46483}, 'transformer_source_review.json': {'path': 'research/ci/e8_prefix_certificate_recovery/depth4_literal_partition_v1/transformer_source_review.json', 'sha256': '2cf843c178aebe122ab4ba7dd3d731ebbff107fa027eb80a9d75bd806befc3a6', 'bytes': 7175}, 'actual_output_review.json': {'path': 'research/ci/e8_prefix_certificate_recovery/depth4_literal_partition_v1/actual_output_review.json', 'sha256': 'd2e10787d363d12678f8534ed3319e52f8b081640b4b9877bfebd2983eb59831', 'bytes': 3527}, 'ACTUAL_SOURCE_HANDOFF.json': {'path': 'research/ci/e8_prefix_certificate_recovery/depth4_literal_partition_v1/ACTUAL_SOURCE_HANDOFF.json', 'sha256': 'fd703f2ba51fa5c1805a7f5ac1343956c7e19bd6907134ed1191bf3db75f6f53', 'bytes': 19798}}}
DEPTH4_CHUNK_PREFIX = "P196.NeutralNineCap.RankDataRecovered.Depth4LiteralChunks."

def partition_profile(plan, root):
    assert plan["literal_partition_profile"] == DEPTH4_PARTITION_PROFILE
    evidence = plan["evidence"]
    listed = {item["path"]: item for item in evidence}
    assert len(listed) == len(evidence), "Duplicate evidence path"
    for expected in DEPTH4_PARTITION_PROFILE["files"].values():
        assert listed[expected["path"]] == expected
        path = Path(root) / expected["path"]
        assert path.is_file() and not path.is_symlink()
        assert path.stat().st_size == expected["bytes"] and sha(path) == expected["sha256"]
    descriptor = DEPTH4_PARTITION_PROFILE["files"]["candidate_modules.json"]
    profile = json.loads((Path(root) / descriptor["path"]).read_bytes())
    assert profile["schema"] == "e8-depth4-partitioned-literal-candidates-v1"
    assert profile["status"] == "NOT_A_PROOF_PLAN_NOT_ALLOWLISTED_KERNEL_NOT_RUN"
    order = profile["literal_module_order"]
    assert len(order) == len(set(order)) == len(profile["modules"]) == 23
    assert set(order) == set(profile["modules"])
    assert profile["literal_module_count"] == 23 and profile["mathematical_endpoint_count"] == 0
    scheduled = [name for name in plan["target_order"] if name in profile["modules"]]
    assert scheduled == [name for name in order if name in set(scheduled)]
    return profile

def partition_literal(item, source, profile):
    name = item["module"]
    if name.startswith(DEPTH4_CHUNK_PREFIX):
        assert name in profile["modules"], "Unknown partition chunk"
    if name not in profile["modules"]:
        return False
    expected = profile["modules"][name]
    assert item["path"] == "research/checkpoints/e8-prefix-certificate-recovery/sources/" + name.replace(".", "/") + ".lean"
    assert "literal_evidence" not in item, "Partitioned bytes are not original producer bytes"
    for key in ("sha256", "bytes", "imports", "classification", "definition_only", "endpoints",
                "new_mathematical_credit", "role", "original_literal_evidence", "literal_partition_evidence"):
        assert item[key] == expected[key], (name, key)
    assert item["classification"] == LITERAL
    assert item["definition_only"] is True and item["new_mathematical_credit"] is False
    assert item["endpoints"] == []
    assert type(item["bytes"]) is int and Path(source).stat().st_size == item["bytes"]
    assert sha(source) == item["sha256"]
    text = Path(source).read_text()
    assert re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", text, re.M) == item["imports"]
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b", text)
    assert not re.search(r"^\s*#print\s+axioms\b", text, re.M)
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--intake", required=True)
    parser.add_argument("--out", required=True)
    parser.add_argument("--pins", required=True)
    parser.add_argument("--compiler", required=True)
    parser.add_argument("--checker", required=True)
    parser.add_argument("--source-commit", required=True)
    parser.add_argument("--pins-sha256", required=True)
    parser.add_argument("--context", required=True)
    parser.add_argument("--context-sha256", required=True)
    parser.add_argument("--native-run-id", required=True)
    parser.add_argument("--history-root", required=True)
    parser.add_argument("--checker-source-root", required=True)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Python optimization is not permitted.")
    signal.signal(signal.SIGTERM, interrupted)
    repo = Path.cwd().resolve()
    history = Path(args.history_root).resolve()
    assert not history.is_relative_to(repo), "Native evidence must be outside the clean source checkout."
    assert re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,95}", args.native_run_id)
    assert args.native_run_id not in (".", "..")
    history.mkdir(parents=True, exist_ok=True)
    out = Path(args.out).absolute()
    assert out == history / args.native_run_id
    assert not os.path.lexists(out), "Preserve every prior attempt."
    out.mkdir()
    receipt = out / "execution.json"
    record = {
        "schema": NATIVE_SCHEMA, "execution_mode": "native", "status": "starting",
        "proof_gate_status": "not_started", "source_commit": args.source_commit,
        "native_run_id": args.native_run_id, "native_history_root": str(history),
        "actions": [], "targets": {}, "completed_targets": [],
        "existing_pairs_compilation": False, "existing_pairs_replay": False,
        "graph_query_invoked": False, "normalization_export_invoked": False,
        "p196_status": "UNDECIDED", "native_rank_outcome": "UNKNOWN_SEPARATE_ATTEMPT",
    }
    atomic(receipt, record)
    generated = {}
    lock_path = history / "active-native-gate.lock"
    lock_owned = False
    try:
        with lock_path.open("x") as lock:
            lock_owned = True
            lock.write(json.dumps({"native_run_id": args.native_run_id, "pid": os.getpid(),
                                   "out": str(out), "source_commit": args.source_commit}) + "\n")
        env = dict(os.environ)
        for key in list(env):
            upper = key.upper()
            if (upper.startswith(("GITHUB_", "ACTIONS_", "GIT_CONFIG_", "GIT_TRACE")) or
                    any(token in upper for token in ("TOKEN", "PASSWORD", "SECRET", "CREDENTIAL", "AUTHORIZATION")) or
                    upper in ("PYTHONPATH", "PYTHONHOME", "LEAN_PATH", "LEAN_SYSROOT")):
                env.pop(key, None)
        env.update(LEAN_NUM_THREADS="1", PYTHONNOUSERSITE="1", PYTHONHASHSEED="0",
                   PYTHONDONTWRITEBYTECODE="1", ELAN_TOOLCHAIN="leanprover/lean4:v4.19.0")
        context_path = Path(args.context).resolve()
        assert sha(context_path) == args.context_sha256
        context = json.loads(context_path.read_text())
        required_context = {"schema", "execution_mode", "native_run_id", "source_commit", "source_tree",
                            "native_history_root", "source_plan_sha256", "controller_sha256"}
        optional_context = {"source_bundle_sha256", "source_bundle_base_commit", "publication_commit"}
        assert required_context <= set(context) <= required_context | optional_context
        for key in optional_context & set(context):
            assert re.fullmatch(r"[0-9a-f]{64}" if key.endswith("sha256") else r"[0-9a-f]{40}", context[key])
        assert context["schema"] == "e8-native-proof-context-v1"
        assert context["execution_mode"] == "native" and context["native_run_id"] == args.native_run_id
        assert context["source_commit"] == args.source_commit
        assert re.fullmatch(r"[0-9a-f]{40}", context["source_tree"])
        assert context["native_history_root"] == str(history)
        assert query(["git", "rev-parse", "HEAD"], repo, env) == args.source_commit
        assert query(["git", "rev-parse", "HEAD^{tree}"], repo, env) == context["source_tree"]
        assert query(["git", "status", "--porcelain=v1", "--untracked-files=all"], repo, env) == "", (
            "Use a separate clean committed source checkout; preserve all working changes elsewhere.")
        record.update(source_tree=context["source_tree"], native_context_sha256=args.context_sha256,
                      native_context=context)
        atomic(receipt, record)
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
        plan_path = Path(args.pins).resolve()
        assert sha(plan_path) == args.pins_sha256 == context["source_plan_sha256"]
        plan = json.loads(plan_path.read_text())
        assert plan["execution_mode"] == "native" and sha(__file__) == plan["runner_sha256"]
        assert context["controller_sha256"] == plan["runner_sha256"]
        assert plan["scope"]["graph_query"] is False
        assert plan["limits"] == {
            "cpu_affinity_count": 1, "threads": 1, "address_space_bytes": 8 * 1024**3,
            "proof_action_cpu_seconds": 1200, "proof_action_wall_seconds": 1210,
            "native_attempt_is_fresh": True,
        }
        subprocess.run(["git", "merge-base", "--is-ancestor", plan["base_commit"], args.source_commit],
                       cwd=repo, env=env, check=True)
        helper_path = repo / plan["intake_path"]
        utility_path = repo / plan["utility_path"]
        assert sha(helper_path) == plan["intake_sha256"]
        assert sha(utility_path) == plan["utility_sha256"] == UTILITY_SHA
        for frozen_file in (plan_path, Path(__file__).resolve(), helper_path, utility_path):
            assert frozen_file.is_relative_to(repo) and not frozen_file.is_symlink()
            tracked = frozen_file.relative_to(repo).as_posix()
            assert query(["git", "ls-files", "--error-unmatch", "--", tracked], repo, env) == tracked
        intake = load_module("individually_accepted_target_intake", helper_path)
        util = intake.utility(repo, plan)
        # Any individually accepted same-source target is an input, never a retry.
        previous_receipts = set(history.glob("*/execution.json"))
        for name in ("EightPrefixCertificateRecovery", "EightPrefixCertificateNative"):
            reports = repo / "reports/research" / name
            previous_receipts.update(reports.glob("*/execution.json"))
            previous_receipts.update(reports.glob("*/gate/execution.json"))
        previous_receipts.discard(receipt)
        observed_previous = []
        for previous in sorted(previous_receipts):
            assert previous.is_file() and not previous.is_symlink()
            old = intake.read_json(previous)
            observed_previous.append({"path": str(previous), "sha256": sha(previous)})
            for name, target in old.get("targets", {}).items():
                if target.get("status") == "passed" and name in plan["modules"]:
                    assert target["source_sha256"] != plan["modules"][name]["sha256"], (
                        "Already accepted object: restore its exact bytes and revise the input plan.", name, str(previous))
        record["observed_prior_receipts"] = observed_previous
        input_directory = Path(args.intake).resolve()
        input_plan_path = input_directory / "source_pins.json"
        contract = plan["native_input"]
        assert sha(input_plan_path) == contract["source_plan_sha256"]
        input_plan = intake.read_json(input_plan_path)
        assert input_plan["intake_sha256"] == plan["intake_sha256"]
        assert input_plan["intake_path"] == plan["intake_path"]
        imported = intake.recovered(input_directory, input_plan, util)
        modules = imported["modules"]
        assert len(modules) == contract["pairs"] == plan["scope"]["reused_pairs"]
        assert sha(imported["receipt_path"]) == contract["intake_receipt_sha256"]
        assert sha(input_directory / "modules.json") == contract["modules_sha256"]
        assert imported["receipt"]["source_plan_sha256"] == sha(input_plan_path)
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
            assert query(["git", "ls-files", "--error-unmatch", "--", item["path"]], repo, env) == item["path"]
            assert sha(source) == item["sha256"] and source.stat().st_size == item["bytes"]
            target = intake.file_at(inputs, item["path"])
            assert not target.exists()
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target); target.chmod(0o444)
            assert sha(target) == item["sha256"]
            frozen[item["path"]] = item["sha256"]
        for source, name in ((plan_path, "source_pins.json"), (helper_path, "intake_source.py"),
                             (utility_path, "gate_utility.py"), (Path(__file__).resolve(), "gate_controller.py"),
                             (context_path, "native_context.json"), (input_plan_path, "accepted_input_source_pins.json")):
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
        partition = partition_profile(plan, repo)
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
            if partition_literal(item, source, partition):
                pass
            elif item["classification"] == LITERAL:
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
        assert compiler.is_file() and os.access(compiler, os.X_OK)
        assert checker.is_file() and os.access(checker, os.X_OK)
        assert sha(compiler) == runtime["compiler_sha256"] == COMPILER_SHA
        assert sha(checker) == runtime["checker_sha256"] == CHECKER_SHA
        assert runtime["checker_commit"] == CHECKER_COMMIT
        assert runtime["lean_release"] == "leanprover/lean4:v4.19.0"
        checker_root = Path(args.checker_source_root).resolve()
        assert query(["git", "rev-parse", "HEAD"], checker_root, env) == CHECKER_COMMIT
        assert query(["git", "rev-parse", "HEAD^{tree}"], checker_root, env) == CHECKER_TREE
        subprocess.run(["git", "diff", "--exit-code", "HEAD", "--"], cwd=checker_root, env=env, check=True)
        # A public prerequisite-free source bundle may have a local origin URL.
        # Exact official source commit/tree and accepted binary hash bind the checker.
        version = query([str(compiler), "--version"], repo, env)
        assert "4.19.0" in version
        env.update(LEAN_PATH=str(payload / "lib"), LEAN_SYSROOT=str(compiler.parent.parent))
        def check_inputs():
            assert sha(plan_path) == args.pins_sha256 == sha(out / "source_pins.json")
            assert sha(context_path) == args.context_sha256 == sha(out / "native_context.json")
            assert query(["git", "rev-parse", "HEAD"], repo, env) == args.source_commit
            assert query(["git", "rev-parse", "HEAD^{tree}"], repo, env) == context["source_tree"]
            assert query(["git", "status", "--porcelain=v1", "--untracked-files=all"], repo, env) == ""
            assert sha(input_plan_path) == contract["source_plan_sha256"] == sha(out / "accepted_input_source_pins.json")
            assert sha(__file__) == plan["runner_sha256"] == sha(out / "gate_controller.py")
            assert sha(helper_path) == plan["intake_sha256"] == sha(out / "intake_source.py")
            assert sha(utility_path) == UTILITY_SHA == sha(out / "gate_utility.py")
            assert sha(imported["receipt_path"]) == intake_receipt_sha == sha(out / "accepted_input_intake_receipt.json")
            assert sha(Path(args.intake).resolve() / "modules.json") == intake_modules_sha
            assert sha(out / "accepted_input_modules.json") == intake_modules_sha
            assert sha(compiler) == runtime["compiler_sha256"] == COMPILER_SHA
            assert sha(checker) == runtime["checker_sha256"] == CHECKER_SHA
            assert query(["git", "rev-parse", "HEAD"], checker_root, env) == CHECKER_COMMIT
            assert query(["git", "rev-parse", "HEAD^{tree}"], checker_root, env) == CHECKER_TREE
            subprocess.run(["git", "diff", "--exit-code", "HEAD", "--"], cwd=checker_root, env=env, check=True)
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
            input_artifact=input_plan.get("transport_artifact"),
            input_source_plan_sha256=sha(input_plan_path), native_input_contract=contract,
            input_intake_receipt_sha256=intake_receipt_sha,
            reused_source_object_pairs=len(modules), verified_import_bindings=modules,
            new_source_bindings=plan["modules"], historical_attempts=plan["historical_attempts"],
            restoration_only_targets=restoration_order, new_mathematical_targets=new_order,
            literal_data_targets=literal_order, proposed_target_counts=counts,
            compiler_sha256=sha(compiler), checker_sha256=sha(checker),
            checker_commit=CHECKER_COMMIT, checker_tree=CHECKER_TREE, compiler_version=version,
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
                "execution_mode": "native", "native_run_id": args.native_run_id,
                "source_commit": record["source_commit"], "source_tree": record.get("source_tree"),
                "native_context_sha256": record.get("native_context_sha256"), "existing_pairs_compilation": False,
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
                          "execution_mode": "native", "native_run_id": args.native_run_id,
                          "receipt": str(receipt)}, sort_keys=True), flush=True)
        if lock_owned:
            lock_record = json.loads(lock_path.read_text())
            assert lock_record["native_run_id"] == args.native_run_id and lock_record["pid"] == os.getpid()
            lock_path.unlink()

if __name__ == "__main__":
    main()
