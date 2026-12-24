#!/usr/bin/env python3
"""Relocate the reviewed native08 gate without editing its controls or inputs."""
from pathlib import Path, PurePosixPath
import ast
import base64
import copy
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys
import traceback
import urllib.request
import zlib

ROOT = Path(__file__).resolve().parent
REPO = Path.cwd().resolve()
BRANCH = "research/2fda-native-symbolic-hosted08"
CONTROLS = Path("/dev/shm/p196_orbit_symbolic08")
PREFIX_DIR = Path("/dev/shm/p196_native_symbolic")
ARTIFACT = Path("/workspace/scratch/2fda1e9ac317/recovery_reconnected/hosted07/p196_2fda_verified84_artifact.zip")
INSTALLED = Path("/workspace/scratch/3bf3583add39/p196_runtime/installed")
CS = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
KS = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
KC = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
US = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
NATIVE_CONTROLLER = "7736ed052c564af336d6eab778850f015edd7633f3b5e0c2eb8b5480153b9a99"
NATIVE_HELPER = "1dc55319edb058f25666f004fab3412325b5f9b0f9e8a22b64f0a8f4c6cf9793"
NATIVE_PLAN = "7594d73b2a083e1f5f0035da90ffd84fbf37fde258f41eb0356fd414c3211b2f"
WIDTH7_HELPER = "f13aa6fe72597df94411708503ee4d451397fe2eefa26a4d873007d6311363c1"

def digest(data):
    return hashlib.sha256(data).hexdigest()

def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as source:
        for chunk in iter(lambda: source.read(1048576), b""):
            h.update(chunk)
    return h.hexdigest()

def atomic(path, value):
    path = Path(path)
    temp = path.with_name(path.name + ".tmp")
    temp.write_text(json.dumps(value, indent=2) + "\n")
    temp.replace(path)

def parse(data):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            assert key not in result
            result[key] = value
        return result
    return json.loads(data, object_pairs_hook=unique)

def query(args, cwd=REPO):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()

def safe_relative(name):
    p = PurePosixPath(name)
    assert name and not p.is_absolute() and ".." not in p.parts
    assert "\\" not in name and p.as_posix() == name
    return p

def fetch_blob(binding):
    request = urllib.request.Request(
        "https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/" + binding["blob"],
        headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"],
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28",
                 "User-Agent": "p196-exact-hosted08-recovery"})
    with urllib.request.urlopen(request, timeout=120) as response:
        metadata = parse(response.read())
    assert metadata["sha"] == binding["blob"] and metadata["encoding"] == "base64"
    data = base64.b64decode("".join(metadata["content"].split()), validate=True)
    assert len(data) == metadata["size"] == binding["bytes"]
    assert digest(data) == binding["sha256"]
    return data

def write_new(path, data, mode=0o444):
    path = Path(path)
    assert not path.exists() and not path.is_symlink()
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)
    path.chmod(mode)

def import_pinned(label, path, expected):
    assert sha(path) == expected
    spec = importlib.util.spec_from_file_location(label, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def make_original_parent(path):
    path = Path(path)
    assert not path.exists() and not path.is_symlink()
    subprocess.run(["sudo", "install", "-d", "-m", "0755",
                    "-o", str(os.getuid()), "-g", str(os.getgid()), str(path)], check=True)
    assert path.is_dir() and not path.is_symlink()

def validate_accepted_pairs(plan, output, utility, restorer, helper, width7_helper):
    """Complete original84 receipts, seven increments and three exact supplements precede any build."""
    pairs, summaries, layers = helper.load_completed_prefixes(plan, utility, restorer.parse_json)
    assert len(pairs) == len(summaries) == 26 and len(layers) == 7
    width7_pairs, width7_summaries, width7_evidence = width7_helper.load_supplement(plan, utility, restorer.parse_json)
    assert len(width7_pairs) == 3 and set(pairs).isdisjoint(width7_pairs)
    pairs.update(width7_pairs)
    assert len(plan["modules"]) == 229 and len(plan["base_modules"]) == 116
    assert len(plan["accepted_prefix"]) == 84
    assert set(plan["modules"]) == (set(plan["base_modules"]) |
        {x["module"] for x in plan["accepted_prefix"]} | set(pairs))
    archive = restorer.VerifiedArtifact(ARTIFACT)
    try:
        assert all(plan["artifact"][key] == value for key, value in restorer.SEED.items())
        assert plan["artifact"]["path"] == str(ARTIFACT)
        base_raw = archive.read("base-pins.json")
        assert digest(base_raw) == plan["base_pins_sha256"]
        base = restorer.parse_json(base_raw)
        assert len(base["modules"]) == 116 and base["payload_sha256"] == plan["base_zip_sha256"]
        bindings = []
        for name, binding in plan["modules"].items():
            relative = name.replace(".", "/")
            assert binding["source"] == "sources/" + relative + ".lean"
            assert binding["object"] == "lib/" + relative + ".olean"
            assert all(d in plan["modules"] for d in binding["imports"] if d.startswith("P196."))
            if name in base["modules"]:
                for key in ("source_sha256", "object_sha256", "imports"):
                    assert binding[key] == base["modules"][name][key]
            for kind in ("source", "object"):
                data = pairs[name][kind] if name in pairs else archive.read("payload/" + binding[kind])
                assert digest(data) == binding[kind + "_sha256"]
                if kind == "source":
                    assert re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$",
                                      data.decode(), re.M) == binding["imports"]
                    write_new(output / "payload" / binding[kind], data)
            bindings.append({"module": name, "source_sha256": binding["source_sha256"],
                             "object_sha256": binding["object_sha256"]})
        original = restorer.parse_json(archive.read("source_pins.json"))
        restored_plan = copy.deepcopy(original)
        restored_plan["required_verified_prefix"] = plan["accepted_prefix"]
        for binding in plan["accepted_prefix"]:
            name = binding["module"]
            restored_plan["modules"][name]["public_source_path"] = (
                "payload/" + restored_plan["modules"][name]["source"])
        checked = restorer.prepare_bundles(archive, restored_plan, output, utility)
        assert len(checked) == 84
        report = {"status": "PASS_NO_COMPILER_NO_CHECKER_NO_QUERY",
                  "paired_sources_objects": bindings, "exact_pair_count": 229,
                  "original_strict_prefix_count": 84, "native_strict_prefix_count": 26,
                  "width7_restored_pair_count": 3, "width7_prefix": width7_summaries,
                  "width7_supplement_sha256": width7_evidence["increment_sha256"],
                  "base_count": 116, "native_prefix": summaries,
                  "native_increment_sha256s": [x["increment_sha256"] for x in layers],
                  "artifact_sha256": sha(ARTIFACT), "failed_objects_imported": False}
        atomic(output / "accepted-pairs-preflight.json", report)
        return report
    finally:
        archive.close()

def main():
    if not __debug__:
        raise RuntimeError("Assertions must remain enabled")
    assert len(sys.argv) == 2
    out = Path(sys.argv[1]).resolve()
    assert not out.exists()
    out.mkdir(parents=True)
    receipt = out / "bootstrap.json"
    record = {"status": "preparing", "gate_invoked": False,
              "native08_was_unlaunched": True, "source_commit": os.environ["GITHUB_SHA"],
              "branch": os.environ["GITHUB_REF_NAME"], "run_id": os.environ["GITHUB_RUN_ID"],
              "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "actions": [],
              "query_invocations": 0, "accepted_proof_rebuilds": 0}
    atomic(receipt, record)
    try:
        assert os.environ["GITHUB_ACTIONS"] == "true"
        assert os.environ["GITHUB_REF_NAME"] == BRANCH
        assert os.environ["GITHUB_RUN_ATTEMPT"] == "1", "Use a newly reviewed successor after any attempt"
        assert query(["git", "rev-parse", "HEAD"]) == os.environ["GITHUB_SHA"]
        manifest_path = ROOT / "hosted_pins.json"
        assert sha(manifest_path) == os.environ["HOSTED_PINS_SHA256"]
        hosted = parse(manifest_path.read_bytes())
        assert hosted["branch"] == BRANCH and hosted["bootstrap_sha256"] == sha(__file__)
        assert hosted["native_controller_sha256"] == NATIVE_CONTROLLER
        assert hosted["native_helper_sha256"] == NATIVE_HELPER
        assert hosted["native_plan_sha256"] == NATIVE_PLAN
        assert hosted["width7_supplement_helper_sha256"] == WIDTH7_HELPER
        assert hosted["accepted_input_pairs"] == 229 and hosted["new_target_count"] == 22
        assert hosted["new_endpoint_count"] == 48
        subprocess.run(["git", "merge-base", "--is-ancestor",
                        hosted["parent_commit"], os.environ["GITHUB_SHA"]], check=True)
        assert sha(ROOT / "collect.py") == hosted["collector_sha256"]
        assert sha(REPO / hosted["unchanged_utility_path"]) == US
        packet_bytes = fetch_blob(hosted["controls_packet"])
        write_new(out / "frozen-native08-controls.json", packet_bytes)
        packet = parse(packet_bytes)
        assert packet["accepted_input_pairs"] == 229
        assert packet["targets"] == 22 and packet["endpoints"] == 48
        assert packet["compiler_invocations"] == packet["query_invocations"] == 0
        assert not CONTROLS.exists() and not CONTROLS.is_symlink()
        CONTROLS.mkdir()
        for name, binding in packet["files"].items():
            relative = safe_relative(name)
            assert binding["encoding"] == "zlib-base64"
            data = zlib.decompress(base64.b64decode(binding["body"], validate=True))
            assert len(data) == binding["bytes"] and digest(data) == binding["sha256"]
            write_new(CONTROLS.joinpath(*relative.parts), data)
            if name.endswith(".py"):
                ast.parse(data.decode())
        assert sha(CONTROLS / "native_gate.py") == NATIVE_CONTROLLER
        assert sha(CONTROLS / "native_prefix_evidence.py") == NATIVE_HELPER
        assert sha(CONTROLS / "native_plan.json") == NATIVE_PLAN
        assert sha(CONTROLS / "utility.py") == US
        assert sha(CONTROLS / "width7_supplement.py") == WIDTH7_HELPER
        plan = parse((CONTROLS / "native_plan.json").read_bytes())
        assert plan["target_order"] == hosted["target_order"]
        assert len(plan["modules"]) == 229 and len(plan["targets"]) == 22
        assert sum(len(x["endpoints"]) for x in plan["targets"].values()) == 48
        assert plan["controller_sha256"] == NATIVE_CONTROLLER
        assert plan["native_prefix_helper_sha256"] == NATIVE_HELPER
        assert plan["width7_supplement_helper_sha256"] == WIDTH7_HELPER
        assert len(hosted["increments"]) == len(plan["native_prefix_chain"]) == 7
        assert not PREFIX_DIR.exists() and not PREFIX_DIR.is_symlink()
        PREFIX_DIR.mkdir()
        for index, (binding, original) in enumerate(zip(hosted["increments"], plan["native_prefix_chain"]), 1):
            destination = PREFIX_DIR / ("strict_increment" + str(index).zfill(2) + ".json")
            assert original["path"] == str(destination)
            assert original["sha256"] == binding["sha256"] and original["blob"] == binding["blob"]
            write_new(destination, fetch_blob(binding))
        supplement_pin = hosted["width7_supplement"]
        supplement_path = PREFIX_DIR / "width7_domain_strict_increment.json"
        assert plan["width7_supplement"]["path"] == str(supplement_path)
        for key in ("blob", "sha256", "bytes"):
            assert plan["width7_supplement"][key] == supplement_pin[key]
        write_new(supplement_path, fetch_blob(supplement_pin))
        review_raw = fetch_blob(hosted["native_controls_review"])
        write_new(out / "native-controls-independent-review.json", review_raw)
        assert all(x in review_raw.decode() for x in (NATIVE_CONTROLLER, NATIVE_HELPER, NATIVE_PLAN, WIDTH7_HELPER))
        make_original_parent(Path("/workspace/scratch/2fda1e9ac317"))
        ARTIFACT.parent.mkdir(parents=True)
        artifact_log = out / "download-artifact.log"
        with ARTIFACT.open("xb") as dest, artifact_log.open("w") as log:
            download = subprocess.run(
                ["gh", "api", "/repos/taco-jpg/p196-algorithm/actions/artifacts/" +
                 str(hosted["artifact"]["artifact_id"]) + "/zip"], stdout=dest, stderr=log)
        assert download.returncode == 0
        assert ARTIFACT.stat().st_size == hosted["artifact"]["bytes"]
        assert sha(ARTIFACT) == hosted["artifact"]["sha256"]
        ARTIFACT.chmod(0o444)
        utility = import_pinned("hosted08_unchanged_utility", CONTROLS / "utility.py", US)
        restorer = import_pinned("hosted08_exact_restorer", CONTROLS / "restore84.py",
                                 plan["restorer_sha256"])
        helper = import_pinned("hosted08_exact_native_prefix", CONTROLS / "native_prefix_evidence.py",
                               NATIVE_HELPER)
        width7_helper = import_pinned("hosted08_width7_supplement", CONTROLS / "width7_supplement.py", WIDTH7_HELPER)
        original_preflight = out / "preflight"
        original_preflight.mkdir()
        accepted = validate_accepted_pairs(plan, original_preflight, utility, restorer, helper, width7_helper)
        record.update(status="accepted_inputs_verified_before_runtime_build",
                      exact_pair_count=accepted["exact_pair_count"],
                      accepted_preflight_sha256=sha(original_preflight / "accepted-pairs-preflight.json"))
        atomic(receipt, record)
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        compiler = Path(query(["elan", "which", "lean"], REPO / "lean"))
        assert sha(compiler) == CS
        checker_root = REPO / "lean/.lake/lean4checker"
        if not (checker_root / ".git").exists():
            assert not checker_root.exists()
            checker_root.parent.mkdir(parents=True, exist_ok=True)
            action = utility.run("fetch-official-checker",
                ["git", "clone", "--depth", "1", "--branch", "v4.19.0",
                 "https://github.com/leanprover/lean4checker", str(checker_root)],
                out, env, REPO)
            record["actions"].append(action)
            atomic(receipt, record)
            assert action["status"] == "passed"
        assert query(["git", "rev-parse", "HEAD"], checker_root) == KC
        assert query(["git", "remote", "get-url", "origin"], checker_root).removesuffix(".git") == (
            "https://github.com/leanprover/lean4checker")
        subprocess.run(["git", "diff", "--exit-code", "HEAD", "--"], cwd=checker_root, check=True)
        checker = checker_root / ".lake/build/bin/lean4checker"
        if not checker.exists():
            action = utility.run("build-official-checker-only",
                                 ["lake", "build", "lean4checker"], out, env, checker_root)
            record["actions"].append(action)
            atomic(receipt, record)
            assert action["status"] == "passed"
        assert sha(checker) == KS
        make_original_parent(INSTALLED)
        compiler_root_alias = INSTALLED / "lean-4.19.0-linux"
        compiler_root_alias.symlink_to(compiler.parent.parent, target_is_directory=True)
        (INSTALLED / "bin").mkdir()
        checker_alias = INSTALLED / "bin/lean4checker"
        checker_alias.symlink_to(checker)
        assert plan["compiler_path"] == str(compiler_root_alias / "bin/lean")
        assert plan["checker_path"] == str(checker_alias)
        assert sha(plan["compiler_path"]) == CS and sha(plan["checker_path"]) == KS
        gate_output = out / "gate"
        assert not gate_output.exists()
        command = [sys.executable, str(CONTROLS / "native_gate.py"), str(gate_output)]
        env["PINS_SHA256"] = NATIVE_PLAN
        record.update(status="native_gate_running", gate_invoked=True,
                      invocation_count=1, command=command, cpu_affinity=[cpu],
                      original_controls_unchanged=True,
                      native_controller_sha256=NATIVE_CONTROLLER,
                      native_helper_sha256=NATIVE_HELPER, native_plan_sha256=NATIVE_PLAN,
                      width7_supplement_helper_sha256=WIDTH7_HELPER,
                      compiler_sha256=CS, checker_sha256=KS, checker_commit=KC)
        atomic(receipt, record)
        with (out / "native-driver.log").open("w") as log:
            gate = subprocess.run(command, cwd=REPO, env=env, stdout=log, stderr=subprocess.STDOUT)
        record["gate_exit_code"] = gate.returncode
        record["driver_log_sha256"] = sha(out / "native-driver.log")
        master = parse((gate_output / "strict-object-verification.json").read_bytes())
        record["gate_status"] = master["status"]
        record["completed_targets"] = master.get("completed_targets", [])
        record["gate_master_sha256"] = sha(gate_output / "strict-object-verification.json")
        record["status"] = "passed" if gate.returncode == 0 and master["status"] == "passed" else "failed"
        assert sha(CONTROLS / "native_gate.py") == NATIVE_CONTROLLER
        assert sha(CONTROLS / "native_prefix_evidence.py") == NATIVE_HELPER
        assert sha(CONTROLS / "native_plan.json") == NATIVE_PLAN
        assert sha(CONTROLS / "width7_supplement.py") == WIDTH7_HELPER
        if record["status"] != "passed":
            raise RuntimeError("The single native gate did not pass; preserve its exact completed prefix and diagnostics")
    except BaseException as error:
        record.update(status="failed", error=repr(error), traceback=traceback.format_exc())
        raise
    finally:
        atomic(receipt, record)

if __name__ == "__main__":
    main()
