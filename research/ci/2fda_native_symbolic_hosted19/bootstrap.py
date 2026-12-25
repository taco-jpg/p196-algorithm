#!/usr/bin/env python3
"""Isolated remaining15 symbolic19 over exact270 inputs; no accepted proof rebuild."""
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
BRANCH = "research/2fda-native-symbolic-hosted19"
CONTROLS = Path("/dev/shm/p196_hosted19_controls")
PREFIX_DIR = Path("/dev/shm/p196_native_symbolic")
ARTIFACT = Path("/workspace/scratch/2fda1e9ac317/recovery_reconnected/hosted07/p196_2fda_verified84_artifact.zip")
INSTALLED = Path("/workspace/scratch/aaec22e94ece")
CS = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
KS = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
KC = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
US = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
NATIVE_CONTROLLER = "d3a1ede96708a3b3f108ce995eceb8375aa04a7bff86e25df3f6531effe0f50d"
NATIVE_HELPER = "a510c46c13eb735945988a8156006be3706a24396c08bb92c45e39814d341501"
NATIVE_PLAN = "bb33963b2039f0fa45e3446c7a66de61788373f265991554feea0f709fb511df"
WIDTH7_HELPER = "f13aa6fe72597df94411708503ee4d451397fe2eefa26a4d873007d6311363c1"
COMPLETION_HELPER = "78cd7679be6d7f0cd9170d7b5d99fa6a2fdf72c44f63f3c126b80b564523d532"
MOVING_HELPER = "6a10041453936ef9da54d7f953732975a1ec643f87c3f716336d8f687557bf3f"
HOSTED14_HELPER = "10eef6aa32188d06f102e1275de18c44ae83ce3aab5748ebf3165b960d353384"
HOSTED15_HELPER = "4f55ef0e594284969ccdc4dde32bbe3d1eb7a276e989e15a1fc1e23e071fba9a"
HOSTED16_HELPER = "afbd2c890323ec50f829bc3d1a7e89a7edb73a7b702c67577bf4b016b8f206dd"
HOSTED17_HELPER = "ebaa34cfdf9b6e7391c247b233d25fcb2c8794f4c3b1342543cfa88b014aec90"
HOSTED18_HELPER = "790dedc78e821d31db318a1074eac24cfd3acda797c3a1c5c856a5ce3ecee3d7"
HOSTED18_PLAN = "d4608bc3c1b0f33cdfcba64035a38051533272f14ac5aefc1fce21b4c0722d98"
HOSTED17_PLAN = "7a421c260c9054e1a7aba92c55c9a6872b23e617a7300c8146f4e61da8bb1acd"
HOSTED16_PLAN = "2c48099edb7330e38192e5c6a5a6f238a4b6e35bb7dab347ed886c1adb6698c9"
RECENT_PLAN = "d8d62e6073a103f34a3d67e3fa9deb771b724f001d1526f249df9dfd39196a5e"
PREDECESSOR_PLAN = "1a65f0097d9c4536665576e6fcfc60572bd17fae8e5c1c4782d6b91803246ba2"
FOUNDATION_PLAN = "e020bf3d28752a568d966e0d457bc9eefe008098402e69874f4b34db56e8bbeb"

sys.dont_write_bytecode = True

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
                 "User-Agent": "p196-exact-hosted19-recovery"})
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

def validate_accepted_pairs(plan, output, utility, restorer, helper, width7_helper, completion_helper, moving_helper, latest_helper, recent_helper, hosted16_helper, hosted17_helper, hosted18_helper):
    """All270 exact pairs retain separate completion, Moving and five hosted layers before any build."""
    completion_pairs, completion_summaries, completion_evidence = completion_helper.load_supplement(plan, utility, restorer.parse_json)
    assert len(completion_pairs) == 1
    pairs, summaries, layers = helper.load_completed_prefixes(plan, utility, restorer.parse_json)
    assert len(pairs) == len(summaries) == 43 and len(layers) == 11
    assert set(pairs).isdisjoint(completion_pairs)
    pairs.update(completion_pairs)
    width7_pairs, width7_summaries, width7_evidence = width7_helper.load_supplement(plan, utility, restorer.parse_json)
    assert len(width7_pairs) == 3 and set(pairs).isdisjoint(width7_pairs)
    pairs.update(width7_pairs)
    assert len(pairs) == 47
    assert len(plan["modules"]) == 270 and len(plan["base_modules"]) == 116
    assert len(plan["accepted_prefix"]) == 84
    moving_names = {x["module"] for x in plan["historical_moving_accepted_prefix"]}
    latest_names = {x["module"] for x in plan["hosted14_accepted_prefix"]}
    recent_names = {x["module"] for x in plan["hosted15_accepted_prefix"]}
    hosted16_names = {x["module"] for x in plan["hosted16_accepted_prefix"]}
    hosted17_names = {x["module"] for x in plan["hosted17_accepted_prefix"]}
    hosted18_names = {x["module"] for x in plan["hosted18_accepted_prefix"]}
    assert moving_names == {"P196.NeutralNineCap.Moving"} and len(latest_names) == 3
    assert len(recent_names) == 6 and recent_names.isdisjoint(moving_names | latest_names | set(pairs))
    assert len(hosted16_names) == 1 and hosted16_names.isdisjoint(moving_names | latest_names | recent_names | set(pairs))
    assert len(hosted17_names) == 6 and hosted17_names.isdisjoint(moving_names | latest_names | recent_names | hosted16_names | set(pairs))
    assert len(hosted18_names) == 6 and hosted18_names.isdisjoint(moving_names | latest_names | recent_names | hosted16_names | hosted17_names | set(pairs))
    assert set(plan["modules"]) == (set(plan["base_modules"]) |
        {x["module"] for x in plan["accepted_prefix"]} | set(pairs) | moving_names | latest_names | recent_names | hosted16_names | hosted17_names | hosted18_names)
    assert set(plan["targets"]).isdisjoint(plan["modules"])
    reuse_root = Path(plan["accepted_input_reuse_root"])
    moving_root = Path(plan["historical_moving_input_reuse_root"])
    latest_root = Path(plan["hosted14_input_reuse_root"])
    recent_root = Path(plan["hosted15_input_reuse_root"])
    hosted16_root = Path(plan["hosted16_input_reuse_root"])
    hosted17_root = Path(plan["hosted17_input_reuse_root"])
    hosted18_root = Path(plan["hosted18_input_reuse_root"])
    assert not reuse_root.exists() and not moving_root.exists() and not latest_root.exists() and not recent_root.exists() and not hosted16_root.exists() and not hosted17_root.exists() and not hosted18_root.exists()
    assert not reuse_root.is_symlink() and not moving_root.is_symlink() and not latest_root.is_symlink() and not recent_root.is_symlink() and not hosted16_root.is_symlink() and not hosted17_root.is_symlink() and not hosted18_root.is_symlink()
    reuse_root.mkdir(parents=True)
    moving_root.mkdir(parents=True)
    latest_root.mkdir(parents=True)
    recent_root.mkdir(parents=True)
    hosted16_root.mkdir(parents=True)
    hosted17_root.mkdir(parents=True)
    hosted18_root.mkdir(parents=True)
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
            if name in moving_names or name in latest_names or name in recent_names or name in hosted16_names or name in hosted17_names or name in hosted18_names:
                continue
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
                write_new(reuse_root / binding[kind], data)
                if kind == "source":
                    write_new(output / "payload" / binding[kind], data)
            bindings.append({"module": name, "source_sha256": binding["source_sha256"],
                             "object_sha256": binding["object_sha256"]})
        assert len(bindings) == 247
        # The unchanged Moving helper reads the restored current Dynamics source.
        moving_pairs, moving_summaries, moving_evidence = moving_helper.load_supplement(plan, utility, restorer.parse_json)
        assert set(moving_pairs) == moving_names and set(pairs).isdisjoint(moving_pairs)
        for name, pair in moving_pairs.items():
            binding = plan["modules"][name]
            for kind in ("source", "object"):
                data = pair[kind]
                assert digest(data) == binding[kind + "_sha256"]
                write_new(moving_root / binding[kind], data)
                if kind == "source":
                    write_new(output / "payload" / binding[kind], data)
            assert re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", pair["source"].decode(), re.M) == binding["imports"]
            bindings.append({"module": name, "source_sha256": binding["source_sha256"],
                             "object_sha256": binding["object_sha256"]})
        assert len(bindings) == 248 and [x["module"] for x in bindings] == list(plan["modules"])[:248]
        hosted14_view = dict(plan, modules={n: plan["modules"][n] for n in list(plan["modules"])[:251]})
        latest_pairs, latest_summaries, latest_evidence = latest_helper.load_supplement(hosted14_view, utility, restorer.parse_json)
        assert set(latest_pairs) == latest_names
        assert set(latest_pairs).isdisjoint(set(pairs) | moving_names)
        assert list(latest_pairs) == list(plan["modules"])[248:251]
        for name, pair in latest_pairs.items():
            binding = plan["modules"][name]
            for kind in ("source", "object"):
                data = pair[kind]
                assert digest(data) == binding[kind + "_sha256"]
                write_new(latest_root / binding[kind], data)
                if kind == "source":
                    write_new(output / "payload" / binding[kind], data)
            assert re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", pair["source"].decode(), re.M) == binding["imports"]
            bindings.append({"module": name, "source_sha256": binding["source_sha256"],
                             "object_sha256": binding["object_sha256"]})
        assert len(bindings) == 251 and [x["module"] for x in bindings] == list(plan["modules"])[:251]
        hosted15_view = dict(plan, modules={n: plan["modules"][n] for n in list(plan["modules"])[:257]})
        recent_pairs, recent_summaries, recent_evidence = recent_helper.load_supplement(hosted15_view, utility, restorer.parse_json)
        assert set(recent_pairs) == recent_names
        assert set(recent_pairs).isdisjoint(set(pairs) | moving_names | latest_names)
        assert list(recent_pairs) == list(plan["modules"])[251:257]
        for name, pair in recent_pairs.items():
            binding = plan["modules"][name]
            for kind in ("source", "object"):
                data = pair[kind]
                assert digest(data) == binding[kind + "_sha256"]
                write_new(recent_root / binding[kind], data)
                if kind == "source":
                    write_new(output / "payload" / binding[kind], data)
            assert re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", pair["source"].decode(), re.M) == binding["imports"]
            bindings.append({"module": name, "source_sha256": binding["source_sha256"],
                             "object_sha256": binding["object_sha256"]})
        assert len(bindings) == 257 and [x["module"] for x in bindings] == list(plan["modules"])[:257]
        hosted16_view = dict(plan, modules={n: plan["modules"][n] for n in list(plan["modules"])[:258]})
        hosted16_pairs, hosted16_summaries, hosted16_evidence = hosted16_helper.load_supplement(hosted16_view, utility, restorer.parse_json)
        assert set(hosted16_pairs) == hosted16_names
        assert set(hosted16_pairs).isdisjoint(set(pairs) | moving_names | latest_names | recent_names)
        assert list(hosted16_pairs) == list(plan["modules"])[257:258]
        for name, pair in hosted16_pairs.items():
            binding = plan["modules"][name]
            for kind in ("source", "object"):
                data = pair[kind]
                assert digest(data) == binding[kind + "_sha256"]
                write_new(hosted16_root / binding[kind], data)
                if kind == "source":
                    write_new(output / "payload" / binding[kind], data)
            assert re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", pair["source"].decode(), re.M) == binding["imports"]
            bindings.append({"module": name, "source_sha256": binding["source_sha256"],
                             "object_sha256": binding["object_sha256"]})
        assert len(bindings) == 258 and [x["module"] for x in bindings] == list(plan["modules"])[:258]
        hosted17_view = dict(plan, modules={n: plan["modules"][n] for n in list(plan["modules"])[:264]})
        hosted17_pairs, hosted17_summaries, hosted17_evidence = hosted17_helper.load_supplement(hosted17_view, utility, restorer.parse_json)
        assert set(hosted17_pairs) == hosted17_names
        assert set(hosted17_pairs).isdisjoint(set(pairs) | moving_names | latest_names | recent_names | hosted16_names)
        assert list(hosted17_pairs) == list(plan["modules"])[258:264]
        for name, pair in hosted17_pairs.items():
            binding = plan["modules"][name]
            for kind in ("source", "object"):
                data = pair[kind]
                assert digest(data) == binding[kind + "_sha256"]
                write_new(hosted17_root / binding[kind], data)
                if kind == "source":
                    write_new(output / "payload" / binding[kind], data)
            assert re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", pair["source"].decode(), re.M) == binding["imports"]
            bindings.append({"module": name, "source_sha256": binding["source_sha256"],
                             "object_sha256": binding["object_sha256"]})
        assert len(bindings) == 264 and [x["module"] for x in bindings] == list(plan["modules"])[:264]
        hosted18_pairs, hosted18_summaries, hosted18_evidence = hosted18_helper.load_supplement(plan, utility, restorer.parse_json)
        assert set(hosted18_pairs) == hosted18_names
        assert set(hosted18_pairs).isdisjoint(set(pairs) | moving_names | latest_names | recent_names | hosted16_names | hosted17_names)
        assert list(hosted18_pairs) == list(plan["modules"])[264:]
        for name, pair in hosted18_pairs.items():
            binding = plan["modules"][name]
            for kind in ("source", "object"):
                data = pair[kind]
                assert digest(data) == binding[kind + "_sha256"]
                write_new(hosted18_root / binding[kind], data)
                if kind == "source":
                    write_new(output / "payload" / binding[kind], data)
            assert re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", pair["source"].decode(), re.M) == binding["imports"]
            bindings.append({"module": name, "source_sha256": binding["source_sha256"],
                             "object_sha256": binding["object_sha256"]})
        assert len(bindings) == 270 and [x["module"] for x in bindings] == list(plan["modules"])
        assert {p.relative_to(reuse_root).as_posix() for p in reuse_root.rglob("*") if p.is_file()} == {
            binding[kind] for name,binding in plan["modules"].items() if name not in moving_names | latest_names | recent_names | hosted16_names | hosted17_names | hosted18_names for kind in ("source","object")}
        assert {p.relative_to(moving_root).as_posix() for p in moving_root.rglob("*") if p.is_file()} == {
            plan["modules"][name][kind] for name in moving_names for kind in ("source","object")}
        assert {p.relative_to(latest_root).as_posix() for p in latest_root.rglob("*") if p.is_file()} == {
            plan["modules"][name][kind] for name in latest_names for kind in ("source","object")}
        assert {p.relative_to(recent_root).as_posix() for p in recent_root.rglob("*") if p.is_file()} == {
            plan["modules"][name][kind] for name in recent_names for kind in ("source","object")}
        assert {p.relative_to(hosted16_root).as_posix() for p in hosted16_root.rglob("*") if p.is_file()} == {
            plan["modules"][name][kind] for name in hosted16_names for kind in ("source","object")}
        assert {p.relative_to(hosted17_root).as_posix() for p in hosted17_root.rglob("*") if p.is_file()} == {
            plan["modules"][name][kind] for name in hosted17_names for kind in ("source","object")}
        assert {p.relative_to(hosted18_root).as_posix() for p in hosted18_root.rglob("*") if p.is_file()} == {
            plan["modules"][name][kind] for name in hosted18_names for kind in ("source","object")}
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
                  "paired_sources_objects": bindings, "exact_pair_count": 270,
                  "original_strict_prefix_count": 84, "native_strict_prefix_count": 43,
                  "width7_restored_pair_count": 3, "width7_prefix": width7_summaries,
                  "width7_supplement_sha256": width7_evidence["increment_sha256"],
                  "separately_completed_pair_count": 1, "audit_completion": completion_summaries,
                  "audit_completion_supplement_sha256": completion_evidence["increment_sha256"],
                  "historical_moving_pair_count": 1, "historical_moving": moving_summaries,
                  "historical_moving_supplement_sha256": moving_evidence["increment_sha256"],
                  "historical_moving_is_not_new_strict_verification": True,
                  "hosted14_pair_count": 3, "hosted14_prefix": latest_summaries,
                  "hosted14_supplement_sha256": latest_evidence["increment_sha256"],
                  "hosted15_pair_count": 6, "hosted15_prefix": recent_summaries,
                  "hosted15_supplement_sha256": recent_evidence["increment_sha256"],
                  "hosted16_pair_count": 1, "hosted16_prefix": hosted16_summaries,
                  "hosted16_supplement_sha256": hosted16_evidence["increment_sha256"],
                  "hosted17_pair_count": 6, "hosted17_prefix": hosted17_summaries,
                  "hosted17_supplement_sha256": hosted17_evidence["increment_sha256"],
                  "hosted18_pair_count": 6, "hosted18_prefix": hosted18_summaries,
                  "hosted18_supplement_sha256": hosted18_evidence["increment_sha256"],
                  "hosted18_full_increment_sha256": hosted18_evidence["full_increment_sha256"],
                  "ordinary_chain_attempts": [1,2,3,4,5,6,7,8,9,10,12],
                  "native13_pending_sources_objects_or_outputs_consumed": False,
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
              "hosted19_was_unlaunched": True, "original_native13_relaunched": False,
              "original_native13_completed_targets": [], "source_commit": os.environ["GITHUB_SHA"],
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
        assert hosted["audit_completion_helper_sha256"] == COMPLETION_HELPER
        assert hosted["historical_moving_helper_sha256"] == MOVING_HELPER
        assert hosted["hosted14_supplement_helper_sha256"] == HOSTED14_HELPER
        assert hosted["hosted15_supplement_helper_sha256"] == HOSTED15_HELPER
        assert hosted["hosted16_supplement_helper_sha256"] == HOSTED16_HELPER
        assert hosted["hosted16_predecessor_plan_sha256"] == HOSTED16_PLAN
        assert hosted["hosted17_supplement_helper_sha256"] == HOSTED17_HELPER
        assert hosted["hosted17_predecessor_plan_sha256"] == HOSTED17_PLAN
        assert hosted["hosted18_supplement_helper_sha256"] == HOSTED18_HELPER
        assert hosted["hosted18_predecessor_plan_sha256"] == HOSTED18_PLAN
        assert hosted["hosted15_predecessor_plan_sha256"] == RECENT_PLAN
        assert hosted["hosted14_predecessor_plan_sha256"] == PREDECESSOR_PLAN
        assert hosted["accepted_foundation_plan_sha256"] == FOUNDATION_PLAN
        assert hosted["accepted_input_pairs"] == 270 and hosted["new_target_count"] == 15
        assert hosted["new_endpoint_count"] == 43
        subprocess.run(["git", "merge-base", "--is-ancestor",
                        hosted["parent_commit"], os.environ["GITHUB_SHA"]], check=True)
        assert sha(ROOT / "collect.py") == hosted["collector_sha256"]
        assert sha(REPO / hosted["unchanged_utility_path"]) == US
        packet_bytes = fetch_blob(hosted["controls_packet"])
        write_new(out / "frozen-hosted19-controls.json", packet_bytes)
        packet = parse(packet_bytes)
        assert packet["accepted_input_pairs"] == 270
        assert packet["target_count"] == 15 and packet["endpoint_count"] == 43
        assert packet["compiler_invocations"] == packet["query_invocations"] == 0
        make_original_parent(Path("/workspace/scratch/2fda1e9ac317"))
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
        assert sha(CONTROLS / "audit_completion_supplement.py") == COMPLETION_HELPER
        assert sha(CONTROLS / "historical_moving_supplement.py") == MOVING_HELPER
        assert sha(CONTROLS / "hosted14_supplement.py") == HOSTED14_HELPER
        assert sha(CONTROLS / "hosted15_supplement.py") == HOSTED15_HELPER
        assert sha(CONTROLS / "hosted16_supplement.py") == HOSTED16_HELPER
        assert sha(CONTROLS / "hosted17_supplement.py") == HOSTED17_HELPER
        assert sha(CONTROLS / "hosted18_supplement.py") == HOSTED18_HELPER
        assert sha(CONTROLS / "prior_hosted16/native_plan.json") == HOSTED16_PLAN
        assert sha(CONTROLS / "prior_hosted17/native_plan.json") == HOSTED17_PLAN
        assert sha(CONTROLS / "prior_hosted18/native_plan.json") == HOSTED18_PLAN
        assert sha(CONTROLS / "source_snapshots/HOSTED15_PLAN.json") == RECENT_PLAN
        assert sha(CONTROLS / "source_snapshots/HOSTED14_PLAN.json") == PREDECESSOR_PLAN
        assert sha(CONTROLS / "source_snapshots/NATIVE13_ORIGINAL_PLAN.json") == FOUNDATION_PLAN
        plan = parse((CONTROLS / "native_plan.json").read_bytes())
        assert plan["target_order"] == hosted["target_order"]
        assert len(plan["modules"]) == 270 and len(plan["targets"]) == 15
        assert sum(len(x["endpoints"]) for x in plan["targets"].values()) == 43
        reference = parse((CONTROLS / "prior_hosted18/native_plan.json").read_bytes())
        for key in hosted["unchanged_foundation_fields"]:
            assert plan[key] == reference[key], key
        assert len(reference["modules"]) == 264
        assert list(reference["modules"]) == list(plan["modules"])[:264]
        assert all(plan["modules"][name] == binding for name,binding in reference["modules"].items())
        accepted_names = [x["module"] for x in plan["hosted18_accepted_prefix"]]
        assert accepted_names == reference["target_order"][:6] == list(plan["modules"])[264:]
        assert set(plan["targets"]) == set(reference["targets"]) - set(accepted_names)
        repaired = {x["module"]: x for x in hosted["pending_source_changes"]}
        assert len(repaired) == 1
        for name, binding in plan["targets"].items():
            original = reference["targets"][name]
            if name not in repaired:
                assert binding == original
            else:
                pin = repaired[name]
                for key in ("source", "object", "imports", "endpoints", "role", "control_source"):
                    assert binding[key] == original[key]
                assert original["source_sha256"] == pin["old_sha256"]
                assert binding["source_sha256"] == pin["new_sha256"]
                assert binding["source_review"] == pin["review"]
                assert sha(CONTROLS / binding["source_review"]["control_path"]) == pin["review"]["sha256"]
        assert "P196.NeutralNineCap.EightBulkNineThirteenTail" not in plan["targets"]
        assert plan["target_order"] == reference["target_order"][6:]
        assert plan["declared_output_path"] == hosted["declared_gate_output_path"]
        assert plan["controller_sha256"] == NATIVE_CONTROLLER
        assert plan["native_prefix_helper_sha256"] == NATIVE_HELPER
        assert plan["width7_supplement_helper_sha256"] == WIDTH7_HELPER
        assert len(hosted["increments"]) == len(plan["native_prefix_chain"]) == 11
        assert not PREFIX_DIR.exists() and not PREFIX_DIR.is_symlink()
        PREFIX_DIR.mkdir()
        for index, (binding, original) in enumerate(zip(hosted["increments"], plan["native_prefix_chain"]), 1):
            destination = Path(original["path"])
            expected = (PREFIX_DIR / ("strict_increment" + str(index).zfill(2) + ".json") if index <= 10 else
                        Path("/workspace/scratch/2fda1e9ac317/recovery_after_hosted10/native12_strict_increment.json"))
            assert destination == expected
            assert original["sha256"] == binding["sha256"] and original["blob"] == binding["blob"]
            write_new(destination, fetch_blob(binding))
        supplement_pin = hosted["width7_supplement"]
        supplement_path = PREFIX_DIR / "width7_domain_strict_increment.json"
        assert plan["width7_supplement"]["path"] == str(supplement_path)
        for key in ("blob", "sha256", "bytes"):
            assert plan["width7_supplement"][key] == supplement_pin[key]
        write_new(supplement_path, fetch_blob(supplement_pin))
        for field in ("audit_completion_supplement", "historical_moving_supplement", "hosted14_supplement", "hosted15_supplement", "hosted16_supplement", "hosted17_supplement", "hosted18_supplement"):
            original = plan[field]
            pin = hosted[field]
            for key in ("blob", "sha256", "bytes"):
                assert original[key] == pin[key]
            write_new(Path(original["path"]), fetch_blob(pin))
        assert plan["original_native13_incomplete"] == hosted["original_native13_incomplete"]
        original = hosted["original_native13_incomplete"]
        assert original["completed_targets"] == []
        assert original["observed_stage_exit_code"] is None and original["observed_overall_exit_code"] is None
        capture_raw = fetch_blob(original["raw_capture"])
        write_new(out / "original-native13-incomplete-capture.json", capture_raw)
        capture = parse(capture_raw)
        assert capture["schema"] == "p196.native13.incomplete.exact-file-capture.v1"
        assert capture["status"] == "INCOMPLETE_UNOBSERVED_NO_TERMINAL_STAGE_RECEIPT"
        assert capture["read_only"] is True and capture["verification_invocations"] == 0
        assert len(capture["files"]) == 9
        assert set(capture["files"]) == set(hosted["original_native13_capture_files"])
        decoded_original = {}
        original_root = PurePosixPath("/workspace/scratch/2fda1e9ac317/recovery_after_hosted10")
        for name, binding in capture["files"].items():
            expected = hosted["original_native13_capture_files"][name]
            assert binding["encoding"] == "zlib-base64"
            data = zlib.decompress(base64.b64decode(binding["body"], validate=True))
            assert len(data) == binding["bytes"] == expected["bytes"]
            assert digest(data) == binding["sha256"] == expected["sha256"]
            relative = safe_relative(PurePosixPath(name).relative_to(original_root).as_posix())
            decoded_original[relative.as_posix()] = data
            write_new(out / "original-native13-incomplete" / relative, data)
        original_master_raw = decoded_original["native13_attempt01/strict-object-verification.json"]
        assert digest(original_master_raw) == original["master_sha256"]
        original_master = parse(original_master_raw)
        assert original_master["status"] == "pending_symbolic_strict_gate_running"
        assert original_master["completed_targets"] == [] and original_master["actions"] == []
        assert "native13_attempt01/strict-build-0.json" not in decoded_original
        assert digest(decoded_original["native13_attempt01/native_plan.json"]) == FOUNDATION_PLAN
        for key in ("primary", "secondary"):
            evidence = fetch_blob(original[key])
            assert original["master_sha256"] in evidence.decode()
            write_new(out / ("original-native13-" + key + "-binding.json"), evidence)
        assert plan["prior_hosted13"] == hosted["prior_hosted13"]
        assert plan["prior_hosted13"]["status"] == "FAILED_ZERO_COMPLETED"
        prior_master = parse((CONTROLS / "prior_hosted13/strict-object-verification.json").read_bytes())
        assert prior_master["status"] == "failed" and prior_master["completed_targets"] == []
        assert sha(CONTROLS / "prior_hosted13/strict-build-0.log") == plan["prior_hosted13"]["log_sha256"]
        assert packet["closing05_unrecovered_objects_absent"] is True
        assert parse((CONTROLS / "source_snapshots/HOSTED15_PLAN.json").read_bytes())["scope"]["no_interrupted_closing05_output_consumed"] is True
        assert plan["prior_hosted14"] == hosted["prior_hosted14"]
        prior14 = parse((CONTROLS / "prior_hosted14/strict-object-verification.json").read_bytes())
        assert prior14["status"] == "failed"
        assert prior14["completed_targets"] == [x["module"] for x in plan["hosted14_accepted_prefix"]]
        assert sha(CONTROLS / "prior_hosted14/strict-build-3.log") == plan["prior_hosted14"]["log_sha256"]
        assert plan["prior_hosted15"] == hosted["prior_hosted15"]
        prior15 = parse((CONTROLS / "prior_hosted15/strict-object-verification.json").read_bytes())
        assert prior15["status"] == "failed" and prior15["completed_targets"] == [x["module"] for x in plan["hosted15_accepted_prefix"]]
        assert sha(CONTROLS / "prior_hosted15/strict-build-6.log") == plan["prior_hosted15"]["failed_log_sha256"]
        assert plan["prior_hosted16"] == hosted["prior_hosted16"]
        prior16 = parse((CONTROLS / "prior_hosted16/strict-object-verification.json").read_bytes())
        assert prior16["status"] == "failed" and prior16["completed_targets"] == [x["module"] for x in plan["hosted16_accepted_prefix"]]
        assert sha(CONTROLS / "prior_hosted16/strict-build-1.log") == plan["prior_hosted16"]["failed_log_sha256"]
        assert plan["prior_hosted17"] == hosted["prior_hosted17"]
        prior17 = parse((CONTROLS / "prior_hosted17/strict-object-verification.json").read_bytes())
        assert prior17["status"] == "failed" and prior17["completed_targets"] == [x["module"] for x in plan["hosted17_accepted_prefix"]]
        assert sha(CONTROLS / "prior_hosted17/strict-build-6.log") == plan["prior_hosted17"]["failed_log_sha256"]
        assert plan["prior_hosted18"] == hosted["prior_hosted18"]
        prior18 = parse((CONTROLS / "prior_hosted18/strict-object-verification.json").read_bytes())
        assert prior18["status"] == "failed" and prior18["completed_targets"] == accepted_names
        assert sha(CONTROLS / "prior_hosted18/strict-build-6.log") == plan["prior_hosted18"]["failed_log_sha256"]
        assert plan["prior_hosted18"]["original_report_commit_created"] is False
        assert plan["prior_hosted18"]["original_git_push_rejected_size_limit"] is True
        review_raw = fetch_blob(hosted["native_controls_review"])
        write_new(out / "native-controls-independent-review.json", review_raw)
        assert all(x in review_raw.decode() for x in (NATIVE_CONTROLLER, NATIVE_HELPER, NATIVE_PLAN, WIDTH7_HELPER))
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
        utility = import_pinned("hosted19_unchanged_utility", CONTROLS / "utility.py", US)
        restorer = import_pinned("hosted19_exact_restorer", CONTROLS / "restore84.py",
                                 plan["restorer_sha256"])
        helper = import_pinned("hosted19_exact_native_prefix", CONTROLS / "native_prefix_evidence.py",
                               NATIVE_HELPER)
        width7_helper = import_pinned("hosted19_width7_supplement", CONTROLS / "width7_supplement.py", WIDTH7_HELPER)
        completion_helper = import_pinned("hosted19_audit_completion", CONTROLS / "audit_completion_supplement.py", COMPLETION_HELPER)
        moving_helper = import_pinned("hosted19_historical_moving", CONTROLS / "historical_moving_supplement.py", MOVING_HELPER)
        latest_helper = import_pinned("hosted19_previous_three_pairs", CONTROLS / "hosted14_supplement.py", HOSTED14_HELPER)
        recent_helper = import_pinned("hosted19_previous_six_pairs", CONTROLS / "hosted15_supplement.py", HOSTED15_HELPER)
        hosted16_helper = import_pinned("hosted19_previous_one_pair", CONTROLS / "hosted16_supplement.py", HOSTED16_HELPER)
        hosted17_helper = import_pinned("hosted19_previous_six_latest_pairs", CONTROLS / "hosted17_supplement.py", HOSTED17_HELPER)
        hosted18_helper = import_pinned("hosted19_compact18_six_pairs", CONTROLS / "hosted18_supplement.py", HOSTED18_HELPER)
        original_preflight = out / "preflight"
        original_preflight.mkdir()
        accepted = validate_accepted_pairs(plan, original_preflight, utility, restorer, helper, width7_helper, completion_helper, moving_helper, latest_helper, recent_helper, hosted16_helper, hosted17_helper, hosted18_helper)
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
        checker_root_alias = INSTALLED / "lean4checker"
        checker_root_alias.symlink_to(checker_root, target_is_directory=True)
        checker_alias = checker_root_alias / ".lake/build/bin/lean4checker"
        assert plan["compiler_path"] == str(compiler_root_alias / "bin/lean")
        assert plan["checker_path"] == str(checker_alias)
        assert sha(plan["compiler_path"]) == CS and sha(plan["checker_path"]) == KS
        gate_output = Path(plan["declared_output_path"])
        assert gate_output == Path(hosted["declared_gate_output_path"])
        assert gate_output.parent.is_dir()
        assert not gate_output.exists() and not gate_output.is_symlink()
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
        write_new(out / "hosted19-invocation.json", (json.dumps(record, indent=2) + "\n").encode())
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
        assert sha(CONTROLS / "audit_completion_supplement.py") == COMPLETION_HELPER
        assert sha(CONTROLS / "historical_moving_supplement.py") == MOVING_HELPER
        assert sha(CONTROLS / "hosted14_supplement.py") == HOSTED14_HELPER
        assert sha(CONTROLS / "hosted15_supplement.py") == HOSTED15_HELPER
        assert sha(CONTROLS / "hosted16_supplement.py") == HOSTED16_HELPER
        assert sha(CONTROLS / "hosted17_supplement.py") == HOSTED17_HELPER
        assert sha(CONTROLS / "hosted18_supplement.py") == HOSTED18_HELPER
        assert sha(CONTROLS / "prior_hosted16/native_plan.json") == HOSTED16_PLAN
        assert sha(CONTROLS / "prior_hosted17/native_plan.json") == HOSTED17_PLAN
        assert sha(CONTROLS / "prior_hosted18/native_plan.json") == HOSTED18_PLAN
        assert sha(CONTROLS / "source_snapshots/HOSTED15_PLAN.json") == RECENT_PLAN
        assert sha(CONTROLS / "source_snapshots/HOSTED14_PLAN.json") == PREDECESSOR_PLAN
        assert sha(CONTROLS / "source_snapshots/NATIVE13_ORIGINAL_PLAN.json") == FOUNDATION_PLAN
        if record["status"] != "passed":
            raise RuntimeError("The single native gate did not pass; preserve its exact completed prefix and diagnostics")
    except BaseException as error:
        record.update(status="failed", error=repr(error), traceback=traceback.format_exc())
        raise
    finally:
        atomic(receipt, record)

if __name__ == "__main__":
    main()
