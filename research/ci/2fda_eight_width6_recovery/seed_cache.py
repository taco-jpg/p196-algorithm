#!/usr/bin/env python3
"""Restore 83 accepted objects from actual run 51593794139 without any compiler.

The three reused bundles stay byte-identical. Eighty cache wrappers are reconstructed
by the original gate's transformation of successful receipts. Failed and blocked
targets are excluded. Validate all evidence before writing any cache bundle.
"""
from pathlib import Path, PurePosixPath
import hashlib
import importlib.util
import json
import os
import re
import stat
import sys
import tempfile
import time
import zipfile

BRANCH = "research/2fda-eight-width6-recovery"
PLAN_PATH = "research/ci/2fda_eight_width6_recovery/source_pins.json"
CACHE_PATH = "lean/.lake/2fda-eight-width6-recovery-cache"
CS = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
KS = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
KC = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
BP = "71bc134d455e91cf9077a48503d01c9d176a8b69fbc52407f981bdb9502ea064"
BZ = "50e7544f928e9f3213806897c73702b6a66afb7cb9d87690c86866a4c40287cc"
US = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
SEED = {
    "run_id": 51593794139,
    "artifact_id": 17771633283,
    "bytes": 30474931,
    "sha256": "6029b34b241d7ddbf46491f384079ff0d0326cff159be1d84d9e35cbb2c52d62",
    "source_commit": "c65c2853dd3694b168ed1cbda3f9b198638c1ab5",
    "source_plan_sha256": "6366bf84e5e02414a095f41cf639c1d5e714a981a24d9653af1da0d277354a36",
    "master_sha256": "382430ac0846172c02e9d2fc39b512c32c386e4f4a2ad25df734fa700f0870e4",
    "artifact_manifest_sha256": "5131dd851716e0ceb3f259b186beabad8e883c4b1c760dc117a70c6af312f824",
}
EXPECTED_FILES = {"source.lean", "object.olean", "receipt.json",
                  "build.log", "replay.log", "audit.log"}
STAGES = (("build", "build.log"), ("replay", "replay.log"),
          ("endpoint_audit", "audit.log"))
FLAGS = ("source_unchanged", "object_unchanged", "object_unchanged_after_replay",
         "strict_object_and_replayed_object_identical")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for chunk in iter(lambda: stream.read(1048576), b""):
            h.update(chunk)
    return h.hexdigest()


def json_bytes(value):
    return (json.dumps(value, indent=2) + "\n").encode("utf-8")


def no_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        assert key not in result, ("Duplicate JSON key", key)
        result[key] = value
    return result


def parse_json(data):
    return json.loads(data, object_pairs_hook=no_duplicate_keys)


def safe_relative(name):
    p = PurePosixPath(name)
    assert name and "\\" not in name and not p.is_absolute()
    assert ".." not in p.parts and p.as_posix() == name
    return p


def local_file(root, name):
    rel = safe_relative(name)
    path = root.joinpath(*rel.parts)
    assert path.is_file() and path.resolve().is_relative_to(root)
    return path


def cache_identity(name, binding, plan):
    return {"schema": 2, "module": name,
            "source": binding["source"], "object": binding["object"],
            "imports": binding["imports"], "source_sha256": binding["source_sha256"],
            "endpoints": binding["endpoints"], "base_pins_sha256": BP,
            "base_zip_sha256": BZ, "utility_sha256": plan["utility_sha256"]}


class VerifiedArtifact:
    def __init__(self, path):
        self.path = Path(path)
        assert self.path.stat().st_size == SEED["bytes"]
        assert file_sha(self.path) == SEED["sha256"], "Artifact digest mismatch"
        self.archive = zipfile.ZipFile(self.path)
        info = self.archive.infolist()
        names = [item.filename for item in info]
        assert len(names) == len(set(names)), "Duplicate ZIP member"
        regular = set()
        for item in info:
            name = item.filename.rstrip("/") if item.is_dir() else item.filename
            safe_relative(name)
            mode = item.external_attr >> 16
            assert not stat.S_ISLNK(mode), ("ZIP symlink", item.filename)
            assert not item.flag_bits & 1, ("Encrypted ZIP member", item.filename)
            if item.is_dir():
                assert mode == 0 or stat.S_ISDIR(mode)
            else:
                assert mode == 0 or stat.S_ISREG(mode)
                regular.add(item.filename)
        candidates = [n for n in regular
                      if n == "artifact_files.json" or n.endswith("/artifact_files.json")]
        assert len(candidates) == 1, ("Ambiguous artifact manifest", candidates)
        self.manifest_member = candidates[0]
        self.prefix = self.manifest_member[:-len("artifact_files.json")]
        manifest_bytes = self.archive.read(self.manifest_member)
        assert digest(manifest_bytes) == SEED["artifact_manifest_sha256"]
        self.manifest = parse_json(manifest_bytes)
        expected_members = {self.prefix + "artifact_files.json"}
        for relative, wanted in self.manifest.items():
            safe_relative(relative)
            assert re.fullmatch(r"[0-9a-f]{64}", wanted)
            member = self.prefix + relative
            assert member in regular, ("Missing artifact member", relative)
            expected_members.add(member)
            h = hashlib.sha256()
            with self.archive.open(member) as stream:
                for chunk in iter(lambda: stream.read(1048576), b""):
                    h.update(chunk)
            assert h.hexdigest() == wanted, ("Artifact member digest", relative)
        actual_members = {n for n in regular if n.startswith(self.prefix)}
        assert actual_members == expected_members, "Unmanifested payload member"
        self.member_count = len(self.manifest)

    def read(self, relative):
        assert relative in self.manifest
        data = self.archive.read(self.prefix + relative)
        assert digest(data) == self.manifest[relative]
        return data

    def close(self):
        self.archive.close()


def validate_bundle(name, binding, plan, previous, data, util):
    assert set(data) == EXPECTED_FILES
    r = parse_json(data["receipt.json"])
    assert r["status"] == "passed" and r["stage"] == "complete"
    assert r["module"] == name and r["endpoints"] == binding["endpoints"]
    assert all(r.get(flag) is True for flag in FLAGS)
    assert r["source_sha256"] == binding["source_sha256"] == digest(data["source.lean"])
    assert len(data["object.olean"]) > 0
    assert r["object_sha256"] == digest(data["object.olean"])
    assert r["source"].endswith("/" + binding["source"])
    assert r["object"].endswith("/" + binding["object"])
    assert r["recovery_compiler_sha256"] == CS and r["recovery_checker_sha256"] == KS
    assert r["recovery_previous_objects"] == previous
    assert r["recovery_cache_identity"] == cache_identity(name, binding, plan)
    assert re.fullmatch(r"[0-9a-f]{40}", r["recovery_source_commit"])
    actual_imports = re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$",
                               data["source.lean"].decode("utf-8"), re.M)
    assert actual_imports == binding["imports"]
    for key, filename in STAGES:
        action = r[key]
        assert action["status"] == "passed" and action["exit_code"] == 0
        assert action["wall_timeout"] is False
        assert action["cpu_limit_seconds"] == 1200
        assert action["wall_limit_seconds"] == 1210
        assert action["address_space_limit_bytes"] == 8 * 1024**3
        assert action["LEAN_NUM_THREADS"] == "1" and len(action["cpu_affinity"]) == 1
        assert digest(data[filename]) == action["log_sha256"]
    assert r["build"]["command"][1:] == [
        "-j1", "-DwarningAsError=true", "-o", r["object"], r["source"]]
    assert PurePosixPath(r["build"]["command"][0]).name == "lean"
    assert len(r["replay"]["command"]) == 2
    assert PurePosixPath(r["replay"]["command"][0]).name == "lean4checker"
    assert r["replay"]["command"][1] == name
    assert r["endpoint_audit"]["command"][1:3] == ["-j1", "-DwarningAsError=true"]
    assert len(r["endpoint_audit"]["command"]) == 4
    assert PurePosixPath(r["endpoint_audit"]["command"][0]).name == "lean"
    build_axioms = util.audit_axioms(data["build.log"].decode("utf-8"), binding["endpoints"])
    audit_axioms = util.audit_axioms(data["audit.log"].decode("utf-8"), binding["endpoints"])
    assert build_axioms == audit_axioms == r["build_axioms"] == r["axioms"]
    audit_source = ("import " + name + "\n" +
                    "".join("#print axioms " + e + "\n" for e in binding["endpoints"]))
    assert digest(audit_source.encode("utf-8")) == r["audit_source_sha256"]
    return r


def prepare_bundles(artifact, plan, root, util):
    master_bytes = artifact.read("strict-object-verification.json")
    old_plan_bytes = artifact.read("source_pins.json")
    assert digest(master_bytes) == SEED["master_sha256"]
    assert digest(old_plan_bytes) == SEED["source_plan_sha256"]
    master = parse_json(master_bytes)
    old = parse_json(old_plan_bytes)
    assert master["source_commit"] == SEED["source_commit"]
    assert master["source_plan_sha256"] == SEED["source_plan_sha256"]
    assert master["status"] == "failed"  # The later failed leaf is not accepted.
    assert master["compiler_sha256"] == CS and master["checker_sha256"] == KS
    assert master["checker_commit"] == KC
    assert master["base_pins_sha256"] == BP and master["base_zip_sha256"] == BZ
    assert old["utility_sha256"] == plan["utility_sha256"] == US
    assert old["base_pins_sha256"] == plan["base_pins_sha256"] == BP
    assert digest(artifact.read("base-pins.json")) == BP
    cached_names = list(master["cached_verified_modules"])
    completed = master["completed_targets"]
    assert len(cached_names) == 3 and len(completed) == 80
    accepted = cached_names + completed
    assert len(set(accepted)) == 83
    assert accepted == old["order"][:83] == plan["order"][:83]
    assert master["cache_completed_modules"] == completed
    assert not master.get("cache_persistence_errors")
    required = plan["required_verified_prefix"]
    assert len(required) == 83
    assert all(set(x) == {"module", "source_sha256", "object_sha256"} for x in required)
    assert [x["module"] for x in required] == accepted
    previous, generated, bundles = {}, {}, []
    for index, name in enumerate(accepted):
        binding, old_binding = plan["modules"][name], old["modules"][name]
        assert cache_identity(name, binding, plan) == cache_identity(name, old_binding, old)
        rel = name.replace(".", "/")
        assert binding["source"] == "sources/" + rel + ".lean"
        assert binding["object"] == "lib/" + rel + ".olean"
        assert file_sha(local_file(root, binding["public_source_path"])) == binding["source_sha256"]
        if index < 3:
            prefix = "reused/" + name.replace(".", "_") + "/"
            files_bytes = artifact.read(prefix + "files.json")
            files = parse_json(files_bytes)
            assert set(files) == EXPECTED_FILES
            data = {filename: artifact.read(prefix + filename) for filename in files}
            assert all(digest(data[filename]) == wanted for filename, wanted in files.items())
            r = parse_json(data["receipt.json"])
            assert r == master["cached_verified_modules"][name]
            origin = {"kind": "byte_exact_reused_bundle", "member": prefix,
                      "receipt_sha256": digest(data["receipt.json"])}
        else:
            target_index = index - 3
            target_member = "target-" + str(target_index) + ".json"
            target_bytes = artifact.read(target_member)
            original = parse_json(target_bytes)
            assert original == master["targets"][name]
            assert original["completed_predecessors"] == completed[:target_index]
            assert original["predecessor_objects"] == generated
            r = dict(original, recovery_compiler_sha256=CS, recovery_checker_sha256=KS,
                     recovery_previous_objects=dict(previous),
                     recovery_source_commit=SEED["source_commit"],
                     recovery_cache_identity=cache_identity(name, binding, plan))
            data = {"source.lean": artifact.read("payload/" + binding["source"]),
                    "object.olean": artifact.read("payload/" + binding["object"])}
            action_names = ("strict-build-", "official-same-object-replay-",
                            "audit-imported-endpoints-")
            for (key, filename), action_prefix in zip(STAGES, action_names):
                action = original[key]
                expected_name = action_prefix + str(target_index)
                assert action["name"] == expected_name
                assert PurePosixPath(action["log"]).name == expected_name + ".log"
                assert parse_json(artifact.read(expected_name + ".json")) == action
                data[filename] = artifact.read(expected_name + ".log")
            audit_bytes = artifact.read("AuditTarget" + str(target_index) + ".lean")
            assert digest(audit_bytes) == original["audit_source_sha256"]
            data["receipt.json"] = json_bytes(r)
            files_bytes = json_bytes({filename: digest(body) for filename, body in data.items()})
            generated[name] = original["object_sha256"]
            origin = {"kind": "existing_gate_wrapper_reconstructed_from_successful_target",
                      "member": target_member, "target_receipt_sha256": digest(target_bytes),
                      "receipt_sha256": digest(data["receipt.json"])}
        assert digest(artifact.read("payload/" + binding["source"])) == digest(data["source.lean"])
        assert digest(artifact.read("payload/" + binding["object"])) == digest(data["object.olean"])
        checked = validate_bundle(name, binding, plan, previous, data, util)
        expected = {"module": name, "source_sha256": binding["source_sha256"],
                    "object_sha256": checked["object_sha256"]}
        assert required[index] == expected, ("Required prefix mismatch", index, name)
        previous[name] = checked["object_sha256"]
        bundles.append({"binding": expected, "data": data, "files": files_bytes, "origin": origin})
    assert list(previous) == accepted
    return bundles


def safe_cache_root(root):
    current = root
    for part in PurePosixPath(CACHE_PATH).parts:
        current = current / part
        assert not current.is_symlink(), ("Symlink in cache path", current)
        if current.exists():
            assert current.is_dir()
    current.mkdir(parents=True, exist_ok=True)
    return current


def install_bundles(root, bundles):
    cache, installed = safe_cache_root(root), []
    for bundle in bundles:
        binding = bundle["binding"]
        parent = cache / binding["module"].replace(".", "_")
        assert not parent.is_symlink()
        parent.mkdir(exist_ok=True)
        target = parent / binding["source_sha256"]
        assert not target.is_symlink()
        wanted = dict(bundle["data"], **{"files.json": bundle["files"]})
        identical = target.is_dir() and {p.name for p in target.iterdir()} == set(wanted)
        if identical:
            identical = all((target / name).is_file() and not (target / name).is_symlink()
                            and (target / name).read_bytes() == data
                            for name, data in wanted.items())
        preserved = None
        if not identical:
            temporary = Path(tempfile.mkdtemp(prefix=target.name + ".restore83-", dir=parent))
            for name, data in wanted.items():
                (temporary / name).write_bytes(data)
            assert all((temporary / name).read_bytes() == data for name, data in wanted.items())
            if target.exists():
                preserved = parent / (target.name + ".superseded-restore83-" + str(time.time_ns()))
                assert not preserved.exists()
                target.rename(preserved)
            temporary.rename(target)
        assert all((target / name).read_bytes() == data for name, data in wanted.items())
        installed.append(dict(binding, disposition="already_identical" if identical else "restored",
                              preserved_previous=None if preserved is None else str(preserved),
                              evidence=bundle["origin"]))
    return installed


def main():
    if not __debug__:
        raise RuntimeError("Assertions must remain enabled")
    assert len(sys.argv) == 2, "Usage: seed_cache.py EXACT_ACTIONS_ARTIFACT.zip"
    root = Path.cwd().resolve()
    plan_file = local_file(root, PLAN_PATH)
    assert file_sha(plan_file) == os.environ["PINS_SHA256"]
    plan = parse_json(plan_file.read_bytes())
    assert plan["branch"] == os.environ["GITHUB_REF_NAME"] == BRANCH
    assert file_sha(Path(__file__)) == plan["seed_script_sha256"]
    assert all(plan["seed_artifact"].get(key) == value for key, value in SEED.items())
    assert plan["utility_sha256"] == US and plan["base_pins_sha256"] == BP
    util_path = local_file(root, plan["utility_path"])
    assert file_sha(util_path) == US
    assert file_sha(local_file(root, plan["base_pins_path"])) == BP
    spec = importlib.util.spec_from_file_location("verified_seed_audit_utility", util_path)
    util = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(util)  # Definitions only; its main guard remains false.
    artifact = VerifiedArtifact(sys.argv[1])
    try:
        bundles = prepare_bundles(artifact, plan, root, util)
        assert file_sha(plan_file) == os.environ["PINS_SHA256"]
        assert file_sha(util_path) == US
        assert file_sha(Path(__file__)) == plan["seed_script_sha256"]
        assert file_sha(artifact.path) == SEED["sha256"]
        restored = install_bundles(root, bundles)
        print(json.dumps({"status": "passed", "artifact": SEED,
                          "verified_manifest_members": artifact.member_count,
                          "required_prefix_count": 83, "preserved_reused_count": 3,
                          "reconstructed_completed_count": 80, "restored": restored,
                          "compiler_invocations": 0, "checker_invocations": 0,
                          "mathematical_queries": 0}), flush=True)
    finally:
        artifact.close()


if __name__ == "__main__":
    main()
