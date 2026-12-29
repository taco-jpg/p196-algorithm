#!/usr/bin/env python3
"""Exact native results after the fixed Scalar Moving compatible622 evidence forest; all original proof validation is retained."""
from pathlib import Path, PurePosixPath
import argparse, hashlib, importlib.util, json, os, re, resource, shutil, stat, subprocess, sys, tempfile, traceback, zipfile
sys.dont_write_bytecode = True
UTILITY_SHA = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
IDENTITY_KEYS = ("source", "source_sha256", "object", "object_sha256", "imports")

def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            h.update(block)
    return h.hexdigest()

def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate JSON key: " + key)
        result[key] = value
    return result

def reject_constant(value):
    raise ValueError("Nonfinite JSON constant: " + value)

def parse(raw):
    return json.loads(raw, object_pairs_hook=unique_object, parse_constant=reject_constant)

def read_json(path):
    return parse(Path(path).read_bytes())

def atomic(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2) + "\n")
    temporary.replace(path)

def relative(name):
    assert isinstance(name, str) and name and "\\" not in name and "\x00" not in name
    path = PurePosixPath(name)
    assert not path.is_absolute() and not any(x in ("", ".", "..") for x in name.split("/"))
    assert path.as_posix() == name
    return path

def file_at(root, name):
    return Path(root).joinpath(*relative(name).parts)

def imports(path):
    return re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", Path(path).read_text(), re.M)

def utility(repo, plan):
    path = file_at(repo, plan["utility_path"])
    assert sha(path) == plan["utility_sha256"] == UTILITY_SHA
    spec = importlib.util.spec_from_file_location("accepted_strict_gate_utility", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

LEGACY_SHA = "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95"

def legacy(repo, plan):
    path = file_at(repo, plan["legacy_intake_path"])
    assert sha(path) == plan["legacy_intake_sha256"] == LEGACY_SHA
    spec = importlib.util.spec_from_file_location("accepted127_unchanged_intake", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

AFTER144_INTAKE_SHA = "002cb039e69adae87027a6e012b4d7d77879706c6a58a2e4caa397332e9d6579"
BATCH_GATE_SHA = "6501a48bce76eb3fbed0ddbd9e1423136e7b5e28131287cabbf3c65d4acb99bb"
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
MAX_CHAIN_DEPTH = 64

ORIGINAL_PARTITIONED_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_depth4_partition_v2.py"
ORIGINAL_PARTITIONED_INTAKE_SHA = "ded8884e6c73219c715f4fd0203c4ef704f69279fe76c17ae2c4673ff852c556"
SIBLING_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_scalar_moving_compatible622_v1.py"
SIBLING_INTAKE_SHA = "c01c7b39ebd8a20db380bd589750236aef81a656a17be4a0e674acf6f934c231"
SIBLING_PROFILE_SHA = "04ce96cb2051d03689327002e08f0d8a4ec06abff50e46ffc80f6f6bfcfb9cfb"
SIBLING_STATUS = "EXACT_FIXED_SCALAR_MOVING622_BINDINGS_RESTORED_NO_PROOF_EXECUTION"
SELF_PATH = "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py"
RECEIPT_SCHEMA = "e8-native-after-scalar-moving622-receipt-v1"
HISTORICAL_AFTER622_FILENAME = "intake_after_scalar_moving622_c458_history.py"
HISTORICAL_AFTER622_SHA = "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26"
HISTORICAL_AFTER622_BYTES = 78898
HISTORICAL_PARENT_PROFILES = {
    "d117852bbe3a04b178cf69273eae84112d240b1e55a0c0700e89e0121c504f09": {
        "profile": "ACTUAL_CROPCLOCK623",
        "source_plan_bytes": 3671,
        "intake_receipt_sha256": "2823da5ca10d4a1da4fe42231075fb9f7a9dbcc71bac1d8d304e574ad01b1d42",
        "intake_receipt_bytes": 588971,
        "modules_sha256": "958c4bfcbd68c07cd7e36d3763b223c1e58974cb8aed024b217efdec01f4f07c",
        "modules_bytes": 1815228,
        "pairs": 623,
        "accepted_target_count": 1,
    },
    "c9785612d80ef3d79a7870ee2203a186a32989ab493089bb5c0fbcbf1e2c405b": {
        "profile": "ACTUAL_NATIVE9_DERIVED625",
        "source_plan_bytes": 4509,
        "intake_receipt_sha256": "9f12640b7c5c30ef17fae1bc04b510996a74821f8c1e27b54a39221620eea9b3",
        "intake_receipt_bytes": 594938,
        "modules_sha256": "68150b4ffec4dc88801d12bec4c9ceacdac337f396634e3dbe6f9961b20b36c3",
        "modules_bytes": 1821505,
        "pairs": 625,
        "accepted_target_count": 3,
    },
    "35c965c18c1c9bbbfe993221c5de44beca1bd9db8a8838fc141e00c816c276be": {
        "profile": "ACTUAL_TAIL623",
        "source_plan_bytes": 3689,
        "intake_receipt_sha256": "e9dd9322b6f6e3d91fb9264990acf759ac60b1c4825bd5f5fbdeb729dc09be45",
        "intake_receipt_bytes": 628355,
        "modules_sha256": "030ddec0a56d7154b979f62b1cfa97671abdb0cb9d34994c1ea1405bc2204a93",
        "modules_bytes": 1815131,
        "pairs": 623,
        "accepted_target_count": 1
    },
}
PRIOR_REUSE_AFTER622_SHA = "e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858"
PRIOR_REUSE_AFTER622_FILENAME = "intake_after_scalar_moving622_c6b42d5_history.py"
PRIOR_REUSE_AFTER622_BYTES = 90387
CARRY624_PARENT_PLAN_SHA = "17a50f90bc7066398aee6a5919c0117e07ce1c0e48a2d14861b59791ae6d9bff"
CARRY624_PARENT_PROFILE = {
    "profile": "EXACT_ADMITTED_CARRY_ON_TAIL624",
    "source_plan_bytes": 3687,
    "intake_receipt_sha256": "d8b8f146574637721f2249aa6f7a0428226a1cef56327881d6526c6aba8c0348",
    "intake_receipt_bytes": 588476,
    "modules_sha256": "798c4f16c5d4ec6457413d7e0146dd2dc5c8ab243c1dab2bb1905f08f3d3b713",
    "modules_bytes": 1819133,
    "pairs": 624,
    "accepted_target_count": 1,
    "reused_existing_pair_count": 623,
    "serial_native_edges": 2,
    "maximum_effective_ancestry_depth": 18,
}
PRIOR_SIXTH625_AFTER622_SHA = "20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8"
PRIOR_SIXTH625_AFTER622_FILENAME = "intake_after_scalar_moving622_279f_history.py"
PRIOR_SIXTH625_AFTER622_BYTES = 95776
SIXTH625_PARENT_PLAN_SHA = "e25390cad5ff47af8b103e1b6cec7c4fe2ba94a7d286b717cbb79bb64e910bdc"
SIXTH625_PARENT_PROFILE = {
    "profile": "EXACT_ADMITTED_SIXTH_ON_CARRY625",
    "source_plan_bytes": 3656,
    "intake_receipt_sha256": "288f8466f079aab4f812508a0804dec2bfac6c77c40d80a699c38e7ebfc769ff",
    "intake_receipt_bytes": 574120,
    "modules_sha256": "82a575fce824a7e407d4755fc7e6094c60a23025587d47bbabc252ee80e86d6f",
    "modules_bytes": 1822019,
    "pairs": 625,
    "accepted_target_count": 1,
    "reused_existing_pair_count": 624,
    "serial_native_edges": 3,
    "maximum_effective_ancestry_depth": 19
}
FOREST = {
    "kind": "FIXED_COMPATIBLE620_SCALAR618_EVIDENCE_FOREST",
    "base_forest": {
        "kind": "FIXED_EVEN_LOCAL_MASS_BOUNDARY_CHARGE_EVIDENCE_FOREST",
        "base_forest": {
            "composition_layers": 1,
            "kind": "FIXED_TWO_SIBLING_NATIVE_EVIDENCE_FOREST",
            "maximum_effective_ancestry_depth": 14,
            "maximum_original_chain_length": 13,
            "original_chain_lengths": {
                "even": 13,
                "local": 13
            }
        },
        "base_effective_ancestry_depth": 14,
        "original_chain_lengths": {
            "mass": 14,
            "boundary": 14,
            "charge": 14
        },
        "maximum_input_ancestry_depth": 14,
        "composition_layers": 1,
        "maximum_effective_ancestry_depth": 15
    },
    "base_effective_ancestry_depth": 15,
    "original_chain_lengths": {
        "scalar": 14
    },
    "maximum_input_ancestry_depth": 15,
    "composition_layers": 1,
    "maximum_effective_ancestry_depth": 16
}

HOSTED_RECURSIVE_INTAKE_SHA = "b42ccff9cbb2b3fc2463314415a07d2138947e0c499bfa3d3e12c6772931277e"
NATIVE_GATE_SHA = '12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664'
NATIVE_BASE_COMMIT = "d788998ed6ac44d7ec5c3549ab48990e47ec417d"
NATIVE_SCHEMA = 'e8-native-depth4-partitioned-literal-gate-v1'
CHECKER_TREE = "2153faeae5e2e0fd2a8bc04bde47f0c81174dc20"
HOSTED_LIMITS = {
    "cpu_affinity_count": 1, "threads": 1, "address_space_bytes": 8 * 1024**3,
    "proof_action_cpu_seconds": 1200, "proof_action_wall_seconds": 1210,
    "workflow_attempt_must_equal": 1,
}
NATIVE_LIMITS = {
    "cpu_affinity_count": 1, "threads": 1, "address_space_bytes": 8 * 1024**3,
    "proof_action_cpu_seconds": 1200, "proof_action_wall_seconds": 1210,
    "native_attempt_is_fresh": True,
}
INTAKE_STATUS = 'EXACT_AFTER_FIXED_SCALAR_MOVING622_NATIVE_RESULTS_RESTORED_NO_PROOF_EXECUTION'
ORIGINAL_NATIVE_INTAKE_SHA = 'b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d'
ORIGINAL_NATIVE_INTAKE_PATH = 'research/ci/e8_prefix_certificate_recovery/intake_native_targets.py'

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


def batch_mode(artifact):
    mode = artifact.get("execution_mode", "hosted")
    assert mode in ("hosted", "native")
    return mode

def git_blob_digest(path):
    path = Path(path)
    digest = hashlib.sha1()
    digest.update(b"blob " + str(path.stat().st_size).encode("ascii") + b"\0")
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            digest.update(block)
    return digest.hexdigest()

def native_source_verify(directory, evidence, old_plan, master, artifact):
    """Real Git object validation in a fresh isolated bare repository; never run archived code."""
    packet = artifact["native_source_packet"]
    assert set(packet) == {
        "prefix", "manifest_sha256", "manifest_bytes", "bundle_sha256", "bundle_bytes",
        "delta_sha256", "delta_bytes",
    }
    relative(packet["prefix"])
    root = Path(directory) / "native_source"
    assert {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()} == {
        "manifest.json", "native_source.bundle", "source_delta.zip",
    }
    for p in root.rglob("*"):
        assert not p.is_symlink()
    manifest_path, bundle, delta = root / "manifest.json", root / "native_source.bundle", root / "source_delta.zip"
    for path, size_key, hash_key in (
        (manifest_path, "manifest_bytes", "manifest_sha256"),
        (bundle, "bundle_bytes", "bundle_sha256"),
        (delta, "delta_bytes", "delta_sha256"),
    ):
        assert path.is_file() and path.stat().st_size == packet[size_key] and sha(path) == packet[hash_key]
    data = read_json(manifest_path)
    assert set(data) == {
        "schema", "base_commit", "source_commit", "source_tree", "source_plan_path",
        "bundle", "delta", "tracked_inputs",
    }
    assert data["schema"] == "e8-native-source-packet-v1"
    assert data["base_commit"] == NATIVE_BASE_COMMIT
    assert data["source_commit"] == artifact["source_commit"] == master["source_commit"]
    assert data["source_tree"] == artifact["source_tree"] == master["source_tree"]
    assert re.fullmatch(r"[0-9a-f]{40}", data["source_commit"])
    assert re.fullmatch(r"[0-9a-f]{40}", data["source_tree"])
    relative(data["source_plan_path"])
    assert set(data["bundle"]) == {"file", "bytes", "sha256", "ref", "prerequisites"}
    assert data["bundle"]["file"] == "native_source.bundle"
    assert data["bundle"]["bytes"] == packet["bundle_bytes"]
    assert data["bundle"]["sha256"] == packet["bundle_sha256"]
    assert data["bundle"]["prerequisites"] == [NATIVE_BASE_COMMIT]
    ref = data["bundle"]["ref"]
    assert re.fullmatch(r"refs/heads/e8-native-source/[A-Za-z0-9_][A-Za-z0-9_-]{0,95}", ref)
    assert set(data["delta"]) == {"file", "bytes", "sha256", "changes"}
    assert data["delta"]["file"] == "source_delta.zip"
    assert data["delta"]["bytes"] == packet["delta_bytes"]
    assert data["delta"]["sha256"] == packet["delta_sha256"]
    context = master["native_context"]
    if "source_bundle_sha256" in context:
        assert context["source_bundle_sha256"] == packet["bundle_sha256"]
    if "source_bundle_base_commit" in context:
        assert context["source_bundle_base_commit"] == NATIVE_BASE_COMMIT
    if "publication_commit" in context:
        assert context["publication_commit"] == artifact["publication_commit"]
    if "publication_commit" in artifact:
        assert re.fullmatch(r"[0-9a-f]{40}", artifact["publication_commit"])
    # The header alone is not accepted as proof. Real bundle verification and strict fetch follow.
    with bundle.open("rb") as stream:
        header = []
        for _ in range(128):
            line = stream.readline(65537)
            assert line and len(line) <= 65536 and line.endswith(b"\n")
            if line == b"\n":
                break
            header.append(line[:-1].decode("utf-8"))
        else:
            raise ValueError("Unbounded Git bundle header")
    assert header[0] == "# v2 git bundle"
    prerequisites, refs = [], []
    for line in header[1:]:
        if line.startswith("-"):
            assert re.fullmatch(r"-[0-9a-f]{40}(?: .*)?", line)
            prerequisites.append(line[1:41])
        else:
            assert line == data["source_commit"] + " " + ref
            refs.append(line)
    assert prerequisites == [NATIVE_BASE_COMMIT] and refs == [data["source_commit"] + " " + ref]
    commands = []
    repo = Path.cwd().resolve()
    git = Path(shutil.which("git") or "").resolve()
    assert git.is_file() and os.access(git, os.X_OK)
    git_sha = sha(git)
    with tempfile.TemporaryDirectory(prefix="e8_native_source_verify_") as temporary:
        scratch = Path(temporary)
        home, empty, bare = scratch / "home", scratch / "empty-template", scratch / "objects.git"
        home.mkdir(); empty.mkdir()
        env = {
            "PATH": "/usr/bin:/bin", "HOME": str(home), "XDG_CONFIG_HOME": str(home),
            "LANG": "C", "LC_ALL": "C", "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_CONFIG_SYSTEM": os.devnull, "GIT_CONFIG_GLOBAL": os.devnull,
            "GIT_NO_REPLACE_OBJECTS": "1", "GIT_TERMINAL_PROMPT": "0",
            "GIT_TEMPLATE_DIR": str(empty),
        }
        def limits():
            resource.setrlimit(resource.RLIMIT_CPU, (120, 120))
            resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
            os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
        def run(argv):
            completed = subprocess.run(
                [str(git), "-c", "core.hooksPath=" + os.devnull,
                 "-c", "core.fsmonitor=false"] + argv,
                cwd=scratch, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                timeout=180, check=False, preexec_fn=limits,
            )
            assert len(completed.stdout) <= 128 * 1024**2 and len(completed.stderr) <= 8 * 1024**2
            commands.append({
                "argv": ["git"] + argv, "exit_code": completed.returncode,
                "stdout_sha256": hashlib.sha256(completed.stdout).hexdigest(),
                "stderr_sha256": hashlib.sha256(completed.stderr).hexdigest(),
                "stdout_bytes": len(completed.stdout), "stderr_bytes": len(completed.stderr),
            })
            assert completed.returncode == 0, ("Git metadata validation failed", argv, completed.returncode)
            return completed.stdout
        version = run(["--version"]).decode("ascii").strip()
        assert run(["-C", str(repo), "rev-parse", "--verify", NATIVE_BASE_COMMIT + "^{commit}"]).decode("ascii").strip() == NATIVE_BASE_COMMIT
        raw_objects = run(["-C", str(repo), "rev-parse", "--git-path", "objects"]).decode("utf-8").strip()
        objects = Path(raw_objects)
        if not objects.is_absolute():
            objects = repo / objects
        objects = objects.resolve()
        assert objects.is_dir() and "\n" not in str(objects) and "\r" not in str(objects)
        run(["init", "--bare", "--template=" + str(empty), str(bare)])
        (bare / "objects/info/alternates").write_text(str(objects) + "\n")
        prefix = ["--git-dir=" + str(bare)]
        run(prefix + ["bundle", "verify", str(bundle.resolve())])
        assert run(prefix + ["bundle", "list-heads", str(bundle.resolve())]).decode("utf-8").strip() == data["source_commit"] + " " + ref
        run(prefix + ["-c", "transfer.fsckObjects=true", "-c", "fetch.fsckObjects=true",
                      "-c", "protocol.file.allow=always", "fetch", "--no-tags",
                      "--no-write-fetch-head", "--no-recurse-submodules",
                      str(bundle.resolve()), ref + ":refs/heads/verified-native"])
        assert run(prefix + ["rev-parse", "refs/heads/verified-native^{commit}"]).decode("ascii").strip() == data["source_commit"]
        assert run(prefix + ["rev-parse", data["source_commit"] + "^{tree}"]).decode("ascii").strip() == data["source_tree"]
        run(prefix + ["merge-base", "--is-ancestor", NATIVE_BASE_COMMIT, data["source_commit"]])
        raw_diff = run(prefix + ["diff", "--raw", "--no-renames", "--no-ext-diff", "--abbrev=40",
                                 "-z", NATIVE_BASE_COMMIT, data["source_commit"], "--"])
        tokens = raw_diff.split(b"\0")
        assert tokens[-1] == b""
        tokens.pop()
        assert len(tokens) % 2 == 0 and len(tokens) <= 20000
        changes = []
        for index in range(0, len(tokens), 2):
            match = re.fullmatch(rb":([0-7]{6}) ([0-7]{6}) ([0-9a-f]{40}) ([0-9a-f]{40}) ([AMD])", tokens[index])
            assert match, "Only exact regular-file additions, modifications or deletions are permitted."
            old_mode, new_mode, old_oid, new_oid, status = [v.decode("ascii") for v in match.groups()]
            path = tokens[index + 1].decode("utf-8")
            relative(path)
            assert old_mode in ("000000", "100644", "100755") and new_mode in ("000000", "100644", "100755")
            assert (old_mode == "000000") == (old_oid == "0" * 40) == (status == "A")
            assert (new_mode == "000000") == (new_oid == "0" * 40) == (status == "D")
            changes.append({"path": path, "status": status, "old_mode": old_mode, "new_mode": new_mode,
                            "old_blob": old_oid, "new_blob": new_oid})
        assert len({item["path"] for item in changes}) == len(changes)
        assert changes == data["delta"]["changes"]
        raw_tree = run(prefix + ["ls-tree", "-r", "-z", data["source_commit"]])
        tree = {}
        for raw in raw_tree.split(b"\0"):
            if not raw:
                continue
            head, raw_path = raw.split(b"\t", 1)
            mode, kind, oid = head.decode("ascii").split(" ")
            path = raw_path.decode("utf-8")
            assert path not in tree
            tree[path] = (mode, kind, oid)
        assert len(tree) <= 500000
        required = {}
        def tracked(path, local, expected_sha=None, expected_bytes=None):
            relative(path)
            local = Path(local)
            assert local.is_file() and not local.is_symlink()
            digest, size = sha(local), local.stat().st_size
            if expected_sha is not None:
                assert digest == expected_sha
            if expected_bytes is not None:
                assert size == expected_bytes
            mode, kind, oid = tree[path]
            assert mode in ("100644", "100755") and kind == "blob"
            assert git_blob_digest(local) == oid
            value = {"sha256": digest, "bytes": size, "git_blob": oid, "git_mode": mode}
            assert path not in required or required[path] == value
            required[path] = value
        tracked(data["source_plan_path"], evidence / "source_pins.json", artifact["source_plan_sha256"])
        for path_key, filename, hash_key in (
            ("runner_path", "gate_controller.py", "runner_sha256"),
            ("intake_path", "intake_source.py", "intake_sha256"),
            ("utility_path", "gate_utility.py", "utility_sha256"),
        ):
            tracked(old_plan[path_key], evidence / filename, old_plan[hash_key])
        for item in list(old_plan["modules"].values()) + list(old_plan["evidence"]) + list(old_plan["support_files"]):
            tracked(item["path"], file_at(evidence / "inputs", item["path"]), item["sha256"], item["bytes"])
        assert required == data["tracked_inputs"]
        changed_files = {item["path"]: item for item in changes if item["status"] != "D"}
        with zipfile.ZipFile(delta) as archive:
            infos = archive.infolist()
            assert len(infos) == len(changed_files)
            assert {info.filename for info in infos} == set(changed_files)
            assert len({info.filename for info in infos}) == len(infos)
            assert sum(info.file_size for info in infos) <= 2 * 1024**3
            for info in infos:
                relative(info.filename)
                assert not info.is_dir() and stat.S_ISREG(info.external_attr >> 16)
                assert not (info.flag_bits & 1) and 0 <= info.file_size <= 1024**3
                item = changed_files[info.filename]
                assert tree[info.filename] == (item["new_mode"], "blob", item["new_blob"])
                digest = hashlib.sha1(b"blob " + str(info.file_size).encode("ascii") + b"\0")
                size = 0
                with archive.open(info) as stream:
                    for block in iter(lambda: stream.read(1048576), b""):
                        digest.update(block); size += len(block)
                assert size == info.file_size and digest.hexdigest() == item["new_blob"]
        assert sha(git) == git_sha
    for path, size_key, hash_key in (
        (manifest_path, "manifest_bytes", "manifest_sha256"),
        (bundle, "bundle_bytes", "bundle_sha256"), (delta, "delta_bytes", "delta_sha256"),
    ):
        assert path.stat().st_size == packet[size_key] and sha(path) == packet[hash_key]
    return {
        "binding": {
            "schema": "e8-native-source-git-binding-v1", "base_commit": NATIVE_BASE_COMMIT,
            "source_commit": data["source_commit"], "source_tree": data["source_tree"],
            "source_packet": packet, "tracked_input_count": len(required),
            "changed_path_count": len(changes), "changed_regular_file_count": len(changed_files),
            "tracked_inputs": required, "delta_changes": changes,
            "archived_programs_executed": False,
        },
        "observation": {"git_version": version, "git_binary_sha256": git_sha, "commands": commands},
    }


def batch_context(directory, evidence, manifest, old_plan, master, plan, artifact):
    mode = batch_mode(artifact)
    assert mode == "native", "Original hosted batches use their original intake helper"
    assert master["status"] == artifact["master_status"] and master["status"] in ("passed", "failed")
    assert master["source_commit"] == artifact["source_commit"]
    assert master["source_plan_sha256"] == artifact["source_plan_sha256"]
    assert master["existing_pairs_compilation"] is False and master["existing_pairs_replay"] is False
    assert master["graph_query_invoked"] is False and master["normalization_export_invoked"] is False
    assert master["new_source_bindings"] == old_plan["modules"]
    for field in ("compiler_sha256", "checker_sha256", "checker_commit"):
        assert master[field] == old_plan["runtime"][field] == plan["runtime"][field]
    assert plan["limits"] in (HOSTED_LIMITS, NATIVE_LIMITS)
    if mode == "hosted":
        assert sha(evidence / "gate_controller.py") == old_plan["runner_sha256"] == BATCH_GATE_SHA
        assert old_plan["branch"] == plan["branch"] == "research/e8-prefix-certificate-recovery"
        assert master["workflow_run"] == str(artifact["run_id"]) and master["workflow_attempt"] == "1"
        assert master["input_artifact"] == old_plan["transport_artifact"]
        assert old_plan["limits"] == HOSTED_LIMITS
        input_plan = old_plan
        helper_copy = "intake_passed_targets.py"
        native_source = None
    else:
        assert sha(evidence / "gate_controller.py") == old_plan["runner_sha256"] == NATIVE_GATE_SHA
        assert master["schema"] == NATIVE_SCHEMA and master["execution_mode"] == "native"
        assert old_plan["execution_mode"] == "native" and old_plan["limits"] == NATIVE_LIMITS
        assert not any(key in master for key in ("workflow_run", "workflow_attempt", "GITHUB_SHA"))
        assert master["native_run_id"] == artifact["native_run_id"]
        assert re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,95}", master["native_run_id"])
        assert master["source_tree"] == artifact["source_tree"]
        assert master["checker_tree"] == CHECKER_TREE
        context_path = evidence / "native_context.json"
        assert sha(context_path) == artifact["native_context_sha256"] == manifest["native_context.json"]
        assert master["native_context_sha256"] == artifact["native_context_sha256"]
        context = read_json(context_path)
        assert master["native_context"] == context
        required_context = {
            "schema", "execution_mode", "native_run_id", "source_commit", "source_tree",
            "native_history_root", "source_plan_sha256", "controller_sha256",
        }
        optional_context = {"source_bundle_sha256", "source_bundle_base_commit", "publication_commit"}
        assert required_context <= set(context) <= required_context | optional_context
        assert context["schema"] == "e8-native-proof-context-v1" and context["execution_mode"] == "native"
        for key in ("native_run_id", "source_commit", "source_tree"):
            assert context[key] == master[key] == artifact[key]
        assert context["native_history_root"] == master["native_history_root"]
        assert context["source_plan_sha256"] == artifact["source_plan_sha256"]
        assert context["controller_sha256"] == NATIVE_GATE_SHA
        for key in optional_context & set(context):
            assert re.fullmatch(r"[0-9a-f]{64}" if key.endswith("sha256") else r"[0-9a-f]{40}", context[key])
        input_plan_path = evidence / "accepted_input_source_pins.json"
        assert sha(input_plan_path) == artifact["baseline_source_plan_sha256"] == manifest[input_plan_path.name]
        assert master["input_source_plan_sha256"] == artifact["baseline_source_plan_sha256"]
        input_plan = read_json(input_plan_path)
        assert sha(directory / "parent_intake/source_pins.json") == artifact["baseline_source_plan_sha256"]
        assert read_json(directory / "parent_intake/source_pins.json") == input_plan
        contract = {
            "pairs": artifact["baseline_pair_count"],
            "source_plan_sha256": artifact["baseline_source_plan_sha256"],
            "intake_receipt_sha256": artifact["baseline_intake_receipt_sha256"],
            "modules_sha256": artifact["baseline_modules_sha256"],
        }
        assert old_plan["native_input"] == master["native_input_contract"] == contract
        assert input_plan["intake_sha256"] == old_plan["intake_sha256"]
        assert input_plan["intake_path"] == old_plan["intake_path"]
        assert master["input_artifact"] == input_plan.get("transport_artifact")
        helper_copy = "intake_source.py"
        native_source = native_source_verify(directory, evidence, old_plan, master, artifact)
    for filename, key in (
        ("gate_controller.py", "runner_sha256"), (helper_copy, "intake_sha256"),
        ("gate_utility.py", "utility_sha256"),
    ):
        assert sha(evidence / filename) == old_plan[key] == manifest[filename]
    assert old_plan["utility_sha256"] == UTILITY_SHA
    return input_plan, native_source

def native_payload_omissions(manifest, names, prefix, parent_modules):
    """Missing gate members may be only exact inherited source/object payload bytes."""
    omitted = set(prefix + name for name in manifest) - names
    allowed = {}
    for binding in parent_modules.values():
        for path_key, hash_key in (("source", "source_sha256"), ("object", "object_sha256")):
            member = "payload/" + binding[path_key]
            assert manifest[member] == binding[hash_key]
            allowed[prefix + member] = binding[hash_key]
    assert omitted <= set(allowed), ("Native delta omitted non-parent evidence", sorted(omitted - set(allowed)))
    return {name: allowed[name] for name in sorted(omitted)}


def parent_recovered(directory, old_plan, util, depth):
    assert 0 <= depth < MAX_CHAIN_DEPTH, "Explicit finite intake chain bound."
    if old_plan["intake_path"] == SELF_PATH and old_plan["intake_sha256"] == PRIOR_SIXTH625_AFTER622_SHA:
        helper = prior_sixth625_after622_helper()
        result = helper.recovered(directory, old_plan, util, depth + 1)
        assert result["receipt"]["status"] == INTAKE_STATUS
        assert result["receipt"]["schema"] == RECEIPT_SCHEMA
        return result
    if old_plan["intake_path"] == SELF_PATH and old_plan["intake_sha256"] == PRIOR_REUSE_AFTER622_SHA:
        helper = prior_reuse_after622_helper()
        result = helper.recovered(directory, old_plan, util, depth + 1)
        assert result["receipt"]["status"] == INTAKE_STATUS
        assert result["receipt"]["schema"] == RECEIPT_SCHEMA
        return result
    if old_plan["intake_path"] == SELF_PATH and old_plan["intake_sha256"] == HISTORICAL_AFTER622_SHA:
        helper = historical_after622_helper()
        result = helper.recovered(directory, old_plan, util, depth + 1)
        assert result["receipt"]["status"] == INTAKE_STATUS
        assert result["receipt"]["schema"] == RECEIPT_SCHEMA
        return result
    repo = Path.cwd().resolve()
    helper_path = file_at(repo, old_plan["intake_path"])
    helper_sha = sha(helper_path)
    assert helper_sha == old_plan["intake_sha256"]
    if helper_sha == ORIGINAL_NATIVE_INTAKE_SHA:
        assert old_plan["intake_path"] == ORIGINAL_NATIVE_INTAKE_PATH
        spec = importlib.util.spec_from_file_location("exact_original_b00_ancestor", helper_path)
        helper = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(helper)
        result = helper.recovered(directory, old_plan, util, depth + 1)
        assert result["receipt"]["status"] == "EXACT_SOURCE_BOUND_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION"
        return result
    if helper_sha == AFTER144_INTAKE_SHA:
        spec = importlib.util.spec_from_file_location("exact_after144_anchor", helper_path)
        helper = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(helper)
        result = helper.recovered(directory, old_plan, util)
        assert result["receipt"]["status"] == "EXACT_PASSED_TARGETS_AFTER144_RESTORED_NO_EXECUTION"
        return result
    if helper_sha == HOSTED_RECURSIVE_INTAKE_SHA:
        spec = importlib.util.spec_from_file_location("exact_hosted_b42_ancestor", helper_path)
        helper = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(helper)
        result = helper.recovered(directory, old_plan, util, depth + 1)
        assert result["receipt"]["status"] == "EXACT_RECURSIVE_6501_PASSED_TARGETS_RESTORED_NO_EXECUTION"
        return result
    if helper_sha == ORIGINAL_PARTITIONED_INTAKE_SHA:
        assert old_plan["intake_path"] == ORIGINAL_PARTITIONED_INTAKE_PATH
        spec = importlib.util.spec_from_file_location("exact_original_ded888_ancestor", helper_path)
        helper = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(helper)
        result = helper.recovered(directory, old_plan, util, depth + 1)
        assert result["receipt"]["status"] == "EXACT_PARTITIONED_DEPTH4_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION"
        return result
    if helper_sha == SIBLING_INTAKE_SHA:
        assert old_plan["intake_path"] == SIBLING_INTAKE_PATH
        helper = sibling_storage_helper()
        result = helper.recovered(directory, old_plan, util, depth + 1)
        assert result["receipt"]["status"] == SIBLING_STATUS
        assert result["forest_ancestry"] == FOREST
        return result
    assert old_plan["intake_path"] == SELF_PATH
    assert helper_sha == sha(__file__), "Unknown parent intake: explicit source review is required."
    return recovered(directory, old_plan, util, depth + 1)

def sibling_storage_helper():
    """Only the fixed Scalar Moving compatible622 implementation supplies immutable materialization."""
    repo = Path.cwd().resolve()
    path = file_at(repo, SIBLING_INTAKE_PATH)
    assert path.is_file() and not path.is_symlink()
    assert path.stat().st_size == 65768 and sha(path) == SIBLING_INTAKE_SHA
    spec = importlib.util.spec_from_file_location("fixed_scalar_moving622_storage_v1", path)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    return helper

def historical_after622_helper():
    """Load only the unchanged historical controller beside this selected controller."""
    path = Path(__file__).resolve().with_name(HISTORICAL_AFTER622_FILENAME)
    assert path.is_file() and not path.is_symlink()
    assert path.stat().st_size == HISTORICAL_AFTER622_BYTES
    assert sha(path) == HISTORICAL_AFTER622_SHA
    spec = importlib.util.spec_from_file_location("exact_after622_c458_history", path)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    assert helper.SELF_PATH == SELF_PATH
    assert helper.UTILITY_SHA == UTILITY_SHA and helper.MAX_CHAIN_DEPTH == MAX_CHAIN_DEPTH
    assert helper.RECEIPT_SCHEMA == RECEIPT_SCHEMA and helper.INTAKE_STATUS == INTAKE_STATUS
    return helper


def prior_reuse_after622_helper():
    """Load the unchanged prior controller beside this selected controller."""
    path = Path(__file__).resolve().with_name(PRIOR_REUSE_AFTER622_FILENAME)
    assert path.is_file() and not path.is_symlink()
    assert path.stat().st_size == PRIOR_REUSE_AFTER622_BYTES
    assert sha(path) == PRIOR_REUSE_AFTER622_SHA
    spec = importlib.util.spec_from_file_location("exact_prior_c6b42d5_parent", path)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    assert helper.SELF_PATH == SELF_PATH
    assert helper.UTILITY_SHA == UTILITY_SHA and helper.MAX_CHAIN_DEPTH == MAX_CHAIN_DEPTH
    assert helper.RECEIPT_SCHEMA == RECEIPT_SCHEMA and helper.INTAKE_STATUS == INTAKE_STATUS
    assert helper.HISTORICAL_AFTER622_SHA == HISTORICAL_AFTER622_SHA
    return helper

def prior_sixth625_after622_helper():
    """Load the unchanged prior controller beside this selected controller."""
    path = Path(__file__).resolve().with_name(PRIOR_SIXTH625_AFTER622_FILENAME)
    assert path.is_file() and not path.is_symlink()
    assert path.stat().st_size == PRIOR_SIXTH625_AFTER622_BYTES
    assert sha(path) == PRIOR_SIXTH625_AFTER622_SHA
    spec = importlib.util.spec_from_file_location("exact_prior_279f_sixth625_parent", path)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    assert helper.SELF_PATH == SELF_PATH
    assert helper.UTILITY_SHA == UTILITY_SHA and helper.MAX_CHAIN_DEPTH == MAX_CHAIN_DEPTH
    assert helper.RECEIPT_SCHEMA == RECEIPT_SCHEMA and helper.INTAKE_STATUS == INTAKE_STATUS
    assert helper.HISTORICAL_AFTER622_SHA == HISTORICAL_AFTER622_SHA
    assert helper.PRIOR_REUSE_AFTER622_SHA == PRIOR_REUSE_AFTER622_SHA
    return helper


def continued_ancestry(parent, depth):
    """One real new native-result edge above the validated fixed forest."""
    assert type(depth) is int and 0 <= depth < MAX_CHAIN_DEPTH
    receipt = parent["receipt"]
    if receipt["status"] == SIBLING_STATUS:
        assert parent["forest_ancestry"] == receipt["ancestry"] == FOREST
        assert receipt["pairs"] == len(parent["modules"]) == 622
        assert receipt["composition_profile_sha256"] == SIBLING_PROFILE_SHA
        root = {
            "pairs": 622, "intake_path": SIBLING_INTAKE_PATH,
            "intake_sha256": SIBLING_INTAKE_SHA,
            "source_plan_sha256": receipt["source_plan_sha256"],
            "intake_receipt_sha256": sha(parent["receipt_path"]),
            "modules_sha256": receipt["modules_sha256"],
            "composition_profile_sha256": SIBLING_PROFILE_SHA,
        }
        steps = 0
    else:
        assert receipt["status"] == INTAKE_STATUS and receipt["schema"] == RECEIPT_SCHEMA
        inherited = parent["forest_ancestry"]
        assert inherited == receipt["ancestry"] and set(inherited) == {
            "kind", "root_input", "forest", "serial_native_edges", "maximum_effective_ancestry_depth"}
        assert inherited["kind"] == "NATIVE_CONTINUATION_OF_FIXED_SCALAR_MOVING622_FOREST"
        assert inherited["forest"] == FOREST
        root, steps = inherited["root_input"], inherited["serial_native_edges"]
        assert type(steps) is int and steps >= 1
        assert inherited["maximum_effective_ancestry_depth"] == 16 + steps
    assert set(root) == {"pairs", "intake_path", "intake_sha256", "source_plan_sha256",
                         "intake_receipt_sha256", "modules_sha256", "composition_profile_sha256"}
    assert root["pairs"] == 622 and root["intake_path"] == SIBLING_INTAKE_PATH
    assert root["intake_sha256"] == SIBLING_INTAKE_SHA and root["composition_profile_sha256"] == SIBLING_PROFILE_SHA
    for key in ("source_plan_sha256", "intake_receipt_sha256", "modules_sha256"):
        assert isinstance(root[key], str) and re.fullmatch(r"[0-9a-f]{64}", root[key])
    effective = 16 + steps + 1
    assert depth + effective <= MAX_CHAIN_DEPTH, "Maximum inherited forest depth plus actual new ancestry exceeds64"
    return {
        "kind": "NATIVE_CONTINUATION_OF_FIXED_SCALAR_MOVING622_FOREST",
        "root_input": root, "forest": FOREST,
        "serial_native_edges": steps + 1, "maximum_effective_ancestry_depth": effective,
    }

def storage_policy(plan):
    policy = plan["storage"]
    assert set(policy) == {"mode", "maximum_copy_bytes", "minimum_free_after_bytes"}
    assert policy["mode"] == "FULL_CHAINS_IMMUTABLE_HARDLINK_OR_EXACT_COPY"
    assert type(policy["maximum_copy_bytes"]) is int and policy["maximum_copy_bytes"] >= 0
    assert type(policy["minimum_free_after_bytes"]) is int and policy["minimum_free_after_bytes"] >= 256 * 1024**2
    return policy

def stored_file_binding(source, helper):
    source = Path(source)
    before = source.lstat()
    assert stat.S_ISREG(before.st_mode) and not source.is_symlink()
    binding = {"bytes": before.st_size, "sha256": sha(source), "mode": stat.S_IMODE(before.st_mode)}
    after = source.lstat()
    assert (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_mode) == (
        after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_mode)
    helper.checked_file(source, binding["sha256"], binding["bytes"])
    return binding

def prepare_storage(out, incoming, source_packet, parent_gate, old_plan, baseline, artifact, plan):
    """Inventory and budget every preserved parent/source/evidence/payload file before materialization."""
    helper = sibling_storage_helper()
    out, incoming, source_packet = [helper.canonical_root(p) for p in (out, incoming, source_packet)]
    policy = storage_policy(plan)
    snapshots = {
        "parent_intake": helper.tree_snapshot(incoming),
        "native_source": helper.tree_snapshot(source_packet),
    }
    actions, directories = {}, set()
    def add(source, relative_target, binding=None):
        relative(relative_target)
        assert relative_target not in actions
        source = Path(source)
        binding = stored_file_binding(source, helper) if binding is None else binding
        helper.checked_file(source, binding["sha256"], binding["bytes"])
        assert stat.S_IMODE(source.lstat().st_mode) == binding["mode"]
        actions[relative_target] = {"source": str(source), **binding}
        directories.update(p.as_posix() for p in PurePosixPath(relative_target).parents if p.as_posix() != ".")
    for prefix, root in (("parent_intake", incoming), ("native_source", source_packet)):
        for name, binding in snapshots[prefix]["files"].items():
            add(file_at(root, name), prefix + "/" + name, binding)
        directories.update(prefix + ("/" + name if name else "") for name in snapshots[prefix]["directories"])
    for source in sorted(parent_gate.iterdir()):
        if source.is_file() and source.suffix in (".json", ".log", ".lean", ".py"):
            assert source.name != "files.json"
            add(source, "proof_basis/" + source.name)
    for source in sorted((parent_gate / "inputs").rglob("*")):
        if source.is_file():
            add(source, "proof_basis/" + source.relative_to(parent_gate).as_posix())
    accepted = set(artifact["accepted_target_order"])
    for name in old_plan["target_order"]:
        source = "sources/" + name.replace(".", "/") + ".lean"
        add(file_at(parent_gate / "payload", source), "proof_basis/original_target_sources/" + source)
        obj = "lib/" + name.replace(".", "/") + ".olean"
        obj_path = file_at(parent_gate / "payload", obj)
        if name not in accepted and obj_path.exists():
            add(obj_path, "proof_basis/unaccepted_objects/" + obj)
    payload = {}
    for binding in baseline["modules"].values():
        for path_key, hash_key in (("source", "source_sha256"), ("object", "object_sha256")):
            rel = binding[path_key]
            assert rel not in payload
            payload[rel] = binding[hash_key]
    for name in artifact["accepted_target_order"]:
        accepted_binding = artifact["accepted_targets"][name]
        for rel, key in (("sources/" + name.replace(".", "/") + ".lean", "source_sha256"),
                         ("lib/" + name.replace(".", "/") + ".olean", "object_sha256")):
            assert rel not in payload
            payload[rel] = accepted_binding[key]
    for rel, digest in payload.items():
        source = file_at(parent_gate / "payload", rel)
        if not source.exists():
            assert rel in {row[key] for row in baseline["modules"].values() for key in ("source", "object")}
            source = file_at(baseline["payload"], rel)
        binding = stored_file_binding(source, helper)
        assert binding["sha256"] == digest
        add(source, "payload/" + rel, binding)
    device = out.stat().st_dev
    fs = os.statvfs(out)
    block = max(4096, fs.f_frsize)
    copy_bytes = copy_allocation = links = journal_bound = 0
    for rel, binding in actions.items():
        link = helper.immutable_link_possible(binding["source"], binding, device)
        binding["method"] = "FRESH_IMMUTABLE_HARDLINK" if link else "FRESH_EXACT_COPY"
        links += int(link)
        if not link:
            copy_bytes += binding["bytes"]
            copy_allocation += ((binding["bytes"] + block - 1) // block) * block
        row = {"source": binding["source"], "target": str(file_at(out, rel)), **{
            key: binding[key] for key in ("bytes", "sha256", "mode", "method")}}
        journal_bound += len((json.dumps(row, sort_keys=True) + "\n").encode("utf-8"))
    assert copy_bytes <= policy["maximum_copy_bytes"], "Explicit original-byte copy budget exceeded"
    metadata_bound = len(json.dumps(snapshots).encode("utf-8")) + len(json.dumps(actions).encode("utf-8"))
    metadata_bound += journal_bound + (len(actions) + len(directories) + 64) * block + 16 * 1024**2
    needed = copy_allocation + metadata_bound + policy["minimum_free_after_bytes"]
    free = shutil.disk_usage(out).free
    assert free >= needed, "Insufficient space before evidence materialization"
    if fs.f_files:
        assert fs.f_favail >= len(actions) - links + len(directories) + 1024, "Insufficient free inodes"
    record = {
        "schema": "e8-after-even-local-storage-plan-v1", "policy": policy,
        "output_root": str(out), "snapshots": snapshots, "actions": dict(sorted(actions.items())),
        "exact_copy_bytes": copy_bytes, "copy_allocation_bound": copy_allocation,
        "immutable_hardlink_actions": links, "journal_byte_bound": journal_bound,
        "metadata_reserve_bytes": metadata_bound, "directory_count_bound": len(directories),
        "free_bytes_observed": free, "required_free_bytes": needed,
        "all_parent_tree_paths_preserved": True, "source_files_modified": False,
    }
    atomic(out / "storage_plan.json", record)
    return {"helper": helper, "out": out, "record": record, "consumed": set(),
            "copy_bytes": 0, "journal": (out / "storage_journal.jsonl").open("x")}

def materialize_planned(source, target, storage):
    helper, out = storage["helper"], storage["out"]
    target = Path(target)
    rel = target.relative_to(out).as_posix()
    assert rel not in storage["consumed"] and rel in storage["record"]["actions"]
    action = storage["record"]["actions"][rel]
    assert str(Path(source)) == action["source"]
    binding = {key: action[key] for key in ("bytes", "sha256", "mode")}
    link = helper.immutable_link_possible(source, binding, out.stat().st_dev)
    method = "FRESH_IMMUTABLE_HARDLINK" if link else "FRESH_EXACT_COPY"
    assert method == action["method"], "Materialization class changed after preflight"
    next_copy = storage["copy_bytes"] + (0 if link else binding["bytes"])
    assert next_copy <= storage["record"]["policy"]["maximum_copy_bytes"]
    actual = helper.materialize_file(source, target, binding, storage["journal"],
                                     storage["record"]["policy"]["minimum_free_after_bytes"])
    assert actual == method
    storage["copy_bytes"] = next_copy
    storage["consumed"].add(rel)
    return {"bytes": binding["bytes"], "sha256": binding["sha256"]}

def clone_planned(source, target, snapshot, storage):
    """Preserve every original path/mode with the fixed immutable-file primitive."""
    helper = storage["helper"]
    target = Path(target)
    assert not os.path.lexists(target)
    target.mkdir(parents=True, mode=0o700)
    for rel in sorted(snapshot["directories"], key=lambda x: (x.count("/"), x)):
        if rel:
            file_at(target, rel).mkdir(mode=0o700, exist_ok=False)
    for rel in snapshot["files"]:
        materialize_planned(file_at(source, rel), file_at(target, rel), storage)
    for rel in sorted(snapshot["directories"], key=lambda x: (x.count("/"), x), reverse=True):
        directory = file_at(target, rel) if rel else target
        directory.chmod(snapshot["directories"][rel])
        helper.fsync_directory(directory)
    assert helper.tree_snapshot(source) == snapshot == helper.tree_snapshot(target)

def finish_storage(storage):
    out = storage["out"]
    storage["journal"].close()
    record = storage["record"]
    assert storage["consumed"] == set(record["actions"])
    assert storage["copy_bytes"] == record["exact_copy_bytes"]
    atomic(out / "storage_receipt.json", {
        "schema": "e8-after-even-local-storage-receipt-v1",
        "status": "ALL_PLANNED_ORIGINAL_FILES_PRESERVED",
        "preflight_sha256": sha(out / "storage_plan.json"),
        "journal_sha256": sha(out / "storage_journal.jsonl"),
        "materialized_files": len(storage["consumed"]),
        "exact_copy_bytes": storage["copy_bytes"],
        "source_files_modified": False,
    })
    return sha(out / "storage_receipt.json")

def verify_storage(directory, plan, modules, receipt):
    helper = sibling_storage_helper()
    record = read_json(directory / "storage_plan.json")
    saved = read_json(directory / "storage_receipt.json")
    assert sha(directory / "storage_receipt.json") == receipt["storage_receipt_sha256"]
    assert saved["schema"] == "e8-after-even-local-storage-receipt-v1"
    assert saved["status"] == "ALL_PLANNED_ORIGINAL_FILES_PRESERVED" and saved["source_files_modified"] is False
    assert saved["preflight_sha256"] == sha(directory / "storage_plan.json")
    assert saved["journal_sha256"] == sha(directory / "storage_journal.jsonl")
    assert record["schema"] == "e8-after-even-local-storage-plan-v1"
    assert record["policy"] == storage_policy(plan)
    assert record["all_parent_tree_paths_preserved"] is True and record["source_files_modified"] is False
    expected = set()
    for prefix in ("parent_intake", "native_source"):
        actual = helper.tree_snapshot(directory / prefix)
        assert actual == record["snapshots"][prefix]
        expected.update(prefix + "/" + rel for rel in actual["files"])
    basis = read_json(directory / "proof_basis/files.json")
    expected.update("proof_basis/" + rel for rel in basis)
    expected.update("payload/" + binding[key] for binding in modules.values() for key in ("source", "object"))
    actions = record["actions"]
    assert set(actions) == expected and saved["materialized_files"] == len(actions)
    seen, copy_bytes, links = set(), 0, 0
    with (directory / "storage_journal.jsonl").open() as stream:
        for line in stream:
            row = parse(line)
            rel = Path(row["target"]).relative_to(record["output_root"]).as_posix()
            relative(rel)
            assert rel in actions and rel not in seen
            action = actions[rel]
            assert row == {"target": str(file_at(record["output_root"], rel)), **action}
            assert row["method"] in ("FRESH_IMMUTABLE_HARDLINK", "FRESH_EXACT_COPY")
            seen.add(rel)
            if row["method"] == "FRESH_EXACT_COPY":
                copy_bytes += row["bytes"]
            else:
                links += 1
    assert seen == set(actions)
    assert copy_bytes == saved["exact_copy_bytes"] == record["exact_copy_bytes"]
    assert copy_bytes <= record["policy"]["maximum_copy_bytes"]
    assert links == record["immutable_hardlink_actions"]
    assert record["free_bytes_observed"] >= record["required_free_bytes"]
    for rel, action in actions.items():
        target = file_at(directory, rel)
        helper.checked_file(target, action["sha256"], action["bytes"])
        assert stat.S_IMODE(target.lstat().st_mode) == action["mode"]

def source_class(item, source, partition):
    text = Path(source).read_text()
    assert imports(source) == item["imports"]
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b", text)
    assert len(item["endpoints"]) == len(set(item["endpoints"]))
    kind = item["classification"]
    assert kind in (RESTORATION, NEW, LITERAL)
    if partition_literal(item, source, partition):
        pass
    elif kind == LITERAL:
        assert item["sha256"] == LITERAL_SOURCES[item["module"]]
        assert item["endpoints"] == [] and item["new_mathematical_credit"] is False
        assert item["definition_only"] is True
        assert item["literal_evidence"] == {
            "producer_sha256": DATA_PRODUCER_SHA,
            "recovery_files_sha256": DATA_RECOVERY_FILES_SHA,
            "source_sha256": item["sha256"],
            "mathematical_endpoint_count": 0,
        }
        assert not re.search(r"^\s*#print\s+axioms\b", text, re.M)
    else:
        assert item["endpoints"] and item["new_mathematical_credit"] is (kind == NEW)
    return kind

_PARENT_REUSE_MARKER = object()


def _progress(stage):
    """Bounded diagnostic only; no acceptance or persisted-tree mutation."""
    own = resource.getrusage(resource.RUSAGE_SELF)
    children = resource.getrusage(resource.RUSAGE_CHILDREN)
    print(json.dumps({
        "schema": "e8-after622-metadata-progress-v1", "stage": stage,
        "os_times_elapsed_seconds": os.times().elapsed,
        "self_cpu_user_seconds": own.ru_utime,
        "self_cpu_system_seconds": own.ru_stime,
        "self_maxrss_platform_units": own.ru_maxrss,
        "children_cpu_user_seconds": children.ru_utime,
        "children_cpu_system_seconds": children.ru_stime,
    }, sort_keys=True), flush=True)


def _parent_result_identity(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, default=str).encode("utf-8")).hexdigest()


def _carry624_parent_reuse_profile(root, old_plan, result, depth):
    """Only the exact admitted Carry624 result qualifies for same-process clone reuse."""
    assert old_plan["intake_path"] == SELF_PATH
    assert old_plan["intake_sha256"] == PRIOR_REUSE_AFTER622_SHA
    source_plan_sha = sha(root / "source_pins.json")
    if source_plan_sha != CARRY624_PARENT_PLAN_SHA:
        return None
    profile = CARRY624_PARENT_PROFILE
    prior = prior_reuse_after622_helper()
    for name, digest, length in (
        ("source_pins.json", source_plan_sha, profile["source_plan_bytes"]),
        ("intake_receipt.json", profile["intake_receipt_sha256"], profile["intake_receipt_bytes"]),
        ("modules.json", profile["modules_sha256"], profile["modules_bytes"]),
    ):
        path = root / name
        assert path.is_file() and not path.is_symlink()
        assert path.stat().st_size == length and sha(path) == digest
    assert read_json(root / "source_pins.json") == old_plan
    assert read_json(root / "intake_receipt.json") == result["receipt"]
    assert read_json(root / "modules.json") == result["modules"]
    receipt = result["receipt"]
    assert receipt["schema"] == RECEIPT_SCHEMA and receipt["status"] == INTAKE_STATUS
    assert receipt["artifact"] == old_plan["transport_artifact"]
    assert receipt["source_plan_sha256"] == source_plan_sha
    assert receipt["modules_sha256"] == profile["modules_sha256"]
    assert len(result["modules"]) == receipt["pairs"] == profile["pairs"]
    assert old_plan["transport_artifact"]["accepted_pair_count"] == profile["pairs"]
    assert receipt["accepted_target_count"] == profile["accepted_target_count"]
    assert receipt["reused_existing_pair_count"] == profile["reused_existing_pair_count"]
    assert receipt["compilers_invoked"] == receipt["checkers_invoked"] == receipt["graph_queries_invoked"] == 0
    assert result["forest_ancestry"] == receipt["ancestry"]
    assert receipt["ancestry"]["forest"] == FOREST
    assert receipt["ancestry"]["serial_native_edges"] == profile["serial_native_edges"]
    assert receipt["ancestry"]["maximum_effective_ancestry_depth"] == profile["maximum_effective_ancestry_depth"]
    continued_ancestry(result, depth)
    return {"profile": profile["profile"], "helper_path": str(Path(prior.__file__).resolve()),
            "helper_sha256": PRIOR_REUSE_AFTER622_SHA, "source_plan_sha256": source_plan_sha,
            "source_plan_bytes": profile["source_plan_bytes"],
            "intake_receipt_sha256": profile["intake_receipt_sha256"],
            "intake_receipt_bytes": profile["intake_receipt_bytes"],
            "modules_sha256": profile["modules_sha256"], "modules_bytes": profile["modules_bytes"],
            "pairs": profile["pairs"], "reused_existing_pair_count": profile["reused_existing_pair_count"],
            "serial_native_edges": profile["serial_native_edges"],
            "maximum_effective_ancestry_depth": profile["maximum_effective_ancestry_depth"]}

def _sixth625_parent_reuse_profile(root, old_plan, result, depth):
    """Only the exact admitted Sixth625 result qualifies for same-process clone reuse."""
    assert old_plan["intake_path"] == SELF_PATH
    assert old_plan["intake_sha256"] == PRIOR_SIXTH625_AFTER622_SHA
    source_plan_sha = sha(root / "source_pins.json")
    if source_plan_sha != SIXTH625_PARENT_PLAN_SHA:
        return None
    profile = SIXTH625_PARENT_PROFILE
    prior = prior_sixth625_after622_helper()
    for name, digest, length in (
        ("source_pins.json", source_plan_sha, profile["source_plan_bytes"]),
        ("intake_receipt.json", profile["intake_receipt_sha256"], profile["intake_receipt_bytes"]),
        ("modules.json", profile["modules_sha256"], profile["modules_bytes"]),
    ):
        path = root / name
        assert path.is_file() and not path.is_symlink()
        assert path.stat().st_size == length and sha(path) == digest
    assert read_json(root / "source_pins.json") == old_plan
    assert read_json(root / "intake_receipt.json") == result["receipt"]
    assert read_json(root / "modules.json") == result["modules"]
    receipt = result["receipt"]
    assert receipt["schema"] == RECEIPT_SCHEMA and receipt["status"] == INTAKE_STATUS
    assert receipt["artifact"] == old_plan["transport_artifact"]
    assert receipt["source_plan_sha256"] == source_plan_sha
    assert receipt["modules_sha256"] == profile["modules_sha256"]
    assert len(result["modules"]) == receipt["pairs"] == profile["pairs"]
    assert old_plan["transport_artifact"]["accepted_pair_count"] == profile["pairs"]
    assert receipt["accepted_target_count"] == profile["accepted_target_count"]
    assert receipt["reused_existing_pair_count"] == profile["reused_existing_pair_count"]
    assert receipt["compilers_invoked"] == receipt["checkers_invoked"] == receipt["graph_queries_invoked"] == 0
    assert result["forest_ancestry"] == receipt["ancestry"]
    assert receipt["ancestry"]["forest"] == FOREST
    assert receipt["ancestry"]["serial_native_edges"] == profile["serial_native_edges"]
    assert receipt["ancestry"]["maximum_effective_ancestry_depth"] == profile["maximum_effective_ancestry_depth"]
    continued_ancestry(result, depth)
    return {"profile": profile["profile"], "helper_path": str(Path(prior.__file__).resolve()),
            "helper_sha256": PRIOR_SIXTH625_AFTER622_SHA, "source_plan_sha256": source_plan_sha,
            "source_plan_bytes": profile["source_plan_bytes"],
            "intake_receipt_sha256": profile["intake_receipt_sha256"],
            "intake_receipt_bytes": profile["intake_receipt_bytes"],
            "modules_sha256": profile["modules_sha256"], "modules_bytes": profile["modules_bytes"],
            "pairs": profile["pairs"], "reused_existing_pair_count": profile["reused_existing_pair_count"],
            "serial_native_edges": profile["serial_native_edges"],
            "maximum_effective_ancestry_depth": profile["maximum_effective_ancestry_depth"]}


def _parent_reuse_profile(root, old_plan, result, depth):
    """A local reuse contract for fixed622 or any exact admitted c458 parent."""
    if old_plan["intake_path"] == SELF_PATH and old_plan["intake_sha256"] == PRIOR_SIXTH625_AFTER622_SHA:
        return _sixth625_parent_reuse_profile(root, old_plan, result, depth)
    if old_plan["intake_path"] == SELF_PATH and old_plan["intake_sha256"] == PRIOR_REUSE_AFTER622_SHA:
        return _carry624_parent_reuse_profile(root, old_plan, result, depth)
    if old_plan["intake_path"] == SIBLING_INTAKE_PATH:
        assert old_plan["intake_sha256"] == SIBLING_INTAKE_SHA
        assert result["receipt"]["status"] == SIBLING_STATUS
        assert result["forest_ancestry"] == FOREST
        assert len(result["modules"]) == result["receipt"]["pairs"] == 622
        path = file_at(Path.cwd().resolve(), SIBLING_INTAKE_PATH)
        return {"profile": "FIXED_SCALAR_MOVING622", "helper_path": str(path),
                "helper_sha256": SIBLING_INTAKE_SHA}
    if old_plan["intake_path"] != SELF_PATH or old_plan["intake_sha256"] != HISTORICAL_AFTER622_SHA:
        return None
    source_plan_sha = sha(root / "source_pins.json")
    profile = HISTORICAL_PARENT_PROFILES.get(source_plan_sha)
    if profile is None:
        return None
    historical = historical_after622_helper()
    for name, digest, length in (
        ("source_pins.json", source_plan_sha, profile["source_plan_bytes"]),
        ("intake_receipt.json", profile["intake_receipt_sha256"], profile["intake_receipt_bytes"]),
        ("modules.json", profile["modules_sha256"], profile["modules_bytes"]),
    ):
        path = root / name
        assert path.is_file() and not path.is_symlink()
        assert path.stat().st_size == length and sha(path) == digest
    assert read_json(root / "source_pins.json") == old_plan
    assert read_json(root / "intake_receipt.json") == result["receipt"]
    assert read_json(root / "modules.json") == result["modules"]
    receipt = result["receipt"]
    assert receipt["schema"] == RECEIPT_SCHEMA and receipt["status"] == INTAKE_STATUS
    assert receipt["artifact"] == old_plan["transport_artifact"]
    assert receipt["source_plan_sha256"] == source_plan_sha
    assert receipt["modules_sha256"] == profile["modules_sha256"]
    assert len(result["modules"]) == receipt["pairs"] == profile["pairs"]
    assert old_plan["transport_artifact"]["accepted_pair_count"] == profile["pairs"]
    assert receipt["accepted_target_count"] == profile["accepted_target_count"]
    assert receipt["reused_existing_pair_count"] == 622
    assert receipt["compilers_invoked"] == receipt["checkers_invoked"] == receipt["graph_queries_invoked"] == 0
    assert result["forest_ancestry"] == receipt["ancestry"]
    assert receipt["ancestry"]["forest"] == FOREST
    assert receipt["ancestry"]["serial_native_edges"] == 1
    continued_ancestry(result, depth)
    return {"profile": profile["profile"], "helper_path": str(Path(historical.__file__).resolve()),
            "helper_sha256": HISTORICAL_AFTER622_SHA, "source_plan_sha256": source_plan_sha,
            "source_plan_bytes": profile["source_plan_bytes"],
            "intake_receipt_sha256": profile["intake_receipt_sha256"],
            "intake_receipt_bytes": profile["intake_receipt_bytes"],
            "modules_sha256": profile["modules_sha256"], "modules_bytes": profile["modules_bytes"],
            "pairs": profile["pairs"]}


def _validated_parent_context(directory, old_plan, util, depth, expected_snapshot):
    """One fresh full validation; reuse stays local to this exact admitted parent clone."""
    result = parent_recovered(directory, old_plan, util, depth)
    if old_plan["intake_path"] not in (SIBLING_INTAKE_PATH, SELF_PATH):
        return None
    helper = sibling_storage_helper()
    root = helper.canonical_root(directory)
    profile = _parent_reuse_profile(root, old_plan, result, depth)
    if profile is None:
        return None
    assert helper.tree_snapshot(root) == expected_snapshot
    assert Path(result["payload"]) == root / "payload"
    assert Path(result["receipt_path"]) == root / "intake_receipt.json"
    utility_path = Path(util.__file__).resolve()
    assert sha(utility_path) == UTILITY_SHA
    return {
        "marker": _PARENT_REUSE_MARKER, "root": str(root), "depth": depth,
        "plan_json": json.dumps(old_plan, sort_keys=True),
        "snapshot_json": json.dumps(expected_snapshot, sort_keys=True),
        "utility_path": str(utility_path), "utility_module": util,
        "result": result, "result_identity": _parent_result_identity(result),
        "parent_profile": profile,
    }


def _parent_result_or_recover(directory, old_plan, util, depth, validated_parent):
    """Changed root, plan, files, helper, utility or result invalidates local reuse."""
    if validated_parent is None:
        return parent_recovered(directory, old_plan, util, depth)
    context = validated_parent
    assert set(context) == {
        "marker", "root", "depth", "plan_json", "snapshot_json",
        "utility_path", "utility_module", "result", "result_identity", "parent_profile",
    }
    assert context["marker"] is _PARENT_REUSE_MARKER
    helper = sibling_storage_helper()
    root = helper.canonical_root(directory)
    assert type(depth) is int and type(context["depth"]) is int
    assert str(root) == context["root"] and depth == context["depth"]
    assert json.dumps(old_plan, sort_keys=True) == context["plan_json"]
    assert util is context["utility_module"]
    assert str(Path(util.__file__).resolve()) == context["utility_path"]
    assert sha(Path(util.__file__).resolve()) == UTILITY_SHA
    assert json.dumps(helper.tree_snapshot(root), sort_keys=True) == context["snapshot_json"]
    result = context["result"]
    assert _parent_result_identity(result) == context["result_identity"]
    assert Path(result["payload"]) == root / "payload"
    assert Path(result["receipt_path"]) == root / "intake_receipt.json"
    assert read_json(root / "source_pins.json") == old_plan
    assert read_json(root / "intake_receipt.json") == result["receipt"]
    assert read_json(root / "modules.json") == result["modules"]
    profile = _parent_reuse_profile(root, old_plan, result, depth)
    assert profile is not None and profile == context["parent_profile"]
    return result


def _recover_original_parent_context(directory, old_plan, util, depth):
    """Bind one full historical recovery to a snapshot taken before validation."""
    if (type(depth) is not int or depth != 0 or
            old_plan["intake_path"] != SELF_PATH or
            old_plan["intake_sha256"] not in (HISTORICAL_AFTER622_SHA, PRIOR_REUSE_AFTER622_SHA, PRIOR_SIXTH625_AFTER622_SHA)):
        return parent_recovered(directory, old_plan, util, depth), None
    helper = sibling_storage_helper()
    root = helper.canonical_root(directory)
    source_plan_sha = sha(root / "source_pins.json")
    profiles = (HISTORICAL_PARENT_PROFILES if old_plan["intake_sha256"] == HISTORICAL_AFTER622_SHA
                else ({CARRY624_PARENT_PLAN_SHA: CARRY624_PARENT_PROFILE}
                      if old_plan["intake_sha256"] == PRIOR_REUSE_AFTER622_SHA
                      else {SIXTH625_PARENT_PLAN_SHA: SIXTH625_PARENT_PROFILE}))
    if source_plan_sha not in profiles:
        return parent_recovered(directory, old_plan, util, depth), None
    plan_json = json.dumps(old_plan, sort_keys=True)
    utility_path = Path(util.__file__).resolve()
    assert sha(utility_path) == UTILITY_SHA
    assert read_json(root / "source_pins.json") == old_plan
    before = helper.tree_snapshot(root)
    assert before["files"]["source_pins.json"]["sha256"] == source_plan_sha
    result = parent_recovered(root, old_plan, util, depth)
    assert json.dumps(old_plan, sort_keys=True) == plan_json
    assert str(Path(util.__file__).resolve()) == str(utility_path)
    assert sha(utility_path) == UTILITY_SHA
    profile = _parent_reuse_profile(root, old_plan, result, depth)
    assert profile is not None and profile["source_plan_sha256"] == source_plan_sha
    assert set(result) == {
        "modules", "payload", "receipt", "receipt_path", "master",
        "forest_ancestry", "original_cohort_receipts",
    }
    assert Path(result["payload"]) == root / "payload"
    assert Path(result["receipt_path"]) == root / "intake_receipt.json"
    metadata = {key: value for key, value in result.items()
                if key not in ("payload", "receipt_path")}
    metadata_json = json.dumps(metadata, sort_keys=True, allow_nan=False)
    assert parse(metadata_json) == metadata
    # This is a provisional origin token, not a cloned-parent reuse context.
    # Its pre-validation snapshot must equal the later complete clone snapshot.
    return result, {
        "marker": _PARENT_REUSE_MARKER, "root": str(root), "depth": depth,
        "plan_json": plan_json, "snapshot_json": json.dumps(before, sort_keys=True),
        "utility_path": str(utility_path), "utility_module": util,
        "result": result, "result_identity": _parent_result_identity(result),
        "metadata_json": metadata_json, "parent_profile": profile,
    }


def _cloned_parent_context(directory, old_plan, util, depth, expected_snapshot,
                           incoming, baseline, original_context):
    """Relocate only two returned paths across the verified complete clone."""
    if original_context is None:
        return _validated_parent_context(directory, old_plan, util, depth, expected_snapshot)
    context = original_context
    assert set(context) == {
        "marker", "root", "depth", "plan_json", "snapshot_json",
        "utility_path", "utility_module", "result", "result_identity",
        "metadata_json", "parent_profile",
    }
    assert context["marker"] is _PARENT_REUSE_MARKER
    helper = sibling_storage_helper()
    source_root = helper.canonical_root(incoming)
    root = helper.canonical_root(directory)
    assert str(source_root) == context["root"]
    assert source_root != root and not source_root.is_relative_to(root)
    assert not root.is_relative_to(source_root)
    assert type(depth) is int and type(context["depth"]) is int
    assert depth == context["depth"] == 0
    assert json.dumps(old_plan, sort_keys=True) == context["plan_json"]
    assert util is context["utility_module"]
    assert str(Path(util.__file__).resolve()) == context["utility_path"]
    assert sha(Path(util.__file__).resolve()) == UTILITY_SHA
    # prepare_storage and clone_planned retain every fresh source/target check.
    # This equality closes the snapshot interval around the original recovery.
    assert json.dumps(expected_snapshot, sort_keys=True) == context["snapshot_json"]
    assert context["result"] is baseline
    assert _parent_result_identity(baseline) == context["result_identity"]
    assert Path(baseline["payload"]) == source_root / "payload"
    assert Path(baseline["receipt_path"]) == source_root / "intake_receipt.json"
    profile = _parent_reuse_profile(source_root, old_plan, baseline, depth)
    assert profile is not None and profile == context["parent_profile"]
    metadata = {key: value for key, value in baseline.items()
                if key not in ("payload", "receipt_path")}
    assert json.dumps(metadata, sort_keys=True, allow_nan=False) == context["metadata_json"]
    result = parse(context["metadata_json"])
    result["payload"] = root / "payload"
    result["receipt_path"] = root / "intake_receipt.json"
    restored = dict(result)
    restored["payload"] = source_root / "payload"
    restored["receipt_path"] = source_root / "intake_receipt.json"
    assert _parent_result_identity(restored) == context["result_identity"]
    cloned_profile = _parent_reuse_profile(root, old_plan, result, depth)
    assert cloned_profile is not None and cloned_profile == profile
    validated = {
        "marker": _PARENT_REUSE_MARKER, "root": str(root), "depth": depth,
        "plan_json": context["plan_json"], "snapshot_json": context["snapshot_json"],
        "utility_path": context["utility_path"], "utility_module": util,
        "result": result, "result_identity": _parent_result_identity(result),
        "parent_profile": cloned_profile,
    }
    # Reuse the unchanged complete root/plan/utility/snapshot/result checks.
    assert _parent_result_or_recover(root, old_plan, util, depth, validated) is result
    return validated


def bind_recursive(directory, payload, plan, util, depth=0, *, validated_parent=None):
    assert 0 <= depth < MAX_CHAIN_DEPTH
    artifact = plan["transport_artifact"]
    evidence = directory / "proof_basis"
    manifest_path = evidence / "artifact_files.json"
    assert sha(manifest_path) == artifact["gate_manifest_sha256"]
    manifest = read_json(manifest_path)
    assert len(manifest) == artifact["gate_manifest_entries"]
    master_path, old_plan_path = evidence / "execution.json", evidence / "source_pins.json"
    assert sha(master_path) == artifact["execution_sha256"] == manifest["execution.json"]
    assert sha(old_plan_path) == artifact["source_plan_sha256"] == manifest["source_pins.json"]
    master, old_plan = read_json(master_path), read_json(old_plan_path)
    input_plan, native_source = batch_context(directory, evidence, manifest, old_plan, master, plan, artifact)
    partition = partition_profile(old_plan, evidence / "inputs")
    parent = _parent_result_or_recover(directory / "parent_intake", input_plan, util, depth, validated_parent)
    parent_modules = parent["modules"]
    assert sha(parent["receipt_path"]) == artifact["baseline_intake_receipt_sha256"]
    assert sha(directory / "parent_intake/modules.json") == artifact["baseline_modules_sha256"]
    assert sha(evidence / "accepted_input_intake_receipt.json") == artifact["baseline_intake_receipt_sha256"]
    assert master["input_intake_receipt_sha256"] == artifact["baseline_intake_receipt_sha256"]
    assert sha(evidence / "accepted_input_modules.json") == artifact["baseline_modules_sha256"]
    assert read_json(evidence / "accepted_input_modules.json") == parent_modules
    assert master["verified_import_bindings"] == parent_modules
    modules = dict(parent_modules)
    assert len(modules) == artifact["baseline_pair_count"]
    assert master["reused_source_object_pairs"] == len(modules) == old_plan["scope"]["reused_pairs"]
    if batch_mode(artifact) == "hosted":
        assert len(modules) == old_plan["transport_artifact"]["accepted_pair_count"]
    else:
        assert len(modules) == old_plan["native_input"]["pairs"]
        outer = read_json(directory / "outer_files.json")
        prefix = artifact["gate_prefix"] + "/"
        native_payload_omissions(manifest, set(outer), prefix, parent_modules)
    order = old_plan["target_order"]
    assert 0 < len(order) <= 1000 and len(order) == len(set(order)) and set(order) == set(old_plan["modules"])
    started = list(master["targets"])
    assert started == order[:len(started)]
    accepted_order = artifact["accepted_target_order"]
    assert accepted_order == order[:len(accepted_order)]
    assert master["completed_targets"] == accepted_order
    assert [name for name in started if master["targets"][name]["status"] == "passed"] == accepted_order
    assert set(artifact["accepted_targets"]) == set(accepted_order)
    if master["status"] == "passed":
        assert accepted_order == order and started == order
        assert master["proof_gate_status"] == "passed"
    restoration = [n for n in order if old_plan["modules"][n]["classification"] == RESTORATION]
    new = [n for n in order if old_plan["modules"][n]["classification"] == NEW]
    literal = [n for n in order if old_plan["modules"][n]["classification"] == LITERAL]
    counts = {
        "modules": len(order), "restoration_modules": len(restoration),
        "new_proof_modules": len(new), "literal_data_modules": len(literal),
        "printed_endpoints": sum(len(old_plan["modules"][n]["endpoints"]) for n in order),
        "restored_endpoints": sum(len(old_plan["modules"][n]["endpoints"]) for n in restoration),
        "new_endpoints": sum(len(old_plan["modules"][n]["endpoints"]) for n in new),
    }
    assert counts == old_plan["target_counts"] == master["proposed_target_counts"]
    assert master["restoration_only_targets"] == restoration
    assert master["new_mathematical_targets"] == new and master["literal_data_targets"] == literal
    ready = set(modules)
    for name in order:
        item = old_plan["modules"][name]
        assert item["module"] == name and name not in ready
        relative_source = "sources/" + name.replace(".", "/") + ".lean"
        source = file_at(evidence / "original_target_sources", relative_source)
        assert sha(source) == item["sha256"] == manifest["payload/" + relative_source]
        assert source.stat().st_size == item["bytes"]
        source_class(item, source, partition)
        assert all(dep in ready for dep in item["imports"] if dep.startswith("P196."))
        ready.add(name)
    previous = {}
    verifier = legacy(Path.cwd().resolve(), plan)
    for index, name in enumerate(accepted_order):
        item, actual = old_plan["modules"][name], master["targets"][name]
        expected = artifact["accepted_targets"][name]
        assert name not in modules
        assert item["sha256"] == actual["source_sha256"] == expected["source_sha256"]
        assert actual["object_sha256"] == expected["object_sha256"]
        assert manifest["payload/lib/" + name.replace(".", "/") + ".olean"] == actual["object_sha256"]
        assert manifest["target-" + str(index) + ".json"] == expected["receipt_sha256"]
        if item["classification"] == RESTORATION:
            assert actual["object_sha256"] == item["expected_restored_object_sha256"]
        entry = {
            "source": "sources/" + name.replace(".", "/") + ".lean",
            "object": "lib/" + name.replace(".", "/") + ".olean",
            "source_sha256": item["sha256"], "object_sha256": actual["object_sha256"],
            "imports": item["imports"], "endpoints": item["endpoints"],
        }
        verifier.verify_target(evidence, index, name, entry, actual, previous, manifest, util)
        assert all(dep in modules for dep in entry["imports"] if dep.startswith("P196."))
        entry["provenance"] = {
            "kind": ("INDIVIDUAL_PASSED_TARGET_FROM_PINNED_NATIVE_BATCH" if native_source is not None
                     else "INDIVIDUAL_PASSED_TARGET_FROM_PINNED_6501_BATCH"),
            "source_commit": artifact["source_commit"],
            "master_sha256": artifact["execution_sha256"],
            "target_receipt_sha256": expected["receipt_sha256"],
            "original_input_map_sha256": artifact["baseline_modules_sha256"],
            "classification": item["classification"],
            "definition_only": item["classification"] == LITERAL,
            "new_mathematical_credit_in_original_batch": item["new_mathematical_credit"],
            "original_source_binding": item,
        }
        if native_source is not None:
            entry["provenance"].update(
                native_run_id=artifact["native_run_id"], source_tree=artifact["source_tree"],
                native_context_sha256=artifact["native_context_sha256"],
                native_source_binding={
                    "base_commit": NATIVE_BASE_COMMIT,
                    "packet_manifest_sha256": artifact["native_source_packet"]["manifest_sha256"],
                    "bundle_sha256": artifact["native_source_packet"]["bundle_sha256"],
                    "delta_sha256": artifact["native_source_packet"]["delta_sha256"],
                },
                publication_commit=artifact.get("publication_commit"),
                native_source_commit_is_not_publication_identity=True)
        modules[name] = entry
        previous[name] = actual["object_sha256"]
    for index, name in enumerate(started):
        path = evidence / ("target-" + str(index) + ".json")
        assert sha(path) == manifest[path.name] and read_json(path) == master["targets"][name]
    assert len(modules) == len(parent_modules) + len(accepted_order) == artifact["accepted_pair_count"]
    for name, binding in modules.items():
        chosen = {}
        for path_key, digest_key in (("source", "source_sha256"), ("object", "object_sha256")):
            path = file_at(payload, binding[path_key])
            if not path.exists():
                assert batch_mode(artifact) == "native" and name in parent_modules
                path = file_at(parent["payload"], binding[path_key])
            assert path.is_file() and not path.is_symlink() and sha(path) == binding[digest_key]
            chosen[path_key] = path
        assert imports(chosen["source"]) == binding["imports"]
        assert all(dep in modules for dep in binding["imports"] if dep.startswith("P196."))
    return modules, master, parent, native_source

def extract(archive_path, original, plan):
    accepted = plan["transport_artifact"]
    assert archive_path.is_file()
    assert archive_path.stat().st_size == accepted["bytes"] and sha(archive_path) == accepted["sha256"]
    original.mkdir()
    inventory = {}
    with zipfile.ZipFile(archive_path) as archive:
        infos = archive.infolist()
        names = [info.filename for info in infos]
        assert len(names) == len(set(names)) <= 10000
        assert sum(info.file_size for info in infos) <= 2 * 1024**3
        for info in infos:
            relative(info.filename)
            assert not info.is_dir() and stat.S_ISREG(info.external_attr >> 16)
            assert not (info.flag_bits & 1)
            assert 0 <= info.file_size <= 1024**3
        name_set = set(names)
        for name in names:
            assert not any(p.as_posix() in name_set for p in PurePosixPath(name).parents if p.as_posix() != ".")
        raw = archive.read(accepted["gate_manifest"])
        assert hashlib.sha256(raw).hexdigest() == accepted["gate_manifest_sha256"]
        manifest = parse(raw)
        assert len(manifest) == accepted["gate_manifest_entries"]
        assert 1 <= len(manifest) <= 10000
        prefix = accepted["gate_prefix"] + "/"
        expected = {prefix + relative(name).as_posix(): digest for name, digest in manifest.items()}
        assert all(re.fullmatch(r"[0-9a-f]{64}", digest) for digest in expected.values())
        expected[accepted["gate_manifest"]] = accepted["gate_manifest_sha256"]
        present = {name for name in names if name.startswith(prefix)}
        if batch_mode(accepted) == "hosted":
            assert present == set(expected)
        else:
            assert accepted["gate_manifest"] == prefix + "artifact_files.json"
            assert present <= set(expected) and accepted["gate_manifest"] in present
            parent_map_name = prefix + "accepted_input_modules.json"
            assert parent_map_name in present
            raw_parent_map = archive.read(parent_map_name)
            assert hashlib.sha256(raw_parent_map).hexdigest() == accepted["baseline_modules_sha256"]
            native_payload_omissions(manifest, set(names), prefix, parse(raw_parent_map))
            source_prefix = accepted["native_source_packet"]["prefix"] + "/"
            assert not source_prefix.startswith(prefix) and not prefix.startswith(source_prefix)
            assert {name for name in names if name.startswith(source_prefix)} == {
                source_prefix + "manifest.json", source_prefix + "native_source.bundle",
                source_prefix + "source_delta.zip",
            }
        for info in infos:
            target = file_at(original, info.filename)
            target.parent.mkdir(parents=True, exist_ok=True)
            digest, size = hashlib.sha256(), 0
            with archive.open(info) as source, target.open("xb") as output:
                for block in iter(lambda: source.read(1048576), b""):
                    output.write(block); digest.update(block); size += len(block)
            assert size == info.file_size
            value = digest.hexdigest()
            if info.filename in expected:
                assert value == expected[info.filename]
            target.chmod(0o444)
            inventory[info.filename] = {"bytes": size, "sha256": value}
    assert sha(archive_path) == accepted["sha256"]
    return inventory

def verify_evidence(directory, expected_sha):
    manifest_path = directory / "files.json"
    assert sha(manifest_path) == expected_sha
    manifest = read_json(manifest_path)
    assert isinstance(manifest, dict)
    actual = {p.relative_to(directory).as_posix() for p in directory.rglob("*") if p.is_file()}
    assert actual == set(manifest) | {"files.json"}
    for name, binding in manifest.items():
        path = file_at(directory, name)
        assert path.is_file() and not path.is_symlink()
        assert path.stat().st_size == binding["bytes"] and sha(path) == binding["sha256"]
    return manifest

def verify_result(directory, plan, util, depth, receipt, *, validated_parent=None):
    assert 0 <= depth < MAX_CHAIN_DEPTH
    assert plan["intake_path"] == SELF_PATH and plan["intake_sha256"] == sha(__file__)
    directory = Path(directory)
    assert receipt["schema"] == RECEIPT_SCHEMA and "chain_length" not in receipt
    assert receipt["status"] == INTAKE_STATUS
    assert receipt["artifact"] == plan["transport_artifact"]
    assert receipt["compilers_invoked"] == receipt["checkers_invoked"] == receipt["graph_queries_invoked"] == 0
    assert receipt["source_plan_sha256"] == sha(directory / "source_pins.json")
    assert read_json(directory / "source_pins.json") == plan
    verify_evidence(directory / "proof_basis", receipt["proof_basis_manifest_sha256"])
    assert sha(directory / "outer_files.json") == receipt["outer_files_sha256"]
    modules, master, parent, native_source = bind_recursive(
        directory, directory / "payload", plan, util, depth, validated_parent=validated_parent)
    if native_source is None:
        assert receipt["native_source_verification"] is None
    else:
        assert receipt["native_source_verification"]["binding"] == native_source["binding"]
        assert all(command["exit_code"] == 0 for command in receipt["native_source_verification"]["observation"]["commands"])
    assert read_json(directory / "modules.json") == modules
    assert sha(directory / "modules.json") == receipt["modules_sha256"]
    assert receipt["pairs"] == len(modules)
    assert receipt["accepted_target_count"] == len(master["completed_targets"])
    assert receipt["reused_existing_pair_count"] == len(parent["modules"])
    assert receipt["parent_intake_receipt_sha256"] == sha(parent["receipt_path"])
    ancestry = continued_ancestry(parent, depth)
    assert receipt["ancestry"] == ancestry
    verify_storage(directory, plan, modules, receipt)
    expected = {binding[key] for binding in modules.values() for key in ("source", "object")}
    assert {p.relative_to(directory / "payload").as_posix() for p in (directory / "payload").rglob("*") if p.is_file()} == expected
    return {"modules": modules, "payload": directory / "payload", "receipt": receipt,
            "receipt_path": directory / "intake_receipt.json", "master": master,
            "forest_ancestry": ancestry, "original_cohort_receipts": parent["original_cohort_receipts"]}

def recovered(directory, plan, util, depth=0):
    """Only the original saved final receipt is accepted by the public recovery API."""
    if not __debug__:
        raise RuntimeError("Python optimization is not permitted.")
    return verify_result(directory, plan, util, depth, read_json(Path(directory) / "intake_receipt.json"))

def copy_evidence(source, target, storage):
    return materialize_planned(source, target, storage)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True)
    parser.add_argument("--out", required=True)
    parser.add_argument("--pins", required=True)
    parser.add_argument("--pins-sha256", required=True)
    parser.add_argument("--parent-intake", help="Optional exact external parent for a thin native result ZIP")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Python optimization is not permitted.")
    repo = Path.cwd().resolve()
    out = Path(args.out).absolute()
    assert not os.path.lexists(out), "Preserve every earlier intake."
    out.mkdir(parents=True)
    receipt = out / "intake_receipt.json"
    record = {"schema": RECEIPT_SCHEMA, "status": "starting", "compilers_invoked": 0,
              "checkers_invoked": 0, "graph_queries_invoked": 0}
    storage = None
    atomic(receipt, record)
    try:
        pins = Path(args.pins).resolve()
        assert sha(pins) == args.pins_sha256
        plan = read_json(pins)
        assert plan["intake_path"] == SELF_PATH and sha(__file__) == plan["intake_sha256"]
        assert batch_mode(plan["transport_artifact"]) == "native"
        storage_policy(plan)
        assert re.fullmatch(r"[0-9a-f]{64}", args.pins_sha256)
        assert plan["limits"] in (HOSTED_LIMITS, NATIVE_LIMITS)
        util = utility(repo, plan)
        shutil.copyfile(pins, out / "source_pins.json")
        record.update(source_plan_sha256=sha(pins), artifact=plan["transport_artifact"],
                      intake_execution="LOCAL_METADATA_AND_GIT_VALIDATION_ONLY",
                      source_batch_mode=batch_mode(plan["transport_artifact"]))
        atomic(receipt, record)
        _progress("before_extract")
        inventory = extract(Path(args.artifact).resolve(), out / "original", plan)
        _progress("after_extract")
        atomic(out / "outer_files.json", inventory)
        artifact = plan["transport_artifact"]
        parent_gate = file_at(out / "original", artifact["gate_prefix"])
        old_plan = read_json(parent_gate / "source_pins.json")
        assert sha(parent_gate / "source_pins.json") == artifact["source_plan_sha256"]
        if batch_mode(artifact) == "native":
            input_plan_path = parent_gate / "accepted_input_source_pins.json"
            assert sha(input_plan_path) == artifact["baseline_source_plan_sha256"]
            input_plan = read_json(input_plan_path)
            if args.parent_intake:
                assert artifact.get("baseline_intake_prefix") is None
                incoming = Path(args.parent_intake).resolve()
                assert not out.resolve().is_relative_to(incoming)
                assert not incoming.is_relative_to(out.resolve())
            else:
                incoming = file_at(out / "original", artifact["baseline_intake_prefix"])
            source_packet = file_at(out / "original", artifact["native_source_packet"]["prefix"])
            # The exact source packet is materialized only after the complete storage preflight.
        else:
            assert args.parent_intake is None, "Hosted ancestry transport remains unchanged."
            input_plan = old_plan
            incoming = file_at(out / "original", artifact["baseline_intake_prefix"])
        _progress("before_original_parent_recovery")
        baseline, original_context = _recover_original_parent_context(incoming, input_plan, util, 0)
        _progress("after_original_parent_recovery")
        assert sha(baseline["receipt_path"]) == artifact["baseline_intake_receipt_sha256"]
        assert sha(incoming / "modules.json") == artifact["baseline_modules_sha256"]
        assert len(baseline["modules"]) == artifact["baseline_pair_count"]
        continued_ancestry(baseline, 0)
        _progress("before_storage_preflight")
        storage = prepare_storage(out, incoming, source_packet, parent_gate, old_plan, baseline, artifact, plan)
        _progress("after_storage_preflight")
        _progress("before_source_clone")
        clone_planned(source_packet, out / "native_source", storage["record"]["snapshots"]["native_source"], storage)
        _progress("after_source_clone")
        _progress("before_parent_clone")
        clone_planned(incoming, out / "parent_intake", storage["record"]["snapshots"]["parent_intake"], storage)
        _progress("after_parent_clone")
        _progress("before_cloned_parent_recovery")
        validated_parent = _cloned_parent_context(
            out / "parent_intake", input_plan, util, 0, storage["record"]["snapshots"]["parent_intake"],
            incoming, baseline, original_context)
        _progress("after_cloned_parent_recovery")
        basis = out / "proof_basis"
        basis.mkdir()
        basis_files = {}
        for source in sorted(parent_gate.iterdir()):
            if source.is_file() and source.suffix in (".json", ".log", ".lean", ".py"):
                assert source.name != "files.json"
                basis_files[source.name] = copy_evidence(source, basis / source.name, storage)
        gate_manifest = read_json(parent_gate / "artifact_files.json")
        # Preserve frozen source-review inputs without treating them as proof results.
        for source in sorted((parent_gate / "inputs").rglob("*")):
            if source.is_file():
                relative_input = source.relative_to(parent_gate).as_posix()
                basis_files[relative_input] = copy_evidence(source, file_at(basis, relative_input), storage)
                assert sha(source) == gate_manifest[relative_input]
        accepted_names = set(artifact["accepted_target_order"])
        unaccepted_objects = {}
        for name in old_plan["target_order"]:
            relative_source = "sources/" + name.replace(".", "/") + ".lean"
            source = file_at(parent_gate / "payload", relative_source)
            destination = "original_target_sources/" + relative_source
            basis_files[destination] = copy_evidence(source, file_at(basis, destination), storage)
            assert sha(source) == gate_manifest["payload/" + relative_source]
            relative_object = "lib/" + name.replace(".", "/") + ".olean"
            obj = file_at(parent_gate / "payload", relative_object)
            if name not in accepted_names and obj.exists():
                assert sha(obj) == gate_manifest["payload/" + relative_object]
                destination = "unaccepted_objects/" + relative_object
                basis_files[destination] = copy_evidence(obj, file_at(basis, destination), storage)
                unaccepted_objects[name] = {"sha256": sha(obj), "reused_as_import": False}
        atomic(basis / "files.json", basis_files)
        record["proof_basis_manifest_sha256"] = sha(basis / "files.json")
        _progress("before_current_binding")
        modules, master, parent, native_source = bind_recursive(
            out, parent_gate / "payload", plan, util, validated_parent=validated_parent)
        _progress("after_current_binding")
        payload = out / "payload"
        payload.mkdir()
        for binding in modules.values():
            for path_key, digest_key in (("source", "source_sha256"), ("object", "object_sha256")):
                source = file_at(parent_gate / "payload", binding[path_key])
                if not source.exists():
                    assert batch_mode(artifact) == "native" and binding["source"] in {
                        old["source"] for old in baseline["modules"].values()
                    }
                    source = file_at(baseline["payload"], binding[path_key])
                target = file_at(payload, binding[path_key])
                copy_evidence(source, target, storage)
                assert sha(target) == binding[digest_key]
        atomic(out / "modules.json", modules)
        storage_receipt_sha256 = finish_storage(storage)
        record.update(
            status=INTAKE_STATUS,
            native_source_verification=native_source,
            pairs=len(modules), accepted_target_count=len(master["completed_targets"]),
            reused_existing_pair_count=len(parent["modules"]), parent_master_status=master["status"],
            modules_sha256=sha(out / "modules.json"), outer_files_sha256=sha(out / "outer_files.json"),
            parent_intake_receipt_sha256=sha(parent["receipt_path"]),
            ancestry=continued_ancestry(parent, 0), storage_receipt_sha256=storage_receipt_sha256,
            all_original_bytes_unchanged=True, ancestor_extraction_required=False,
            unaccepted_objects_preserved_but_excluded=unaccepted_objects,
            new_mathematical_results_in_this_intake=0)
        _progress("before_final_verification")
        verify_result(out, plan, util, 0, record, validated_parent=validated_parent)
        _progress("after_final_verification")
        assert sha(Path(args.artifact).resolve()) == artifact["sha256"]
        assert sha(__file__) == plan["intake_sha256"]
        assert sha(pins) == args.pins_sha256 == sha(out / "source_pins.json")
    except BaseException as error:
        record.update(status="failed", error=repr(error), traceback=traceback.format_exc())
        raise
    finally:
        if storage is not None and not storage["journal"].closed:
            storage["journal"].close()
        atomic(receipt, record)
        print(json.dumps({"status": record["status"], "receipt": str(receipt),
                          "pairs": record.get("pairs")}, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
