#!/usr/bin/env python3
"""Native result intake after a fixed reviewed multi-parent fan-in; metadata only.

Original source/Git/target/axiom validation is retained from b00. Original
cohort receipts remain separate; no fictitious serial chain or union master.
"""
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

HOSTED_RECURSIVE_INTAKE_SHA = "b42ccff9cbb2b3fc2463314415a07d2138947e0c499bfa3d3e12c6772931277e"
NATIVE_GATE_SHA = "b9fc2db1abbc97cfcd95569bd1981a8cb8ca8692d625b43df3d1703b0fedcbc5"
NATIVE_BASE_COMMIT = "d788998ed6ac44d7ec5c3549ab48990e47ec417d"
NATIVE_SCHEMA = "e8-native-prefix-certificate-gate-v1"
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
INTAKE_STATUS = "EXACT_NATIVE_RESULTS_AFTER_REVIEWED_FANIN_RESTORED_NO_PROOF_EXECUTION"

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


AFTER_FANIN_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_after_fanin.py"
ORIGINAL_NATIVE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_targets.py"
ORIGINAL_NATIVE_SHA = "b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d"
ORIGINAL_NATIVE_BYTES = 49311
FANIN_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_d4_fanin.py"
FANIN_SHA = "1ecad6b7d83448c5185b0948ba10ea759337789564cb248c7948e63ccecb14fb"
FANIN_BYTES = 65546
FANIN_STATUS = "EXACT_MULTIPARENT_D3_D4_BINDINGS_RESTORED_NO_PROOF_EXECUTION"
FOREST_SCHEMA = "e8-native-after-fanin-forest-v1"
PLAN_SCHEMA = "e8-native-after-fanin-intake-plan-v1"
RECEIPT_SCHEMA = "e8-native-after-fanin-intake-receipt-v1"
STORAGE_MODE = "IMMUTABLE_READONLY_HARDLINK_OR_EXACT_COPY"
MINIMUM_FREE_FLOOR = 256 * 1024**2

def runtime_guard():
    if not __debug__ or sys.flags.optimize:
        raise RuntimeError("Python optimization is forbidden; original validators use assertions.")

def fixed_fanin(repo):
    """Load only the independently reviewed source; no original intake is invoked here."""
    runtime_guard()
    repo = Path(repo).resolve()
    path = file_at(repo, FANIN_PATH)
    assert path.is_file() and not path.is_symlink()
    assert path.stat().st_size == FANIN_BYTES and sha(path) == FANIN_SHA
    original = file_at(repo, ORIGINAL_NATIVE_PATH)
    assert original.is_file() and not original.is_symlink()
    assert original.stat().st_size == ORIGINAL_NATIVE_BYTES and sha(original) == ORIGINAL_NATIVE_SHA
    spec = importlib.util.spec_from_file_location("fixed_reviewed_d4_fanin_for_native_continuation", path)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    return helper

def controls(repo, plan):
    runtime_guard()
    helper = fixed_fanin(repo)
    assert plan["schema"] == PLAN_SCHEMA
    assert plan["intake_path"] == AFTER_FANIN_PATH and plan["intake_sha256"] == sha(__file__)
    assert sha(file_at(repo, AFTER_FANIN_PATH)) == plan["intake_sha256"]
    assert plan["original_native_intake"] == {
        "path": ORIGINAL_NATIVE_PATH, "sha256": ORIGINAL_NATIVE_SHA, "bytes": ORIGINAL_NATIVE_BYTES}
    assert plan["fanin_intake"] == {"path": FANIN_PATH, "sha256": FANIN_SHA, "bytes": FANIN_BYTES}
    assert plan["runtime"] == helper.RUNTIME
    assert helper.encoded(plan["limits"]) == helper.encoded(NATIVE_LIMITS) == helper.encoded(helper.LIMITS)
    assert plan["utility_path"] == helper.UTILITY_PATH and plan["utility_sha256"] == UTILITY_SHA
    assert plan["legacy_intake_path"] == helper.LEGACY_PATH and plan["legacy_intake_sha256"] == LEGACY_SHA
    assert sha(file_at(repo, plan["utility_path"])) == UTILITY_SHA
    assert sha(file_at(repo, plan["legacy_intake_path"])) == LEGACY_SHA
    assert plan["ancestry_policy"] == {
        "schema": FOREST_SCHEMA, "maximum_branch_depth": MAX_CHAIN_DEPTH,
        "anchor_intake_sha256": FANIN_SHA,
        "native_result_edges_are_original": True,
        "synthetic_serial_chain_length": False}
    artifact = plan["transport_artifact"]
    assert batch_mode(artifact) == "native" and artifact.get("baseline_intake_prefix") is None
    policy = plan["storage"]
    assert set(policy) == {"mode", "maximum_copy_bytes", "minimum_free_after_bytes", "maximum_metadata_bytes"}
    assert policy["mode"] == STORAGE_MODE
    for key in ("maximum_copy_bytes", "minimum_free_after_bytes", "maximum_metadata_bytes"):
        assert type(policy[key]) is int and policy[key] >= 0
    assert policy["minimum_free_after_bytes"] >= MINIMUM_FREE_FLOOR
    assert policy["maximum_metadata_bytes"] >= 16 * 1024**2
    return helper

def intake_identity(directory, result):
    directory = Path(directory)
    assert result["receipt_path"] == directory / "intake_receipt.json"
    return {"pairs": len(result["modules"]),
            "source_plan_sha256": sha(directory / "source_pins.json"),
            "intake_receipt_sha256": sha(result["receipt_path"]),
            "modules_sha256": sha(directory / "modules.json")}

def original_forest(directory, plan, result):
    """Derive an explicit forest from validated original receipts, never a default depth."""
    directory = Path(directory)
    assert result["receipt"]["schema"] == "e8-native-d3-d4-fanin-receipt-v1"
    assert result["receipt"]["status"] == FANIN_STATUS
    assert "chain_length" not in result["receipt"] and "master" not in result
    original_parent = directory / "provenance/common_parent"
    parent_receipt = read_json(original_parent / "intake_receipt.json")
    assert sha(original_parent / "intake_receipt.json") == plan["common_parent"]["intake_receipt_sha256"]
    parent_depth = parent_receipt["chain_length"]
    assert type(parent_depth) is int and 1 <= parent_depth <= MAX_CHAIN_DEPTH
    cohorts = result["original_cohort_receipts"]
    assert [c["id"] for c in cohorts] == [c["id"] for c in plan["cohorts"]]
    assert cohorts and len({c["id"] for c in cohorts}) == len(cohorts)
    depths = [parent_depth]
    for configured, cohort in zip(plan["cohorts"], cohorts):
        assert cohort["original_intake"] == configured["intake"]
        original_receipt = directory / "provenance/cohorts" / cohort["id"] / "intake_receipt.json"
        assert sha(original_receipt) == cohort["original_intake"]["intake_receipt_sha256"]
        actual = read_json(original_receipt)
        depth = actual["chain_length"]
        assert type(depth) is int and 1 <= depth <= MAX_CHAIN_DEPTH
        assert depth == cohort["original_chain_length"] == parent_depth + 1
        depths.append(depth)
    maximum = max(depths)
    return {
        "schema": FOREST_SCHEMA,
        "topology": "ONE_ORIGINAL_REVIEWED_FANIN_THEN_ORIGINAL_NATIVE_RESULT_EDGES",
        "fanin_anchor": {
            "intake": intake_identity(directory, result),
            "intake_helper": {"path": FANIN_PATH, "sha256": FANIN_SHA, "bytes": FANIN_BYTES},
            "original_common_parent": plan["common_parent"],
            "original_common_parent_chain_length": parent_depth,
            "original_cohorts": cohorts,
            "original_shared_source": plan["shared_source"]},
        "maximum_original_branch_depth": maximum,
        "original_native_results_after_fanin": [],
        "after_fanin_result_edges": 0,
        "maximum_branch_depth": maximum,
        "maximum_branch_depth_limit": MAX_CHAIN_DEPTH,
        "synthetic_master_created": False,
        "original_receipt_bytes_rewritten": False,
    }

def native_result_forest(directory, parent, master, artifact):
    forest = parent["forest_ancestry"]
    assert forest["schema"] == FOREST_SCHEMA
    assert forest["maximum_branch_depth_limit"] == MAX_CHAIN_DEPTH
    assert forest["synthetic_master_created"] is False and forest["original_receipt_bytes_rewritten"] is False
    previous = forest["original_native_results_after_fanin"]
    assert type(forest["maximum_original_branch_depth"]) is int
    assert type(forest["after_fanin_result_edges"]) is int
    assert forest["after_fanin_result_edges"] == len(previous)
    assert forest["maximum_branch_depth"] == forest["maximum_original_branch_depth"] + len(previous)
    assert master["schema"] == NATIVE_SCHEMA and master["execution_mode"] == "native"
    assert master["status"] in ("passed", "failed")
    old_runs = {c["native_run_id"] for c in forest["fanin_anchor"]["original_cohorts"]}
    old_runs.update(item["native_run_id"] for item in previous)
    assert master["native_run_id"] not in old_runs, "An original native result cannot be counted twice."
    source_plan = read_json(Path(parent["receipt_path"]).parent / "source_pins.json")
    assert source_plan["intake_sha256"] in (FANIN_SHA, sha(__file__))
    contract = {
        "pairs": artifact["baseline_pair_count"],
        "source_plan_sha256": artifact["baseline_source_plan_sha256"],
        "intake_receipt_sha256": artifact["baseline_intake_receipt_sha256"],
        "modules_sha256": artifact["baseline_modules_sha256"],
    }
    assert master["native_input_contract"] == contract == intake_identity(Path(parent["receipt_path"]).parent, parent)
    order = read_json(Path(directory) / "proof_basis/source_pins.json")["target_order"]
    completed, started = master["completed_targets"], list(master["targets"])
    assert completed == artifact["accepted_target_order"]
    assert started == order[:len(started)] and completed == order[:len(completed)]
    edge = {
        "schema": NATIVE_SCHEMA, "native_run_id": master["native_run_id"],
        "source_commit": artifact["source_commit"], "source_tree": artifact["source_tree"],
        "original_source_plan_sha256": artifact["source_plan_sha256"],
        "original_context_sha256": artifact["native_context_sha256"],
        "original_master_sha256": artifact["execution_sha256"],
        "original_result_archive_sha256": artifact["sha256"],
        "original_result_archive_bytes": artifact["bytes"],
        "original_master_status": master["status"],
        "original_input": contract,
        "original_target_order": order,
        "original_completed_targets": completed,
        "original_nonpassed_started_targets": [n for n in started if n not in completed],
        "original_unstarted_targets": order[len(started):],
        "original_failed_and_skipped_evidence_preserved": True,
    }
    result = dict(forest)
    result["original_native_results_after_fanin"] = previous + [edge]
    result["after_fanin_result_edges"] = len(previous) + 1
    result["maximum_branch_depth"] = forest["maximum_original_branch_depth"] + len(previous) + 1
    assert 1 <= result["maximum_branch_depth"] <= MAX_CHAIN_DEPTH, "Inherited original depth plus new ancestry exceeds 64."
    return result

def parent_recovered(directory, old_plan, util, depth):
    runtime_guard()
    assert type(depth) is int and 0 <= depth < MAX_CHAIN_DEPTH
    repo = Path.cwd().resolve()
    helper_path = file_at(repo, old_plan["intake_path"])
    helper_sha = sha(helper_path)
    assert helper_sha == old_plan["intake_sha256"]
    if helper_sha == FANIN_SHA:
        assert old_plan["intake_path"] == FANIN_PATH
        helper = fixed_fanin(repo)
        result = helper.recovered(directory, old_plan, util)
        result = dict(result)
        result["forest_ancestry"] = original_forest(directory, old_plan, result)
        assert result["forest_ancestry"]["maximum_branch_depth"] + depth + 1 <= MAX_CHAIN_DEPTH
        return result
    assert helper_sha == sha(__file__) and old_plan["intake_path"] == AFTER_FANIN_PATH, \
        "Unknown parent format; a separate reviewed source version is required."
    return recovered(directory, old_plan, util, depth + 1)


def source_class(item, source):
    text = Path(source).read_text()
    assert imports(source) == item["imports"]
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b", text)
    assert len(item["endpoints"]) == len(set(item["endpoints"]))
    kind = item["classification"]
    assert kind in (RESTORATION, NEW, LITERAL)
    if kind == LITERAL:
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

def bind_recursive(directory, payload, plan, util, depth=0):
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
    parent = parent_recovered(directory / "parent_intake", input_plan, util, depth)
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
        source_class(item, source)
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

def archive_storage_preflight(archive_path, incoming, parent_snapshot, parent_modules, pins, out, plan, helper):
    """Bound extraction plus all inherited copying before any large output write."""
    archive_path, incoming, out = Path(archive_path), Path(incoming), Path(out)
    artifact, policy = plan["transport_artifact"], plan["storage"]
    assert archive_path.is_file() and not archive_path.is_symlink()
    assert archive_path.stat().st_size == artifact["bytes"] and sha(archive_path) == artifact["sha256"]
    fs = os.statvfs(out)
    block, device = max(4096, fs.f_frsize), out.stat().st_dev
    def rounded(size):
        return ((size + block - 1) // block) * block
    with zipfile.ZipFile(archive_path) as archive:
        infos = archive.infolist()
        assert 0 < len(infos) <= 10000
        assert len({i.filename for i in infos}) == len(infos)
        for info in infos:
            relative(info.filename)
            assert not info.is_dir() and stat.S_ISREG(info.external_attr >> 16)
            assert not (info.flag_bits & 1) and 0 <= info.file_size <= 1024**3
        expanded = sum(i.file_size for i in infos)
        assert expanded <= 2 * 1024**3
        extraction_allocation = sum(rounded(i.file_size) for i in infos)
        archive_paths = [i.filename for i in infos]
    parent_copy_bytes = parent_copy_allocation = parent_link_files = 0
    for name, binding in parent_snapshot["files"].items():
        if helper.immutable_link_possible(file_at(incoming, name), binding, device):
            parent_link_files += 1
        else:
            parent_copy_bytes += binding["bytes"]
            parent_copy_allocation += rounded(binding["bytes"])
    payload_paths = {b[k] for b in parent_modules.values() for k in ("source", "object")}
    assert len(payload_paths) == 2 * len(parent_modules)
    payload_copy_bytes = payload_copy_allocation = payload_link_files = 0
    for name in payload_paths:
        binding = parent_snapshot["files"]["payload/" + name]
        if helper.immutable_link_possible(file_at(incoming / "payload", name), binding, device):
            payload_link_files += 1
        else:
            payload_copy_bytes += binding["bytes"]
            payload_copy_allocation += rounded(binding["bytes"])
    # All new proof-basis/source-packet/payload materializations originate in
    # this same fresh extraction and are read-only; no writable original is changed.
    actions_bound = len(parent_snapshot["files"]) + len(payload_paths) + 4 * len(infos) + 64
    directory_bound = len(parent_snapshot["directories"]) + 128
    directory_bound += sum(len(PurePosixPath(p).parents) for p in archive_paths) * 4
    directory_bound += sum(len(PurePosixPath(p).parents) for p in payload_paths)
    path_bytes = sum(len(p.encode("utf-8")) for p in archive_paths)
    snapshot_bytes = len(helper.encoded(parent_snapshot))
    map_bytes = (incoming / "modules.json").stat().st_size
    metadata_minimum = (
        4 * snapshot_bytes + 4 * map_bytes + 4 * Path(pins).stat().st_size
        + 8 * path_bytes + actions_bound * 2048 + directory_bound * block + 16 * 1024**2)
    assert policy["maximum_metadata_bytes"] >= metadata_minimum, "Explicit metadata bound is insufficient."
    exact_copy_bound = expanded + parent_copy_bytes + payload_copy_bytes
    assert exact_copy_bound <= policy["maximum_copy_bytes"], "Explicit extraction/copy-byte budget exceeded."
    allocation = extraction_allocation + parent_copy_allocation + payload_copy_allocation
    needed = allocation + policy["maximum_metadata_bytes"] + policy["minimum_free_after_bytes"]
    free = shutil.disk_usage(out).free
    assert free >= needed, "Insufficient fresh space; no full copy before deduplication is permitted."
    new_inode_bound = actions_bound - parent_link_files - payload_link_files + directory_bound + 128
    if fs.f_files:
        assert fs.f_favail >= new_inode_bound, "Insufficient free inodes."
    return {
        "schema": "e8-native-after-fanin-storage-preflight-v1", "mode": STORAGE_MODE,
        "archive_sha256": artifact["sha256"], "archive_bytes": artifact["bytes"],
        "archive_members": len(infos), "archive_uncompressed_bytes": expanded,
        "archive_allocation_bound": extraction_allocation,
        "original_parent_files": len(parent_snapshot["files"]),
        "original_parent_directories": len(parent_snapshot["directories"]),
        "parent_immutable_link_files": parent_link_files,
        "parent_exact_copy_bytes": parent_copy_bytes,
        "inherited_payload_immutable_link_files": payload_link_files,
        "inherited_payload_exact_copy_bytes": payload_copy_bytes,
        "extraction_and_exact_copy_bytes_bound": exact_copy_bound,
        "metadata_minimum_bytes": metadata_minimum,
        "metadata_allocation_budget_bytes": policy["maximum_metadata_bytes"],
        "new_inode_bound": new_inode_bound, "file_actions_bound": actions_bound,
        "required_free_bytes": needed, "free_bytes_observed": free,
        "minimum_free_after_bytes": policy["minimum_free_after_bytes"],
        "original_parent_tree_fully_preserved": True,
        "original_files_modified": False,
    }

def materialize_planned(source, target, helper, journal, state, policy):
    source, target = Path(source), Path(target)
    assert source.is_file() and not source.is_symlink()
    before = source.lstat()
    binding = {"bytes": before.st_size, "sha256": sha(source), "mode": stat.S_IMODE(before.st_mode)}
    assert not (binding["mode"] & 0o7000)
    link = helper.immutable_link_possible(source, binding, state["device"])
    if not link:
        assert state["copied_bytes"] + binding["bytes"] <= policy["maximum_copy_bytes"]
    method = helper.materialize_file(source, target, binding, journal, policy["minimum_free_after_bytes"])
    assert (method == "FRESH_IMMUTABLE_HARDLINK") == link
    state["methods"][method] += 1
    if method == "FRESH_EXACT_COPY":
        state["copied_bytes"] += binding["bytes"]
    return {"bytes": binding["bytes"], "sha256": binding["sha256"]}

def output_snapshot(directory, helper):
    snapshot = helper.tree_snapshot(directory)
    for name in ("intake_receipt.json", "output_files.json"):
        snapshot["files"].pop(name, None)
    return snapshot

def verify_storage(directory, plan, modules, receipt, helper):
    directory = Path(directory)
    assert {p.name for p in directory.iterdir()} == {
        "source_pins.json", "intake_receipt.json", "modules.json", "outer_files.json",
        "storage_plan.json", "storage_receipt.json", "storage_journal.jsonl",
        "parent_snapshot.json", "output_files.json", "original", "payload",
        "proof_basis", "parent_intake", "native_source"}
    assert receipt["all_original_bytes_unchanged"] is True
    assert receipt["all_original_receipt_bytes_preserved"] is True
    assert receipt["original_parent_tree_fully_preserved"] is True
    parent_snapshot = read_json(directory / "parent_snapshot.json")
    assert sha(directory / "parent_snapshot.json") == receipt["parent_snapshot_sha256"]
    assert helper.tree_snapshot(directory / "parent_intake") == parent_snapshot
    stored = read_json(directory / "storage_receipt.json")
    assert sha(directory / "storage_receipt.json") == receipt["storage_receipt_sha256"]
    assert stored["status"] == "COMPLETE_ORIGINAL_PARENT_AND_RESULT_PRESERVED"
    assert stored["original_files_modified"] is False and stored["omitted_original_files"] == 0
    assert stored["preflight_sha256"] == sha(directory / "storage_plan.json")
    assert stored["journal_sha256"] == sha(directory / "storage_journal.jsonl")
    preflight = read_json(directory / "storage_plan.json")
    policy = plan["storage"]
    assert preflight["mode"] == stored["mode"] == policy["mode"] == STORAGE_MODE
    assert preflight["archive_sha256"] == plan["transport_artifact"]["sha256"]
    assert preflight["archive_bytes"] == plan["transport_artifact"]["bytes"]
    assert stored["extracted_bytes"] == preflight["archive_uncompressed_bytes"]
    assert stored["extracted_bytes"] + stored["exact_copy_bytes"] <= policy["maximum_copy_bytes"]
    assert stored["free_bytes_after"] >= policy["minimum_free_after_bytes"]
    snapshot = read_json(directory / "output_files.json")
    assert sha(directory / "output_files.json") == receipt["output_files_sha256"]
    assert output_snapshot(directory, helper) == snapshot
    outer = read_json(directory / "outer_files.json")
    original_names = {n[len("original/"):] for n in snapshot["files"] if n.startswith("original/")}
    assert original_names == set(outer)
    for name, identity in outer.items():
        stored_original = snapshot["files"]["original/" + name]
        assert identity == {k: stored_original[k] for k in ("bytes", "sha256")}
        assert stored_original["mode"] == 0o444
    excluded = ("parent_intake/", "original/", "native_source/", "proof_basis/", "payload/")
    own_metadata_bytes = sum(p.stat().st_size for p in directory.rglob("*")
                             if p.is_file() and p.relative_to(directory).as_posix() != "intake_receipt.json"
                             and not p.relative_to(directory).as_posix().startswith(excluded))
    own_metadata_bytes += len(helper.encoded(receipt))
    assert own_metadata_bytes <= policy["maximum_metadata_bytes"], "Final metadata exceeded its explicit budget."
    expected = {"parent_intake/" + n for n in parent_snapshot["files"]}
    expected |= {"native_source/" + n for n in ("manifest.json", "native_source.bundle", "source_delta.zip")}
    expected |= {"proof_basis/" + n for n in read_json(directory / "proof_basis/files.json")}
    expected |= {"payload/" + b[k] for b in modules.values() for k in ("source", "object")}
    observed, counts, copied = set(), {"FRESH_IMMUTABLE_HARDLINK": 0, "FRESH_EXACT_COPY": 0}, 0
    recorded_root = Path(stored["original_output_root"])
    assert recorded_root.is_absolute()
    with (directory / "storage_journal.jsonl").open("r", encoding="utf-8") as stream:
        for line in stream:
            entry = parse(line)
            assert set(entry) == {"source", "target", "method", "bytes", "sha256", "mode"}
            target = Path(entry["target"])
            assert target.is_absolute() and target.is_relative_to(recorded_root)
            relative_target = target.relative_to(recorded_root).as_posix()
            relative(relative_target)
            assert relative_target not in observed and relative_target in expected
            observed.add(relative_target)
            identity = snapshot["files"][relative_target]
            assert identity == {key: entry[key] for key in ("bytes", "sha256", "mode")}
            method = entry["method"]
            assert method in counts
            if method == "FRESH_IMMUTABLE_HARDLINK":
                assert not (entry["mode"] & 0o222), "Writable original inode was linked."
            else:
                copied += entry["bytes"]
            counts[method] += 1
    assert observed == expected and counts == stored["methods"] and copied == stored["exact_copy_bytes"]
    assert not receipt["original_files_chmodded"]

def verify_restored(directory, plan, util, receipt, depth=0):
    """Validate a proposed receipt before writing success, or an original completed receipt."""
    runtime_guard()
    assert type(depth) is int and 0 <= depth < MAX_CHAIN_DEPTH
    helper = controls(Path.cwd().resolve(), plan)
    directory = helper.canonical_root(directory)
    assert receipt["schema"] == RECEIPT_SCHEMA and receipt["status"] == INTAKE_STATUS
    assert "chain_length" not in receipt, "A multi-parent lineage cannot acquire a fictitious serial counter."
    assert receipt["execution_mode"] == "metadata_only"
    assert receipt["artifact"] == plan["transport_artifact"]
    assert receipt["compilers_invoked"] == receipt["checkers_invoked"] == receipt["graph_queries_invoked"] == 0
    assert receipt["source_plan_sha256"] == sha(directory / "source_pins.json")
    assert read_json(directory / "source_pins.json") == plan
    verify_evidence(directory / "proof_basis", receipt["proof_basis_manifest_sha256"])
    assert sha(directory / "outer_files.json") == receipt["outer_files_sha256"]
    modules, master, parent, native_source = bind_recursive(directory, directory / "payload", plan, util, depth)
    assert native_source is not None
    assert receipt["native_source_verification"]["binding"] == native_source["binding"]
    assert all(command["exit_code"] == 0 for command in receipt["native_source_verification"]["observation"]["commands"])
    assert read_json(directory / "modules.json") == modules
    assert sha(directory / "modules.json") == receipt["modules_sha256"]
    assert receipt["pairs"] == len(modules)
    assert receipt["accepted_target_count"] == len(master["completed_targets"])
    assert receipt["reused_existing_pair_count"] == len(parent["modules"])
    assert receipt["parent_intake_receipt_sha256"] == sha(parent["receipt_path"])
    forest = native_result_forest(directory, parent, master, plan["transport_artifact"])
    assert helper.encoded(receipt["forest_ancestry"]) == helper.encoded(forest)
    assert forest["maximum_branch_depth"] + depth <= MAX_CHAIN_DEPTH
    assert receipt["new_mathematical_results_in_this_intake"] == 0
    assert receipt["latest_original_master_status"] == master["status"]
    assert receipt["latest_original_master_sha256"] == plan["transport_artifact"]["execution_sha256"]
    expected = {binding[key] for binding in modules.values() for key in ("source", "object")}
    assert {p.relative_to(directory / "payload").as_posix() for p in (directory / "payload").rglob("*") if p.is_file()} == expected
    verify_storage(directory, plan, modules, receipt, helper)
    return {"modules": modules, "payload": directory / "payload", "receipt": receipt,
            "receipt_path": directory / "intake_receipt.json", "master": master, "forest_ancestry": forest}

def recovered(directory, plan, util, depth=0):
    runtime_guard()
    return verify_restored(directory, plan, util, read_json(Path(directory) / "intake_receipt.json"), depth)


def copy_evidence(source, target):
    target.parent.mkdir(parents=True, exist_ok=True)
    assert source.is_file() and not source.is_symlink()
    shutil.copyfile(source, target); target.chmod(0o444)
    assert sha(source) == sha(target)
    return {"bytes": target.stat().st_size, "sha256": sha(target)}

def write_metadata(helper, path, value, reserve, replace=False):
    raw = helper.encoded(value)
    assert shutil.disk_usage(Path(path).parent).free >= reserve + len(raw) + 8192
    helper.write_json(path, value, replace=replace)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True)
    parser.add_argument("--out", required=True)
    parser.add_argument("--pins", required=True)
    parser.add_argument("--pins-sha256", required=True)
    parser.add_argument("--parent-intake", required=True, help="Exact completed fan-in or after-fan-in parent")
    args = parser.parse_args()
    runtime_guard()
    repo = Path.cwd().resolve()
    helper = fixed_fanin(repo)
    pins = Path(args.pins).absolute()
    assert re.fullmatch(r"[0-9a-f]{64}", args.pins_sha256)
    helper.checked_file(pins, args.pins_sha256)
    plan = read_json(pins)
    controls(repo, plan)
    incoming = helper.canonical_root(args.parent_intake)
    archive_path = Path(args.artifact).absolute()
    assert archive_path.resolve() == archive_path and archive_path.is_file() and not archive_path.is_symlink()
    out = Path(os.path.abspath(args.out))
    helper.canonical_root(out.parent)
    assert not os.path.lexists(out), "Preserve every previous output and failure."
    for root in (repo, incoming, pins.parent, archive_path.parent):
        assert not out.is_relative_to(root) and not root.is_relative_to(out), "Output overlaps original evidence or checkout."
    reserve = plan["storage"]["minimum_free_after_bytes"]
    assert shutil.disk_usage(out.parent).free >= reserve + 2 * 1024**2
    out.mkdir(mode=0o700)
    receipt_path = out / "intake_receipt.json"
    record = {"schema": RECEIPT_SCHEMA, "status": "starting", "execution_mode": "metadata_only",
              "compilers_invoked": 0, "checkers_invoked": 0, "graph_queries_invoked": 0,
              "source_plan_sha256": args.pins_sha256, "artifact": plan["transport_artifact"]}
    helper.write_json(receipt_path, record)
    try:
        artifact = plan["transport_artifact"]
        input_plan_path = incoming / "source_pins.json"
        helper.checked_file(input_plan_path, artifact["baseline_source_plan_sha256"])
        helper.checked_file(incoming / "intake_receipt.json", artifact["baseline_intake_receipt_sha256"])
        helper.checked_file(incoming / "modules.json", artifact["baseline_modules_sha256"])
        input_plan = read_json(input_plan_path)
        util = utility(repo, plan)
        baseline = parent_recovered(incoming, input_plan, util, 0)
        assert intake_identity(incoming, baseline) == {
            "pairs": artifact["baseline_pair_count"],
            "source_plan_sha256": artifact["baseline_source_plan_sha256"],
            "intake_receipt_sha256": artifact["baseline_intake_receipt_sha256"],
            "modules_sha256": artifact["baseline_modules_sha256"]}
        parent_snapshot = helper.tree_snapshot(incoming)
        preflight = archive_storage_preflight(
            archive_path, incoming, parent_snapshot, baseline["modules"], pins, out, plan, helper)
        with (out / "source_pins.json").open("xb") as stream:
            stream.write(pins.read_bytes()); stream.flush(); os.fsync(stream.fileno())
        helper.fsync_directory(out)
        write_metadata(helper, out / "storage_plan.json", preflight, reserve)
        write_metadata(helper, out / "parent_snapshot.json", parent_snapshot, reserve)
        inventory = extract(archive_path, out / "original", plan)
        assert sum(item["bytes"] for item in inventory.values()) == preflight["archive_uncompressed_bytes"]
        write_metadata(helper, out / "outer_files.json", inventory, reserve)
        parent_gate = file_at(out / "original", artifact["gate_prefix"])
        old_plan = read_json(parent_gate / "source_pins.json")
        assert sha(parent_gate / "source_pins.json") == artifact["source_plan_sha256"]
        assert sha(parent_gate / "accepted_input_source_pins.json") == artifact["baseline_source_plan_sha256"]
        assert read_json(parent_gate / "accepted_input_source_pins.json") == input_plan
        assert old_plan["intake_path"] == input_plan["intake_path"]
        assert old_plan["intake_sha256"] == input_plan["intake_sha256"]
        source_packet = file_at(out / "original", artifact["native_source_packet"]["prefix"])
        assert {p.relative_to(source_packet).as_posix() for p in source_packet.rglob("*") if p.is_file()} == {
            "manifest.json", "native_source.bundle", "source_delta.zip"}
        assert helper.tree_snapshot(incoming) == parent_snapshot, "Original parent changed before materialization."
        state = {"device": out.stat().st_dev,
                 "copied_bytes": preflight["archive_uncompressed_bytes"] + preflight["parent_exact_copy_bytes"],
                 "methods": {"FRESH_IMMUTABLE_HARDLINK": 0, "FRESH_EXACT_COPY": 0}}
        basis_files, unaccepted_objects = {}, {}
        with (out / "storage_journal.jsonl").open("x", encoding="utf-8") as journal:
            counts = helper.clone_tree(incoming, out / "parent_intake", parent_snapshot, journal, reserve)
            assert counts["FRESH_IMMUTABLE_HARDLINK"] == preflight["parent_immutable_link_files"]
            assert sum(counts.values()) == len(parent_snapshot["files"])
            state["methods"] = dict(counts)
            parent_recovered(out / "parent_intake", input_plan, util, 0)
            (out / "native_source").mkdir()
            for name in ("manifest.json", "native_source.bundle", "source_delta.zip"):
                materialize_planned(source_packet / name, out / "native_source" / name,
                                    helper, journal, state, plan["storage"])
            basis = out / "proof_basis"
            basis.mkdir()
            for source in sorted(parent_gate.iterdir()):
                if source.is_file() and source.suffix in (".json", ".log", ".lean", ".py"):
                    assert source.name != "files.json"
                    basis_files[source.name] = materialize_planned(
                        source, basis / source.name, helper, journal, state, plan["storage"])
            gate_manifest = read_json(parent_gate / "artifact_files.json")
            for source in sorted((parent_gate / "inputs").rglob("*")):
                if source.is_file():
                    relative_input = source.relative_to(parent_gate).as_posix()
                    basis_files[relative_input] = materialize_planned(
                        source, file_at(basis, relative_input), helper, journal, state, plan["storage"])
                    assert sha(source) == gate_manifest[relative_input]
            accepted_names = set(artifact["accepted_target_order"])
            for name in old_plan["target_order"]:
                relative_source = "sources/" + name.replace(".", "/") + ".lean"
                source = file_at(parent_gate / "payload", relative_source)
                destination = "original_target_sources/" + relative_source
                basis_files[destination] = materialize_planned(
                    source, file_at(basis, destination), helper, journal, state, plan["storage"])
                assert sha(source) == gate_manifest["payload/" + relative_source]
                relative_object = "lib/" + name.replace(".", "/") + ".olean"
                obj = file_at(parent_gate / "payload", relative_object)
                if name not in accepted_names and obj.exists():
                    assert sha(obj) == gate_manifest["payload/" + relative_object]
                    destination = "unaccepted_objects/" + relative_object
                    basis_files[destination] = materialize_planned(
                        obj, file_at(basis, destination), helper, journal, state, plan["storage"])
                    unaccepted_objects[name] = {"sha256": sha(obj), "reused_as_import": False}
            write_metadata(helper, basis / "files.json", basis_files, reserve)
            modules, master, parent, native_source = bind_recursive(out, parent_gate / "payload", plan, util)
            assert native_source is not None
            payload = out / "payload"; payload.mkdir()
            inherited_sources = {b["source"] for b in baseline["modules"].values()}
            for binding in modules.values():
                for path_key, digest_key in (("source", "source_sha256"), ("object", "object_sha256")):
                    source = file_at(parent_gate / "payload", binding[path_key])
                    if not source.exists():
                        assert binding["source"] in inherited_sources
                        source = file_at(out / "parent_intake/payload", binding[path_key])
                    target = file_at(payload, binding[path_key])
                    identity = materialize_planned(source, target, helper, journal, state, plan["storage"])
                    assert identity["sha256"] == binding[digest_key]
        write_metadata(helper, out / "modules.json", modules, reserve)
        assert helper.tree_snapshot(incoming) == parent_snapshot, "Original parent changed."
        assert helper.tree_snapshot(out / "parent_intake") == parent_snapshot, "Preserved parent differs."
        helper.checked_file(pins, args.pins_sha256)
        helper.checked_file(archive_path, artifact["sha256"], artifact["bytes"])
        controls(repo, plan)
        assert state["copied_bytes"] <= plan["storage"]["maximum_copy_bytes"]
        storage_receipt = {
            "schema": "e8-native-after-fanin-storage-receipt-v1",
            "status": "COMPLETE_ORIGINAL_PARENT_AND_RESULT_PRESERVED", "mode": STORAGE_MODE,
            "original_output_root": str(out), "original_parent_root": str(incoming),
            "preflight_sha256": sha(out / "storage_plan.json"),
            "journal_sha256": sha(out / "storage_journal.jsonl"),
            "methods": state["methods"],
            "extracted_bytes": preflight["archive_uncompressed_bytes"],
            "exact_copy_bytes": state["copied_bytes"] - preflight["archive_uncompressed_bytes"],
            "free_bytes_after": shutil.disk_usage(out).free,
            "original_files_modified": False, "original_files_chmodded": False,
            "omitted_original_files": 0, "all_original_receipt_bytes_preserved": True}
        write_metadata(helper, out / "storage_receipt.json", storage_receipt, reserve)
        write_metadata(helper, out / "output_files.json", output_snapshot(out, helper), reserve)
        proposed = dict(record)
        proposed.update(
            status=INTAKE_STATUS, native_source_verification=native_source,
            intake_execution="METADATA_AND_ORIGINAL_GIT_VALIDATION_ONLY",
            source_batch_mode="native",
            pairs=len(modules), accepted_target_count=len(master["completed_targets"]),
            reused_existing_pair_count=len(parent["modules"]),
            modules_sha256=sha(out / "modules.json"), outer_files_sha256=sha(out / "outer_files.json"),
            proof_basis_manifest_sha256=sha(out / "proof_basis/files.json"),
            parent_intake_receipt_sha256=sha(parent["receipt_path"]),
            parent_snapshot_sha256=sha(out / "parent_snapshot.json"),
            output_files_sha256=sha(out / "output_files.json"),
            storage_receipt_sha256=sha(out / "storage_receipt.json"),
            forest_ancestry=native_result_forest(out, parent, master, artifact),
            latest_original_master_status=master["status"],
            latest_original_master_sha256=artifact["execution_sha256"],
            all_original_bytes_unchanged=True, all_original_receipt_bytes_preserved=True,
            original_parent_tree_fully_preserved=True, original_files_chmodded=False,
            ancestor_extraction_required=False,
            unaccepted_objects_preserved_but_excluded=unaccepted_objects,
            new_mathematical_results_in_this_intake=0)
        # On-disk receipt remains "starting" until original validators, forest,
        # all preserved bytes, membership and storage checks have returned.
        verify_restored(out, plan, util, proposed)
        helper.checked_file(archive_path, artifact["sha256"], artifact["bytes"])
        helper.checked_file(pins, args.pins_sha256)
        assert sha(out / "source_pins.json") == args.pins_sha256
        controls(repo, plan)
        assert shutil.disk_usage(out).free >= reserve + len(helper.encoded(proposed)) + 8192
        write_metadata(helper, receipt_path, proposed, reserve, replace=True)
        record = proposed
    except BaseException as error:
        record.update(status="failed", error=repr(error), traceback=traceback.format_exc())
        helper.write_json(receipt_path, record, replace=True)
        raise
    finally:
        print(json.dumps({"status": record["status"], "receipt": str(receipt_path),
                          "pairs": record.get("pairs")}, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
