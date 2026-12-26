#!/usr/bin/env python3
"""Package exact native results over the fixed Scalar Moving622 forest or its exact native continuation; no proof or intake execution."""
from pathlib import Path, PurePosixPath
import argparse, hashlib, json, os, re, resource, shutil, signal, stat
import subprocess, sys, tempfile, traceback, zipfile
sys.dont_write_bytecode = True
BASE = "d788998ed6ac44d7ec5c3549ab48990e47ec417d"
CONTROLLER = "12a5326f29ee58194a72b9a645ca30c71a52eb0be90715d247b8e8db3ce41664"
UTILITY = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
RESULT_INTAKE = "ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2"
NATIVE_LIMITS = {
    "cpu_affinity_count": 1, "threads": 1, "address_space_bytes": 8 * 1024**3,
    "proof_action_cpu_seconds": 1200, "proof_action_wall_seconds": 1210,
    "native_attempt_is_fresh": True,
}
CHUNK, MAX_MEMBER, MAX_TOTAL = 1024**2, 1024**3, 2 * 1024**3

def require(condition, message):
    if not condition:
        raise ValueError(message)

def digest(path):
    value = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(CHUNK), b""):
            value.update(block)
    return value.hexdigest()

def blob_digest(path):
    path = Path(path)
    value = hashlib.sha1(b"blob " + str(path.stat().st_size).encode("ascii") + b"\0")
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(CHUNK), b""):
            value.update(block)
    return value.hexdigest()

def pairs_unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result

def reject_constant(value):
    raise ValueError("Nonfinite JSON constant: " + value)

def read_json(path):
    return json.loads(Path(path).read_bytes(), object_pairs_hook=pairs_unique, parse_constant=reject_constant)

def atomic(path, value):
    path = Path(path)
    temporary = path.with_name(path.name + ".tmp")
    with temporary.open("xb") as stream:
        stream.write((json.dumps(value, indent=2, ensure_ascii=True) + "\n").encode("utf-8"))
    temporary.replace(path)

def relative(name):
    require(isinstance(name, str) and bool(name), "Missing relative path")
    require("\\" not in name and not any(ord(c) < 32 for c in name), "Unsafe path")
    path = PurePosixPath(name)
    require(not path.is_absolute() and path.as_posix() == name, "Noncanonical path")
    require(all(x not in ("", ".", "..") for x in name.split("/")), "Unsafe component")
    return path

def at(root, name):
    return Path(root).joinpath(*relative(name).parts)

def regular(path):
    path = Path(path)
    require(stat.S_ISREG(path.lstat().st_mode), "Expected regular file: " + str(path))
    return path

def binding(path):
    path = regular(path)
    return {"bytes": path.stat().st_size, "sha256": digest(path)}

def scan(root):
    root = Path(root)
    require(root.is_dir() and not root.is_symlink(), "Expected ordinary input directory")
    result = {}
    for directory, dirs, files in os.walk(root, followlinks=False):
        for name in dirs:
            require(stat.S_ISDIR((Path(directory) / name).lstat().st_mode), "Linked directory")
        for name in files:
            path = regular(Path(directory) / name)
            rel = relative(path.relative_to(root).as_posix()).as_posix()
            require(path.stat().st_size <= MAX_MEMBER, "Oversized member: " + rel)
            result[rel] = binding(path)
    require(len(result) <= 10000, "Too many input members")
    return result

def zip_info(name, mode=0o100644):
    relative(name)
    info = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
    info.create_system, info.external_attr = 3, mode << 16
    info.compress_type = zipfile.ZIP_DEFLATED
    return info

def zip_put(archive, name, path, expected, mode=0o100644):
    require(binding(path) == expected, "Input changed before archive copy: " + name)
    value, size = hashlib.sha256(), 0
    with regular(path).open("rb") as source, archive.open(zip_info(name, mode), "w") as target:
        for block in iter(lambda: source.read(CHUNK), b""):
            target.write(block); value.update(block); size += len(block)
    require({"bytes": size, "sha256": value.hexdigest()} == expected, "Input changed during copy")

def zip_readback(path, expected):
    with zipfile.ZipFile(path) as archive:
        infos = archive.infolist()
        names = [info.filename for info in infos]
        require(len(names) == len(set(names)) == len(expected) <= 10000, "ZIP membership count")
        require(set(names) == set(expected), "ZIP membership differs")
        require(sum(info.file_size for info in infos) <= MAX_TOTAL, "ZIP decoded size limit")
        for info in infos:
            relative(info.filename)
            require(not info.is_dir() and stat.S_ISREG(info.external_attr >> 16), "ZIP file type")
            require(not info.flag_bits & 1 and info.file_size <= MAX_MEMBER, "ZIP encoding limit")
            value, size = hashlib.sha256(), 0
            with archive.open(info) as stream:
                for block in iter(lambda: stream.read(CHUNK), b""):
                    value.update(block); size += len(block)
            require({"bytes": size, "sha256": value.hexdigest()} == expected[info.filename],
                    "ZIP readback mismatch: " + info.filename)

def validate_gate(gate, parent, expected_manifest, expected_execution):
    original = scan(gate)
    require(digest(gate / "artifact_files.json") == expected_manifest, "Gate manifest pin")
    manifest = read_json(gate / "artifact_files.json")
    require(1 <= len(manifest) <= 10000, "Gate manifest size")
    require(set(original) == set(manifest) | {"artifact_files.json"}, "Gate files changed")
    for name, value in manifest.items():
        relative(name)
        require(re.fullmatch(r"[0-9a-f]{64}", value) is not None, "Invalid manifest digest")
        require(original[name]["sha256"] == value, "Gate member mismatch: " + name)
    require(manifest["execution.json"] == expected_execution, "Execution receipt pin")
    master, plan = read_json(gate / "execution.json"), read_json(gate / "source_pins.json")
    context = read_json(gate / "native_context.json")
    require(master["schema"] == "e8-native-depth4-partitioned-literal-gate-v1", "Native controller schema")
    require(master["execution_mode"] == plan["execution_mode"] == "native", "Execution mode")
    require(master["status"] in ("passed", "failed"), "Only terminal actual gates can be packed")
    require(not any(x in master for x in ("workflow_run", "workflow_attempt", "GITHUB_SHA")),
            "Native source provenance cannot use hosted identities")
    require(master["source_plan_sha256"] == manifest["source_pins.json"], "Proof-plan binding")
    require(plan["runner_sha256"] == manifest["gate_controller.py"] == CONTROLLER, "Controller pin")
    require(plan["utility_sha256"] == manifest["gate_utility.py"] == UTILITY, "Utility pin")
    require(plan["intake_sha256"] == manifest["intake_source.py"], "Input intake pin")
    require(plan["limits"] == NATIVE_LIMITS, "Original native proof limits")
    for field in ("existing_pairs_compilation", "existing_pairs_replay",
                  "graph_query_invoked", "normalization_export_invoked"):
        require(master[field] is False, "Unexpected original action: " + field)
    for field in ("source_commit", "source_tree"):
        require(re.fullmatch(r"[0-9a-f]{40}", master[field]) is not None, "Git identity")
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,95}", master["native_run_id"]) is not None,
            "Native run identifier")
    required = {"schema", "execution_mode", "native_run_id", "source_commit", "source_tree",
                "native_history_root", "source_plan_sha256", "controller_sha256"}
    optional = {"source_bundle_sha256", "source_bundle_base_commit", "publication_commit"}
    require(required <= set(context) <= required | optional, "Context keys")
    require(context["schema"] == "e8-native-proof-context-v1", "Context schema")
    require(context["execution_mode"] == "native" and master["native_context"] == context, "Context binding")
    require(master["native_context_sha256"] == manifest["native_context.json"], "Context digest")
    for field in ("native_run_id", "source_commit", "source_tree", "native_history_root", "source_plan_sha256"):
        require(context[field] == master[field], "Context field mismatch: " + field)
    require(context["controller_sha256"] == CONTROLLER, "Context controller")
    for key in optional & set(context):
        pattern = r"[0-9a-f]{64}" if key.endswith("sha256") else r"[0-9a-f]{40}"
        require(re.fullmatch(pattern, context[key]) is not None, "Context optional identity")
    lock = Path(master["native_history_root"]) / "active-native-gate.lock"
    if lock.exists():
        require(read_json(regular(lock)).get("native_run_id") != master["native_run_id"],
                "This native gate still owns its execution lock")
    contract = plan["native_input"]
    require(set(contract) == {"pairs", "source_plan_sha256", "intake_receipt_sha256", "modules_sha256"},
            "Native parent contract")
    parent_files = {
        "source_pins.json": contract["source_plan_sha256"],
        "intake_receipt.json": contract["intake_receipt_sha256"], "modules.json": contract["modules_sha256"],
    }
    for name, value in parent_files.items():
        require(digest(regular(parent / name)) == value, "Parent pin: " + name)
    for target, source in (("accepted_input_source_pins.json", "source_pins.json"),
                           ("accepted_input_intake_receipt.json", "intake_receipt.json"),
                           ("accepted_input_modules.json", "modules.json")):
        require(manifest[target] == parent_files[source], "Original parent evidence mismatch")
    modules = read_json(parent / "modules.json")
    parent_plan, parent_receipt = read_json(parent / "source_pins.json"), read_json(parent / "intake_receipt.json")
    require(parent_receipt["source_plan_sha256"] == contract["source_plan_sha256"], "Parent receipt plan")
    require(parent_receipt["modules_sha256"] == contract["modules_sha256"], "Parent receipt map")
    require(parent_receipt["pairs"] == len(modules) == contract["pairs"] == plan["scope"]["reused_pairs"],
            "Parent count")
    require(master["native_input_contract"] == contract, "Original native parent contract")
    require(master["input_source_plan_sha256"] == contract["source_plan_sha256"], "Original parent plan")
    require(master["input_intake_receipt_sha256"] == contract["intake_receipt_sha256"], "Original parent receipt")
    require(master["input_artifact"] == parent_plan.get("transport_artifact"), "Parent transport identity")
    require(master["verified_import_bindings"] == modules, "Original imported module map")
    require(master["reused_source_object_pairs"] == len(modules), "Original reused pair count")
    require(parent_plan["intake_path"] == plan["intake_path"]
            and parent_plan["intake_sha256"] == plan["intake_sha256"], "Original intake implementation")
    require((plan["intake_path"], plan["intake_sha256"]) in (
        ("research/ci/e8_prefix_certificate_recovery/intake_scalar_moving_compatible622_v1.py",
         "c01c7b39ebd8a20db380bd589750236aef81a656a17be4a0e674acf6f934c231"),
        ("research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py", RESULT_INTAKE)),
        "Fixed Scalar Moving622 forest or exact native continuation input intake")
    parent_payload, allowed = scan(parent / "payload"), {}
    for item in modules.values():
        for path_key, hash_key in (("source", "source_sha256"), ("object", "object_sha256")):
            rel = relative(item[path_key]).as_posix()
            member = "payload/" + rel
            require(member not in allowed, "Parent payload path alias")
            require(parent_payload[rel]["sha256"] == item[hash_key], "Parent payload digest")
            require(manifest[member] == item[hash_key], "Inherited gate payload digest")
            allowed[member] = item[hash_key]
    require(set(parent_payload) == {x.removeprefix("payload/") for x in allowed}, "Parent payload coverage")
    order, started = plan["target_order"], list(master["targets"])
    require(0 < len(order) <= 1000 and len(order) == len(set(order)), "Target order")
    require(set(order) == set(plan["modules"]) and not set(order) & set(modules), "Fresh target modules")
    require(master["new_source_bindings"] == plan["modules"], "Target source bindings")
    require(started == order[:len(started)], "Started targets are not an original prefix")
    accepted = master["completed_targets"]
    require(accepted == order[:len(accepted)], "Completed targets are not an original prefix")
    require([name for name in started if master["targets"][name]["status"] == "passed"] == accepted,
            "Reported passed target prefix")
    if master["status"] == "passed":
        require(started == accepted == order and master["proof_gate_status"] == "passed", "Full gate outcome")
    for name in order:
        item = plan["modules"][name]
        require(item["module"] == name, "Module identity")
        path = "payload/sources/" + name.replace(".", "/") + ".lean"
        require(original[path] == {"bytes": item["bytes"], "sha256": item["sha256"]}, "Target source payload")
        require(path not in allowed, "Current source cannot be omitted")
    expected_targets = {}
    for index, name in enumerate(started):
        actual, receipt = master["targets"][name], "target-" + str(index) + ".json"
        require(read_json(gate / receipt) == actual, "Original target receipt")
        if name in accepted:
            require(actual["source_sha256"] == plan["modules"][name]["sha256"], "Reported passed source")
            obj = "payload/lib/" + name.replace(".", "/") + ".olean"
            require(manifest[obj] == actual["object_sha256"] and obj not in allowed, "Reported passed object")
            for stage in ("build", "replay", "endpoint_audit"):
                require(actual[stage]["exit_code"] == 0, "Reported passed stage")
            expected_targets[name] = {
                "source_sha256": actual["source_sha256"], "object_sha256": actual["object_sha256"],
                "receipt_sha256": manifest[receipt],
            }
    return {
        "original": original, "manifest": manifest, "master": master, "plan": plan, "context": context,
        "parent_payload": parent_payload, "parent_files": parent_files, "allowed_omissions": allowed,
        "accepted_targets": expected_targets,
    }

class Git:
    def __init__(self, repo, scratch, observations):
        executable = shutil.which("git")
        require(executable is not None, "Git is unavailable")
        self.executable = Path(executable).resolve()
        self.pin = digest(self.executable)
        self.work, self.observations = scratch, observations
        self.empty = scratch / "empty-template"
        self.empty.mkdir()
        self.env = {
            "PATH": "/usr/bin:/bin", "LANG": "C", "LC_ALL": "C",
            "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_SYSTEM": os.devnull,
            "GIT_CONFIG_GLOBAL": os.devnull, "GIT_NO_REPLACE_OBJECTS": "1",
            "GIT_TERMINAL_PROMPT": "0", "GIT_TEMPLATE_DIR": str(self.empty), "GIT_OPTIONAL_LOCKS": "0",
        }
        self.version = self.run(["--version"]).decode("ascii").strip()
        require(self.run(["-C", str(repo), "rev-parse", "--verify", BASE + "^{commit}"]).decode("ascii").strip() == BASE,
                "Exact public base commit")
        object_name = self.run(["-C", str(repo), "rev-parse", "--git-path", "objects"]).decode("utf-8").strip()
        objects = Path(object_name)
        if not objects.is_absolute():
            objects = repo / objects
        objects = objects.resolve()
        require(objects.is_dir() and "\n" not in str(objects) and "\r" not in str(objects), "Git objects path")
        self.bare = scratch / "objects.git"
        self.run(["init", "--bare", "--object-format=sha1", "--template=" + str(self.empty), str(self.bare)])
        (self.bare / "objects/info/alternates").write_text(str(objects) + "\n")
        self.prefix = ["--git-dir=" + str(self.bare)]

    @staticmethod
    def limits():
        resource.setrlimit(resource.RLIMIT_CPU, (120, 120))
        resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})

    def run(self, args, destination=None, maximum=128 * CHUNK):
        argv = [str(self.executable), "-c", "core.hooksPath=" + os.devnull,
                "-c", "core.fsmonitor=false", "-c", "gc.auto=0", "-c", "pack.threads=1"] + args
        with tempfile.TemporaryFile(dir=self.work) as output, tempfile.TemporaryFile(dir=self.work) as error:
            process = subprocess.Popen(argv, cwd=self.work, env=self.env, stdin=subprocess.DEVNULL,
                                       stdout=output, stderr=error, start_new_session=True, preexec_fn=self.limits)
            interrupted = None
            try:
                process.wait(timeout=180)
            except BaseException as failure:
                interrupted = failure
                try:
                    os.killpg(process.pid, signal.SIGTERM)
                    process.wait(timeout=5)
                except (ProcessLookupError, subprocess.TimeoutExpired):
                    if process.poll() is None:
                        os.killpg(process.pid, signal.SIGKILL)
                        process.wait()
            output.seek(0, os.SEEK_END)
            size = output.tell()
            error.seek(0, os.SEEK_END)
            error_size = error.tell()
            output.seek(0); error.seek(0)
            require(size <= maximum and error_size <= 8 * CHUNK, "Git output bound")
            value = hashlib.sha256()
            for block in iter(lambda: output.read(CHUNK), b""):
                value.update(block)
            error_raw = error.read()
            self.observations.append({
                "argv": ["git"] + args, "exit_code": process.returncode,
                "stdout_bytes": size, "stdout_sha256": value.hexdigest(),
                "stderr_bytes": error_size, "stderr_sha256": hashlib.sha256(error_raw).hexdigest(),
                "interrupted": repr(interrupted) if interrupted else None,
            })
            if interrupted is not None:
                raise interrupted
            require(process.returncode == 0, "Git metadata command failed: " + repr(args) + " " +
                    error_raw[-4000:].decode("utf-8", errors="replace"))
            output.seek(0)
            if destination is not None:
                with Path(destination).open("xb") as target:
                    shutil.copyfileobj(output, target, CHUNK)
                return None
            return output.read()

    def call(self, args, **kwargs):
        return self.run(self.prefix + args, **kwargs)

def bundle_header(path, commit):
    with regular(path).open("rb") as stream:
        lines = []
        for _ in range(128):
            line = stream.readline(65537)
            require(line and len(line) <= 65536 and line.endswith(b"\n"), "Git bundle header")
            if line == b"\n":
                break
            lines.append(line[:-1].decode("utf-8"))
        else:
            raise ValueError("Unbounded Git bundle header")
    require(lines and lines[0] == "# v2 git bundle", "Git v2 bundle required")
    prerequisites, refs = [], []
    for line in lines[1:]:
        if line.startswith("-"):
            require(re.fullmatch(r"-[0-9a-f]{40}(?: .*)?", line) is not None, "Bundle prerequisite format")
            prerequisites.append(line[1:41])
        else:
            fields = line.split(" ")
            require(len(fields) == 2 and fields[0] == commit, "Bundle head identity")
            require(re.fullmatch(r"refs/heads/e8-native-source/[A-Za-z0-9_][A-Za-z0-9_-]{0,95}",
                                 fields[1]) is not None, "Bundle head name")
            refs.append(fields[1])
    require(prerequisites == [BASE] and len(refs) == 1, "Bundle must have one exact base and one head")
    return refs[0]

def source_packet(repo, gate, out, state, plan_path, supplied_bundle, observations):
    master, plan, context = state["master"], state["plan"], state["context"]
    commit, tree = master["source_commit"], master["source_tree"]
    require(commit != BASE, "A thin bundle requires an actual descendant commit")
    packet = out / "native_source"
    packet.mkdir()
    with tempfile.TemporaryDirectory(prefix=".git_metadata_", dir=out) as temporary:
        scratch = Path(temporary)
        git = Git(repo, scratch, observations)
        require(git.call(["rev-parse", commit + "^{commit}"]).decode("ascii").strip() == commit, "Actual commit")
        require(git.call(["rev-parse", commit + "^{tree}"]).decode("ascii").strip() == tree, "Actual source tree")
        git.call(["merge-base", "--is-ancestor", BASE, commit])
        bundle = packet / "native_source.bundle"
        if "source_bundle_sha256" in context:
            require(supplied_bundle is not None, "Supply the original context-pinned pre-gate bundle")
        if supplied_bundle is not None:
            original_bundle = binding(supplied_bundle)
            if "source_bundle_sha256" in context:
                require(original_bundle["sha256"] == context["source_bundle_sha256"], "Pre-gate bundle pin")
            shutil.copyfile(regular(supplied_bundle), bundle)
            require(binding(bundle) == original_bundle == binding(supplied_bundle), "Original bundle copy")
        else:
            ref = "refs/heads/e8-native-source/source_" + commit
            git.call(["update-ref", ref, commit])
            git.call(["bundle", "create", "--version=2", str(bundle), ref, "^" + BASE])
        if "source_bundle_base_commit" in context:
            require(context["source_bundle_base_commit"] == BASE, "Pre-gate bundle base")
        ref = bundle_header(bundle, commit)
        git.call(["bundle", "verify", str(bundle)])
        require(git.call(["bundle", "list-heads", str(bundle)]).decode("utf-8").strip() == commit + " " + ref,
                "Actual bundle head")
        git.call(["-c", "transfer.fsckObjects=true", "-c", "fetch.fsckObjects=true",
                  "-c", "protocol.file.allow=always", "fetch", "--no-tags", "--no-write-fetch-head",
                  "--no-recurse-submodules", str(bundle), ref + ":refs/heads/verified-native"])
        require(git.call(["rev-parse", "refs/heads/verified-native^{commit}"]).decode("ascii").strip() == commit,
                "Fetched native commit")
        raw = git.call(["diff", "--raw", "--no-renames", "--no-ext-diff", "--abbrev=40",
                        "-z", BASE, commit, "--"]).split(b"\0")
        require(raw[-1] == b"", "Raw Git diff terminator")
        raw.pop()
        require(len(raw) % 2 == 0 and len(raw) <= 20000, "Raw Git diff size")
        changes = []
        for index in range(0, len(raw), 2):
            match = re.fullmatch(rb":([0-7]{6}) ([0-7]{6}) ([0-9a-f]{40}) ([0-9a-f]{40}) ([AMD])", raw[index])
            require(match is not None, "Only regular A/M/D Git changes are supported")
            old_mode, new_mode, old_oid, new_oid, status = [x.decode("ascii") for x in match.groups()]
            path = relative(raw[index + 1].decode("utf-8")).as_posix()
            require(old_mode in ("000000", "100644", "100755")
                    and new_mode in ("000000", "100644", "100755"), "Unsupported Git file mode")
            require((old_mode == "000000") == (old_oid == "0" * 40) == (status == "A"), "Addition identity")
            require((new_mode == "000000") == (new_oid == "0" * 40) == (status == "D"), "Deletion identity")
            changes.append({"path": path, "status": status, "old_mode": old_mode, "new_mode": new_mode,
                            "old_blob": old_oid, "new_blob": new_oid})
        require(len({x["path"] for x in changes}) == len(changes), "Duplicate changed path")
        tree_entries = {}
        for record in git.call(["ls-tree", "-r", "-z", commit]).split(b"\0"):
            if record:
                head, name = record.split(b"\t", 1)
                name = name.decode("utf-8")
                require(name not in tree_entries, "Duplicate Git tree path")
                tree_entries[name] = tuple(head.decode("ascii").split(" "))
        tracked = {}
        def track(path, frozen, expected_sha, expected_bytes=None):
            relative(path)
            value = binding(frozen)
            require(value["sha256"] == expected_sha, "Tracked input SHA: " + path)
            if expected_bytes is not None:
                require(value["bytes"] == expected_bytes, "Tracked input size: " + path)
            mode, kind, oid = tree_entries[path]
            require(mode in ("100644", "100755") and kind == "blob", "Tracked input Git mode")
            require(blob_digest(frozen) == oid, "Frozen gate input differs from actual native commit: " + path)
            value.update(git_blob=oid, git_mode=mode)
            require(path not in tracked or tracked[path] == value, "Tracked input alias conflict")
            tracked[path] = value
        track(plan_path, gate / "source_pins.json", master["source_plan_sha256"])
        for path_key, filename, hash_key in (
            ("runner_path", "gate_controller.py", "runner_sha256"),
            ("intake_path", "intake_source.py", "intake_sha256"),
            ("utility_path", "gate_utility.py", "utility_sha256"),
        ):
            track(plan[path_key], gate / filename, plan[hash_key])
        for item in list(plan["modules"].values()) + list(plan["evidence"]) + list(plan["support_files"]):
            track(item["path"], at(gate / "inputs", item["path"]), item["sha256"], item["bytes"])
        delta, expected_delta = packet / "source_delta.zip", {}
        with zipfile.ZipFile(delta, "x", compression=zipfile.ZIP_DEFLATED, compresslevel=6) as archive:
            for item in changes:
                if item["status"] == "D":
                    continue
                require(tree_entries[item["path"]] == (item["new_mode"], "blob", item["new_blob"]),
                        "Changed Git tree entry")
                blob = scratch / "blob"
                git.call(["cat-file", "blob", item["new_blob"]], destination=blob, maximum=MAX_MEMBER)
                require(blob_digest(blob) == item["new_blob"], "Changed Git blob identity")
                value = binding(blob)
                expected_delta[item["path"]] = value
                require(sum(x["bytes"] for x in expected_delta.values()) <= MAX_TOTAL, "Delta decoded size limit")
                zip_put(archive, item["path"], blob, value, int(item["new_mode"], 8))
                blob.unlink()
        zip_readback(delta, expected_delta)
        bundle_pin, delta_pin = binding(bundle), binding(delta)
        manifest = {
            "schema": "e8-native-source-packet-v1", "base_commit": BASE,
            "source_commit": commit, "source_tree": tree, "source_plan_path": plan_path,
            "bundle": {"file": bundle.name, **bundle_pin, "ref": ref, "prerequisites": [BASE]},
            "delta": {"file": delta.name, **delta_pin, "changes": changes}, "tracked_inputs": tracked,
        }
        atomic(packet / "manifest.json", manifest)
        require(digest(git.executable) == git.pin, "Git binary changed")
        git_identity = {"version": git.version, "binary_sha256": git.pin, "path": str(git.executable)}
    manifest_pin = binding(packet / "manifest.json")
    descriptor = {
        "prefix": "native_source", "manifest_sha256": manifest_pin["sha256"], "manifest_bytes": manifest_pin["bytes"],
        "bundle_sha256": bundle_pin["sha256"], "bundle_bytes": bundle_pin["bytes"],
        "delta_sha256": delta_pin["sha256"], "delta_bytes": delta_pin["bytes"],
    }
    return descriptor, git_identity

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True)
    parser.add_argument("--gate", required=True)
    parser.add_argument("--gate-manifest-sha256", required=True)
    parser.add_argument("--execution-sha256", required=True)
    parser.add_argument("--parent-intake", required=True)
    parser.add_argument("--source-plan-path", required=True)
    parser.add_argument("--source-bundle")
    parser.add_argument("--publication-commit")
    parser.add_argument("--out", required=True)
    args = parser.parse_args()
    repo, gate, parent, out = [Path(x).resolve() for x in (args.repo, args.gate, args.parent_intake, args.out)]
    for root in (repo, gate, parent):
        require(root.is_dir(), "Input directory missing: " + str(root))
        require(not out.is_relative_to(root) and not root.is_relative_to(out), "Output overlaps an input")
    require(not gate.is_relative_to(parent) and not parent.is_relative_to(gate), "Gate and parent overlap")
    for value in (args.gate_manifest_sha256, args.execution_sha256):
        require(re.fullmatch(r"[0-9a-f]{64}", value) is not None, "Required actual receipt pin")
    relative(args.source_plan_path)
    if args.publication_commit is not None:
        require(re.fullmatch(r"[0-9a-f]{40}", args.publication_commit) is not None, "Publication commit")
    supplied = Path(args.source_bundle).resolve() if args.source_bundle else None
    if supplied is not None:
        regular(supplied)
        require(not supplied.is_relative_to(out), "Source bundle cannot be inside fresh output")
    out.mkdir(parents=False, exist_ok=False)
    receipt_path, observations = out / "PACKER_RECEIPT.json", []
    receipt = {
        "schema": "e8-native-result-packer-v1", "status": "running",
        "packer_sha256": digest(__file__), "required_result_intake_sha256": RESULT_INTAKE,
        "proofs_executed": 0, "compilers_executed": 0, "checkers_executed": 0,
        "queries_executed": 0, "intakes_executed": 0, "new_mathematical_credit": 0,
        "repo": str(repo), "gate": str(gate), "external_parent_intake": str(parent),
        "expected_gate_manifest_sha256": args.gate_manifest_sha256,
        "expected_execution_sha256": args.execution_sha256, "git_commands": observations,
    }
    atomic(receipt_path, receipt)
    try:
        state = validate_gate(gate, parent, args.gate_manifest_sha256, args.execution_sha256)
        master, plan = state["master"], state["plan"]
        packet, git_identity = source_packet(repo, gate, out, state, args.source_plan_path, supplied, observations)
        publication = args.publication_commit
        if "publication_commit" in state["context"]:
            require(publication == state["context"]["publication_commit"], "Pinned publication identity")
        members = {}
        for name, value in state["original"].items():
            if name not in state["allowed_omissions"]:
                members["gate/" + name] = (gate / name, value)
        for name, value in scan(out / "native_source").items():
            members["native_source/" + name] = (out / "native_source" / name, value)
        require(set(scan(out / "native_source")) == {"manifest.json", "native_source.bundle", "source_delta.zip"},
                "Exact native source packet members")
        omitted = {"gate/" + name: value for name, value in sorted(state["allowed_omissions"].items())}
        inventory = {
            "schema": "e8-native-result-actual-members-v1",
            "members_excluding_this_manifest": {name: value for name, (_, value) in sorted(members.items())},
            "omitted_inherited_payload_members": omitted,
            "original_gate_manifest_preserved": True,
            "acceptance_authority": "Original gate receipts; independent fixed622 native-result continuation intake is still required.",
        }
        atomic(out / "PACKET_FILES.json", inventory)
        members["PACKET_FILES.json"] = (out / "PACKET_FILES.json", binding(out / "PACKET_FILES.json"))
        require(len(members) <= 10000 and sum(value["bytes"] for _, value in members.values()) <= MAX_TOTAL,
                "Outer intake archive limits")
        archive_path = out / "native_result.zip"
        with zipfile.ZipFile(archive_path, "x", compression=zipfile.ZIP_DEFLATED, compresslevel=6) as archive:
            for name, (path, value) in sorted(members.items()):
                zip_put(archive, name, path, value)
        zip_readback(archive_path, {name: value for name, (_, value) in members.items()})
        require(scan(gate) == state["original"], "Gate changed during packaging")
        require(scan(parent / "payload") == state["parent_payload"], "Parent payload changed")
        for name, value in state["parent_files"].items():
            require(digest(regular(parent / name)) == value, "Parent metadata changed")
        artifact = {
            **binding(archive_path), "gate_prefix": "gate", "gate_manifest": "gate/artifact_files.json",
            "gate_manifest_sha256": args.gate_manifest_sha256, "gate_manifest_entries": len(state["manifest"]),
            "execution_sha256": args.execution_sha256, "source_plan_sha256": master["source_plan_sha256"],
            "master_status": master["status"], "source_commit": master["source_commit"], "baseline_intake_prefix": None,
            "baseline_intake_receipt_sha256": plan["native_input"]["intake_receipt_sha256"],
            "baseline_modules_sha256": plan["native_input"]["modules_sha256"],
            "baseline_pair_count": plan["native_input"]["pairs"],
            "accepted_target_order": master["completed_targets"], "accepted_targets": state["accepted_targets"],
            "accepted_pair_count": plan["native_input"]["pairs"] + len(master["completed_targets"]),
            "execution_mode": "native", "native_run_id": master["native_run_id"], "source_tree": master["source_tree"],
            "native_context_sha256": master["native_context_sha256"],
            "baseline_source_plan_sha256": plan["native_input"]["source_plan_sha256"], "native_source_packet": packet,
        }
        if publication is not None:
            artifact["publication_commit"] = publication
        atomic(out / "transport_artifact.json", artifact)
        receipt.update(
            status="TRANSPORT_PREPARED_PENDING_INTAKE", git_identity=git_identity,
            native_run_id=master["native_run_id"], source_commit=master["source_commit"], source_tree=master["source_tree"],
            original_master_status=master["status"], reported_passed_target_order=master["completed_targets"],
            original_gate_manifest_unchanged=True, outer_zip=binding(archive_path),
            transport_artifact=binding(out / "transport_artifact.json"),
            packet_files=binding(out / "PACKET_FILES.json"), native_source_packet=packet,
            omitted_parent_members=len(omitted),
            omitted_parent_bytes=sum(state["original"][name]["bytes"] for name in state["allowed_omissions"]),
            source_checkout_written=False, source_checkout_refs_written=False,
            all_current_target_and_failure_evidence_retained=True,
            scope="Transport integrity and real Git provenance only. No new proof acceptance, replay, or mathematical result.",
        )
    except BaseException as error:
        receipt.update(status="FAILED_PRESERVED", error=repr(error), traceback=traceback.format_exc())
        raise
    finally:
        atomic(receipt_path, receipt)

def terminate(signum, frame):
    raise InterruptedError("Native result packaging interrupted by signal " + str(signum))

if __name__ == "__main__":
    signal.signal(signal.SIGTERM, terminate)
    main()
