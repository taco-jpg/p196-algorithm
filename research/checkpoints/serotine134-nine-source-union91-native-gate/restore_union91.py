#!/usr/bin/env python3
"""Restore the pinned 91-provider union from Git bytes only; never execute a proof."""
from pathlib import Path, PurePosixPath
import gzip, hashlib, json, re, subprocess, tarfile

FOUNDATION = "P196.Foundations.LychrelDigitSums"
RECEIVED = "P196.Actual196NongrowthAdjacency.OneNineTwelveIncomingProfile"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CHECKER_SHA = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"

def require(value, message):
    if not value:
        raise RuntimeError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def pins(data):
    return {"bytes": len(data), "sha256": sha(data), "git_blob": git_blob(data)}

def no_duplicates(items):
    result = {}
    for key, value in items:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def parse(data):
    return json.loads(data.decode("utf-8"), object_pairs_hook=no_duplicates)

def read_json(path):
    return parse(Path(path).read_bytes())

def relative(name):
    require(isinstance(name, str) and name and "\0" not in name and "\\" not in name, "Invalid relative path")
    path = PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts and str(path) == name.rstrip("/"), "Unsafe or noncanonical path")
    require(str(path) not in ("", "."), "Empty relative path")
    return Path(*path.parts)

def module_path(module, suffix):
    require(re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+", module) is not None, "Invalid module")
    return relative(module.replace(".", "/") + suffix)

def write_new(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)

def write_json(path, value):
    write_new(path, (json.dumps(value, sort_keys=True, indent=2) + "\n").encode())

def ensure_commit(root, commit, fetched):
    require(re.fullmatch(r"[0-9a-f]{40}", commit or "") is not None, "Missing immutable Git commit")
    if commit in fetched:
        return
    exists = subprocess.run(["git", "-C", str(root), "cat-file", "-e", commit + "^{commit}"],
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=60).returncode == 0
    if not exists:
        subprocess.run(["git", "-C", str(root), "fetch", "--no-tags", "--depth=1", "origin", commit],
            check=True, timeout=180)
    subprocess.run(["git", "-C", str(root), "cat-file", "-e", commit + "^{commit}"], check=True, timeout=60)
    fetched.add(commit)

def git_member(root, origin, maximum, fetched, reads):
    commit, path = origin["commit"], str(relative(origin["path"]))
    require(isinstance(origin["bytes"], int) and 0 <= origin["bytes"] <= maximum, "Pinned Git member exceeds cap")
    require(re.fullmatch(r"[0-9a-f]{40}", origin["git_blob"]) is not None, "Missing Git blob pin")
    require(re.fullmatch(r"[0-9a-f]{64}", origin["sha256"]) is not None, "Missing SHA256 pin")
    ensure_commit(root, commit, fetched)
    target = commit + ":" + path
    actual_blob = subprocess.check_output(["git", "-C", str(root), "rev-parse", target], timeout=60).decode().strip()
    actual_size = int(subprocess.check_output(["git", "-C", str(root), "cat-file", "-s", target], timeout=60))
    require(actual_blob == origin["git_blob"] and actual_size == origin["bytes"], "Actual Git path pin mismatch")
    data = subprocess.check_output(["git", "-C", str(root), "show", target], timeout=120)
    require(pins(data) == {k: origin[k] for k in ("bytes", "sha256", "git_blob")}, "Complete Git bytes mismatch")
    reads.append({"commit": commit, "path": path, **pins(data)})
    return data

class BoundedReader:
    def __init__(self, stream, maximum):
        self.stream = stream
        self.maximum = maximum
        self.total = 0
    def read(self, size=-1):
        remaining = self.maximum + 1 - self.total
        require(remaining > 0, "Decompressed stream exceeds cap")
        if size is None or size < 0:
            size = remaining
        data = self.stream.read(min(size, remaining))
        self.total += len(data)
        require(self.total <= self.maximum, "Decompressed stream exceeds cap")
        return data

def install(context, row, role, data):
    require(len(data) == row[role]["bytes"] and sha(data) == row[role]["sha256"], "Provider source/object pin differs")
    suffix = ".lean" if role == "source" else ".olean"
    path = context / module_path(row["module"], suffix)
    if path.exists():
        require(path.is_file() and path.read_bytes() == data, "Refusing changed provider overwrite")
    else:
        write_new(path, data)
    path.chmod(0o444)
    if role == "source":
        imports = [line.strip()[7:] for line in data.decode("utf-8").splitlines() if line.strip().startswith("import ")]
        require(imports == row["imports"], "Provider source imports differ")
    return {"path": str(path.relative_to(context)), "bytes": len(data), "sha256": sha(data)}

def validate_authorities(here, union, inventory, native):
    coverage = read_json(here / "original-foundation-acceptance.json")
    require(coverage["status"] == "EXACT_ACCEPTED_DEPENDENCY_RESTORATION_ONLY", "Old acceptance authority differs")
    require(coverage["toolchain"] == "leanprover/lean4:v4.19.0", "Old toolchain differs")
    require(coverage["new_compilation_performed"] is False and coverage["new_kernel_replay_performed"] is False, "Old authority claims a new replay")
    rows = coverage["coverage"]
    by_module = {row["module"]: row for row in rows}
    require(len(by_module) == len(rows), "Duplicate old acceptance module")
    selected = [row for row in union["providers"] if row["restoration"] == "carrier85"]
    require(len(selected) == 85, "Wrong carrier provider count")
    key_count = 0
    for row in selected:
        for role in ("source", "object"):
            name = row[role]["member"]
            relative(name)
            require(inventory[name] == {k: row[role][k] for k in ("bytes", "sha256")}, "Carrier selection differs from whole inventory")
        if row["acceptance_kind"] == "EXISTING_ACCEPTED_KERNEL_KEY":
            entry = by_module[row["module"]]
            require(entry["accepted_kernel_key"] == row["accepted_key"], "Old accepted key differs")
            for role, suffix in (("source", ".lean"), ("object", ".olean")):
                wanted = "lean/" + str(module_path(row["module"], suffix))
                matches = [f for f in entry["files"] if f["path"] == wanted]
                require(len(matches) == 1 and {k: matches[0][k] for k in ("bytes", "sha256")} ==
                    {k: row[role][k] for k in ("bytes", "sha256")}, "Old accepted source/object differs")
            key_count += 1
        else:
            require(row["acceptance_kind"] == "ORIGINAL_NATIVE_PASS_WITHOUT_CANONICAL_KEY", "Unknown carrier acceptance authority")
    require(key_count == 83 and len(native["records"]) == 2, "Wrong accepted authority partition")
    for item in native["records"]:
        matches = [r for r in selected if r["module"] == item["module"]]
        require(len(matches) == 1, "Native accepted provider not selected exactly once")
        row, record = matches[0], item["record"]
        require(record["module"] == row["module"] and record["status"] == "passed", "Native authority is not accepted")
        require(record["same_object_preserved"] is True and record["accepted_dependency_rebuilds"] == 0 and record["accepted_dependency_replays"] == 0, "Old native authority replay mode differs")
        require(record["canonical_accepted_module_key"] is None and record["target_lake_trace"] is None, "Invented native canonical key")
        require(record["official_checker"]["toolchain"] == "leanprover/lean4:v4.19.0" and
            record["official_checker"]["executable_sha256"] == CHECKER_SHA, "Original official checker differs")
        require(all(set(values) <= ALLOWED for values in record["observed_axioms"].values()), "Unapproved old native axiom")
        for role in ("source", "object"):
            require({k: record[role][k] for k in ("bytes", "sha256")} ==
                {k: row[role][k] for k in ("bytes", "sha256")}, "Native accepted source/object differs")
        require(inventory[item["member"]] == {k: item["pin"][k] for k in ("bytes", "sha256")}, "Native accepted record pin differs")
        receipts = record["actual_stage_receipts"]
        require(len(receipts) == 6 and sum(name.endswith(".json") for name in receipts) == 3 and
            sum(name.endswith(".log") for name in receipts) == 3, "Original three-stage receipt set differs")
        for name, pin in receipts.items():
            require(inventory[item["stage_prefix"] + name] == pin, "Original stage byte binding differs")
    return selected

def assemble_archive(here, work, evidence, manifest, root, fetched, reads):
    require(manifest["format"] == "tar.gz" and manifest["bytes"] == 30703875 and
        manifest["sha256"] == "b6ed8f7f9ac6766186b436d9ae6362ed3282622fde9e394d4dafcb79327deea5", "Wrong frozen carrier")
    require(manifest["commit"] == "65c04074009dfc15152cc169b9ed002d34653964" and len(manifest["parts"]) == 8, "Wrong Git carrier identity")
    original = manifest["original_parts_manifest"]
    original_pin = {"commit": manifest["commit"], "path": original["path"],
        "git_blob": original["blob"], "bytes": original["bytes"], "sha256": original["sha256"]}
    original_bytes = git_member(root, original_pin, 16384, fetched, reads)
    write_new(evidence / "carrier85-original-parts-manifest.json", original_bytes)
    archive = work / "carrier85.tar.gz"
    running, offset = hashlib.sha256(), 0
    with archive.open("xb") as output:
        for index, part in enumerate(manifest["parts"]):
            require(part["index"] == index and part["offset"] == offset and part["commit"] == manifest["commit"], "Carrier part order differs")
            data = git_member(root, part, manifest["max_part_bytes"], fetched, reads)
            output.write(data)
            running.update(data)
            offset += len(data)
    require(offset == manifest["bytes"] and running.hexdigest() == manifest["sha256"], "Whole Git carrier pin differs")
    require(archive.stat().st_size == offset, "Assembled carrier size differs")
    return archive

def restore_carrier(here, context, work, evidence, union, root, fetched, reads):
    manifest = read_json(here / "CARRIER85_MANIFEST.json")
    inventory_raw = (here / "CARRIER85_INVENTORY.json").read_bytes()
    inventory = parse(inventory_raw)
    native = read_json(here / "CARRIER85_NATIVE_ACCEPTANCES.json")
    require(len(inventory) == manifest["expected_regular_members"] == 605, "Whole inventory count differs")
    require(sum(x["bytes"] for x in inventory.values()) == manifest["expected_regular_file_bytes"] == 105944620, "Whole inventory size differs")
    require(manifest["max_decompressed_bytes"] == 134217728 and manifest["max_member_bytes"] == 13922984 and manifest["max_part_bytes"] == 4194304, "Carrier caps differ")
    checksum_name = "SHA256SUMS.json"
    require(checksum_name not in inventory, "Checksum inventory must exclude its own member")
    require(pins(inventory_raw) == {"bytes": 111032,
        "sha256": "bdabafc2d9397caabc41396799105d1a16ce4e6756faf722f0093e2bd14ae04a",
        "git_blob": "3f02e3eb0118670b5197d325f79217d3fb2d56c2"}, "Frozen checksum manifest differs")
    archive_inventory = dict(inventory)
    archive_inventory[checksum_name] = {"bytes": len(inventory_raw), "sha256": sha(inventory_raw)}
    selected = validate_authorities(here, union, inventory, native)
    wanted = {}
    for row in selected:
        for role in ("source", "object"):
            name = row[role]["member"]
            require(name not in wanted, "Duplicate selected carrier member")
            wanted[name] = (row, role)
    metadata_names = {x["member"] for x in native["records"]}
    for item in native["records"]:
        metadata_names.update(item["stage_prefix"] + name for name in item["record"]["actual_stage_receipts"])
    require(len(wanted) == 170 and len(metadata_names) == 14, "Unexpected selected carrier role count")
    require(checksum_name not in wanted and checksum_name not in metadata_names, "Checksum member overlaps selected roles")
    metadata_names.add(checksum_name)
    archive = assemble_archive(here, work, evidence, manifest, root, fetched, reads)
    observed, installed, metadata = set(), {}, {}
    total, selected_bytes, entries = 0, 0, 0
    with archive.open("rb") as compressed, gzip.GzipFile(fileobj=compressed, mode="rb") as stream:
        bounded = BoundedReader(stream, manifest["max_decompressed_bytes"])
        with tarfile.open(fileobj=bounded, mode="r|") as tar:
            for member in tar:
                entries += 1
                require(entries <= 4096, "Too many carrier entries")
                name = str(relative(member.name))
                if member.isdir():
                    require(any(path.startswith(name + "/") for path in inventory), "Unbound archive directory")
                    continue
                require(member.isfile() and not member.issparse(), "Nonregular or sparse carrier member")
                require(name in archive_inventory and name not in observed, "Unexpected or duplicate carrier member")
                expected = archive_inventory[name]
                require(member.size == expected["bytes"] and member.size <= manifest["max_member_bytes"], "Carrier member size differs")
                source = tar.extractfile(member)
                require(source is not None, "Missing carrier member stream")
                digest, count, chunks = hashlib.sha256(), 0, []
                keep = name in wanted or name in metadata_names
                while True:
                    block = source.read(min(1024 * 1024, expected["bytes"] + 1 - count))
                    if not block:
                        break
                    count += len(block)
                    require(count <= expected["bytes"], "Carrier member overflow")
                    digest.update(block)
                    if keep:
                        chunks.append(block)
                require(count == expected["bytes"] and digest.hexdigest() == expected["sha256"], "Carrier member bytes differ")
                observed.add(name)
                total += count
                if keep:
                    data = b"".join(chunks)
                    selected_bytes += len(data)
                    require(selected_bytes <= 67108864, "Selected carrier material exceeds bounded budget")
                    if name in wanted:
                        row, role = wanted[name]
                        installed.setdefault(row["module"], {})[role] = install(context, row, role, data)
                    else:
                        require(len(data) <= 1048576, "Original receipt exceeds JSON/log cap")
                        if name == checksum_name:
                            require(data == inventory_raw, "Carrier checksum manifest bytes differ")
                        metadata[name] = data
                        write_new(evidence / "carrier85-original-evidence" / relative(name), data)
        while bounded.read(1024 * 1024):
            pass
        decompressed = bounded.total
    require(observed == set(archive_inventory) and
        total == manifest["expected_regular_file_bytes"] + len(inventory_raw), "Incomplete whole archive verification")
    require(metadata[checksum_name] == inventory_raw, "Missing or changed checksum manifest")
    require(set(installed) == {row["module"] for row in selected} and all(set(x) == {"source", "object"} for x in installed.values()), "Incomplete carrier provider restoration")
    for item in native["records"]:
        raw = metadata[item["member"]]
        require(pins(raw) == item["pin"] and parse(raw) == item["record"], "Actual accepted receipt differs from frozen original")
        for name, pin in item["record"]["actual_stage_receipts"].items():
            raw = metadata[item["stage_prefix"] + name]
            require({"bytes": len(raw), "sha256": sha(raw)} == pin, "Actual original stage bytes differ")
    return {"status": "VERIFIED_GIT_CARRIER_SOURCE_OBJECTS", "provider_count": 85,
        "whole_archive": {"bytes": manifest["bytes"], "sha256": manifest["sha256"]},
        "parts": 8, "regular_members": len(observed), "regular_file_bytes": total,
        "inventory_members": len(inventory), "inventory_file_bytes": manifest["expected_regular_file_bytes"],
        "checksum_manifest": {"member": checksum_name, **pins(inventory_raw)},
        "decompressed_bytes": decompressed, "selected_bytes": selected_bytes, "providers": installed,
        "existing_keys_matched": 83, "native_records_matched": 2, "canonical_keys_recomputed": 0,
        "old_proof_processes": 0, "original_artifact_requests": 0}

def receiving_ready(here):
    binding = read_json(here / "RECEIVING_BINDING.json")
    require(binding["schema"] == "p196-received-module-git-binding-v1" and binding["ready"] is True, "Received1912 Git binding is pending")
    require(binding["status"] == "VERIFIED_BOUND_ROOT_RECEIVING" and binding["module"] == RECEIVED, "Wrong receiving binding")
    require(binding["descriptor_local_file"] == "RECEIVED_1912.json", "Unexpected local descriptor")
    origin = binding["descriptor_origin"]
    require(isinstance(origin, dict) and re.fullmatch(r"[0-9a-f]{40}", origin.get("commit", "")) is not None, "No actual descriptor origin")
    raw = (here / "RECEIVED_1912.json").read_bytes()
    require(pins(raw) == {k: origin[k] for k in ("bytes", "sha256", "git_blob")}, "Local receiving descriptor pin differs")
    descriptor = parse(raw)
    require(descriptor["schema"] == "p196-verified-original-module-receiving-v1" and
        descriptor["status"] == "VERIFIED" and descriptor["module"] == RECEIVED, "No verified1912 custody")
    require(binding["source_origin"] == descriptor["carrier"]["members"]["source"] and
        binding["object_origin"] == descriptor["carrier"]["members"]["object"], "Receiving origin pointers differ")
    return binding, descriptor, raw

def restore_received(here, context, evidence, union, root, fetched, reads):
    binding, descriptor, local = receiving_ready(here)
    actual = git_member(root, binding["descriptor_origin"], 1048576, fetched, reads)
    require(actual == local, "Actual immutable descriptor differs")
    expected = read_json(here / "RECEIVER_EXPECTED_PLAN.json")
    native_expected = read_json(here / "NATIVE_1912_EXPECTED.json")
    record = expected["accepted_record"]
    require(native_expected["accepted_record"] == record, "Native result and receiver record differ")
    require(descriptor["original"] == expected["original"] and descriptor["original_terminal"] == expected["terminal"], "Received original identity differs")
    require(descriptor["accepted_record"] == record and descriptor["stage_receipts"] == record["stage_receipts"], "Received accepted record differs")
    require(descriptor["received_original_requests"] == 1 and descriptor["accepted_proof_processes"] == 0 and
        descriptor["native_processes"] == 0 and descriptor["ref_mutations"] == 0 and descriptor["canonical_key"] is None, "Receiver changed proof or request scope")
    require(descriptor["original196_status"] == "UNDECIDED", "Receiver claims mathematical closure")
    for role in ("source", "audit"):
        require(descriptor[role] == expected[role], "Received source/audit pin differs")
    require({k: descriptor["object"][k] for k in ("bytes", "sha256")} == expected["object"], "Received object pin differs")
    carrier = descriptor["carrier"]
    require(carrier["format"] == "immutable-git-members", "Nonportable receiving format")
    ensure_commit(root, carrier["commit"], fetched)
    tree = subprocess.check_output(["git", "-C", str(root), "rev-parse", carrier["commit"] + "^{tree}"], timeout=60).decode().strip()
    require(tree == carrier["tree"], "Actual receiver data tree differs")
    path = RECEIVED.replace(".", "/")
    wanted = {"source": "actual-target-files/" + path + ".lean",
        "object": "actual-target-files/" + path + ".olean",
        "audit": "original-target-inputs/" + RECEIVED + "/audit.lean.txt",
        "accepted_record": "accepted-modules/" + RECEIVED + ".json",
        "dependency_context": "dependency-context.json", "run_identity": "actual-run-identity.json",
        "artifact_bindings": "artifact-bindings.json", "compile_receipt": "stages/01-compile.json",
        "replay_receipt": "stages/01-replay.json", "audit_receipt": "stages/01-audit.json"}
    require(set(carrier["members"]) == set(wanted), "Wrong received member roles")
    members, total = {}, 0
    for role, name in wanted.items():
        origin = carrier["members"][role]
        require(origin["commit"] == carrier["commit"] and origin["original_member"] == name, "Mixed receiver member origin")
        cap = 4194304 if role in ("source", "object", "audit") else 1048576
        data = git_member(root, origin, cap, fetched, reads)
        total += len(data)
        require(total <= 16777216, "Received member total exceeds cap")
        members[role] = data
        write_new(evidence / "received1912-members" / role, data)
    for role in ("source", "object", "audit"):
        require(pins(members[role]) == descriptor[role], "Actual received bytes differ")
    require(parse(members["accepted_record"]) == record, "Actual accepted record differs")
    artifact_binding = parse(members["artifact_bindings"])
    require(artifact_binding["head"] == expected["original"]["head"] and artifact_binding["mode"] == "standalone", "Original artifact binding differs")
    for role, name in wanted.items():
        if role != "artifact_bindings":
            require(artifact_binding["files"][name] == {"bytes": len(members[role]), "sha256": sha(members[role])}, "Original selected member inventory differs")
    identity = parse(members["run_identity"])
    require(identity["source_commit"] == expected["original"]["head"] and
        identity["github_run_id"] == str(expected["original"]["run_id"]) and
        identity["github_run_attempt"] == str(expected["original"]["run_attempt"]) and
        identity["github_job"] == "standalone" and identity["mode"] == "standalone", "Original run identity differs")
    require(identity["canonical_verifier_invoked"] is False and identity["canonical_ledger_written"] is False, "Original identity uses canonical mutation")
    dependency = parse(members["dependency_context"])
    require(pins(members["dependency_context"]) == descriptor["dependency_context"] and
        sha(members["dependency_context"]) == record["dependency_context_sha256"], "Original dependency context pin differs")
    require(dependency["status"] == "RESTORED_ORIGINAL_ACCEPTED_CONTEXT" and
        dependency["head"] == expected["original"]["head"] and dependency["mode"] == "standalone", "Original dependency context identity differs")
    require(dependency["old_module_count"] == len(dependency["dependencies"]) == 6 and
        dependency["source_object_files"] == 12, "Original dependency context cardinality differs")
    require(dependency["old_builds"] == dependency["old_replays"] == dependency["new_tool_builds"] == 0 and
        dependency["lake_trace_synthesized"] is False and dependency["ledger_written"] is False, "Original dependency execution differs")
    require(dependency["toolchain"]["checker"]["sha256"] == record["checker"]["sha256"] == CHECKER_SHA, "Original checker pin differs")
    expected_stages = {"01-compile": "compile_receipt", "01-replay": "replay_receipt", "01-audit": "audit_receipt"}
    require(len(record["stage_receipts"]) == 3 and {x["name"] for x in record["stage_receipts"]} == set(expected_stages), "Original stage set differs")
    for item in record["stage_receipts"]:
        role = expected_stages[item["name"]]
        require(wanted[role] == "stages/" + item["name"] + ".json", "Stage filename differs")
        raw = members[role]
        stage = parse(raw)
        kind = item["name"].split("-")[1]
        require(item["status"] == stage["status"] == "PASS" and sha(raw) == item["sha256"], "Original stage status or bytes differ")
        require(stage["module"] == RECEIVED and stage["kind"] == kind and stage["returncode"] == 0, "Original stage role differs")
        require(stage["timed_out"] is False and stage["interrupted"] is False and
            stage["failure"] is None and stage["warning_seen"] is False, "Original stage has a failure")
        require(stage["dependency_context_sha256"] == record["dependency_context_sha256"], "Original stage context differs")
        require(stage["source_hashes_before"] == stage["source_hashes_after"] and
            stage["source_hashes_before"][RECEIVED] == record["source_sha256"], "Original stage source changed")
        require(stage["object_hashes_after"][RECEIVED] == record["object"], "Original stage object differs")
        if kind == "compile":
            require(stage["object_hashes_before"][RECEIVED] is None, "Original compile did not start clean")
        else:
            require(stage["object_hashes_before"] == stage["object_hashes_after"], "Original replay/audit changed an object")
        for module, pin in stage["direct_dependency_bindings"].items():
            require(module in dependency["dependencies"] and dependency["dependencies"][module]["object"] == pin, "Original direct dependency binding differs")
    require(record["status"] == "STANDALONE_ACCEPTED_MODULE" and record["module"] == RECEIVED, "Original module was not accepted")
    require(record["canonical_replay_key"] is None and record["trace"] is None and
        record["canonical_verifier_invoked"] is False and record["ledger_written"] is False, "Invented original canonical acceptance")
    require(record["old_module_builds"] == record["old_module_replays"] == record["old_mathematical_credit"] == 0, "Original accepted dependency credit differs")
    require(record["source_bytes"] == descriptor["source"]["bytes"] and
        record["source_sha256"] == descriptor["source"]["sha256"] and
        record["object"] == {k: descriptor["object"][k] for k in ("bytes", "sha256")}, "Original accepted source/object mismatch")
    require(len(record["endpoints"]) == record["explicit_imported_types"] == 1 and
        set(record["observed_axioms"]) == set(record["endpoints"]), "Original full endpoint/audit set differs")
    require(all(set(values) <= ALLOWED for values in record["observed_axioms"].values()), "Unapproved original axiom")
    rows = [row for row in union["providers"] if row["module"] == RECEIVED and row["restoration"] == "received1912"]
    require(len(rows) == 1, "Received provider is not selected exactly once")
    row = rows[0]
    require(row["accepted_key"] is None and row["acceptance_kind"] == "ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT", "Received provider authority differs")
    installed = {role: install(context, row, role, members[role]) for role in ("source", "object")}
    write_new(evidence / "VERIFIED1912.json", actual)
    return {"status": "VERIFIED_RECEIVED_GIT_SOURCE_OBJECT", "module": RECEIVED, "providers": {RECEIVED: installed},
        "descriptor_origin": binding["descriptor_origin"], "accepted_record_sha256": sha(members["accepted_record"]),
        "stage_count": 3, "current_original_artifact_requests": 0, "prior_receiver_original_requests": 1,
        "accepted_proof_processes": 0, "native_processes": 0, "canonical_key": None}

def restore(here, context, evidence, work, old, root):
    here, context, evidence, work, root = map(Path, (here, context, evidence, work, root))
    union = read_json(here / "PROVIDER_UNION.json")
    require(union["schema"] == "p196-union91-restoration-plan-v1", "Wrong union restoration schema")
    require(union["provider_count"] == 91 and union["legacy_module_count"] == 6 and
        union["legacy_graft_count"] == 111 and union["carrier_provider_count"] == 85 and
        union["additional_carrier_provider_count"] == 84 and union["received_provider_count"] == 1, "Wrong union counts")
    rows = union["providers"]
    by_module = {row["module"]: row for row in rows}
    require(len(rows) == len(by_module) == 91, "Duplicate union provider")
    require(set(old) == set(union["legacy_modules"]) and len(old) == 6 and FOUNDATION in old, "Legacy context differs")
    require(sum(row["restoration"] == "carrier85" for row in rows) == 85 and
        sum(row["restoration"] == "old6" for row in rows) == 5 and
        sum(row["restoration"] == "received1912" for row in rows) == 1, "Wrong provider restoration partition")
    require(by_module[FOUNDATION]["restoration"] == "carrier85" and
        by_module[RECEIVED]["restoration"] == "received1912", "Foundation overlap or received provider differs")
    for module, item in old.items():
        row = by_module[module]
        for role in ("source", "object"):
            path = context / module_path(module, ".lean" if role == "source" else ".olean")
            data = path.read_bytes()
            require(len(data) == row[role]["bytes"] and sha(data) == row[role]["sha256"], "Legacy provider disagrees with union")
            require(item[role + "_sha256"] == row[role]["sha256"], "Legacy adapter pin differs")
    receiving_ready(here)
    restore_work = work / "union91-restoration"
    restore_evidence = evidence / "union91-restoration"
    restore_work.mkdir(exist_ok=False)
    restore_evidence.mkdir(parents=True, exist_ok=False)
    fetched, reads = set(), []
    try:
        carrier = restore_carrier(here, context, restore_work, restore_evidence, union, root, fetched, reads)
        received = restore_received(here, context, restore_evidence, union, root, fetched, reads)
        order = union["order"]
        require(len(order) == len(set(order)) == 91 and set(order) == set(by_module), "Wrong union order")
        seen, actual = set(), {}
        for module in order:
            row = by_module[module]
            imports = row["imports"]
            require(all(item == "Std" or item in seen for item in imports), "Provider is outside the topological closure")
            source = context / module_path(module, ".lean")
            obj = context / module_path(module, ".olean")
            source_bytes, object_bytes = source.read_bytes(), obj.read_bytes()
            require(len(source_bytes) == row["source"]["bytes"] and sha(source_bytes) == row["source"]["sha256"], "Restored provider source mismatch")
            require(len(object_bytes) == row["object"]["bytes"] and sha(object_bytes) == row["object"]["sha256"], "Restored provider object mismatch")
            actual_imports = [line.strip()[7:] for line in source_bytes.decode("utf-8").splitlines() if line.strip().startswith("import ")]
            require(actual_imports == imports, "Restored provider imports mismatch")
            source.chmod(0o444)
            obj.chmod(0o444)
            actual[module] = {"source": {"bytes": len(source_bytes), "sha256": sha(source_bytes)},
                "object": {"bytes": len(object_bytes), "sha256": sha(object_bytes)}, "imports": imports}
            old[module] = {"source_bytes": len(source_bytes), "source_sha256": sha(source_bytes),
                "object_bytes": len(object_bytes), "object_sha256": sha(object_bytes),
                "imports": imports, "restoration": row["restoration"], "accepted_key": row["accepted_key"],
                "acceptance_kind": row["acceptance_kind"]}
            seen.add(module)
        require(set(old) == seen and len(old) == 91, "Restored provider union is incomplete")
        require(not list(context.rglob("*.trace")) and not list(context.rglob("kernel-replay-ok.json")), "Unexpected trace or replay ledger")
        result = {"status": "VERIFIED", "provider_count": 91, "source_object_files": 182,
            "legacy_module_count": 6, "legacy_graft_count": 111, "carrier": carrier, "received1912": received,
            "providers": actual, "git_reads": reads, "original_artifact_requests": 0,
            "accepted_proof_processes": 0, "native_processes": 0, "ref_mutations": 0,
            "new_canonical_keys": 0, "new_trace_files": 0, "original196_status": "UNDECIDED"}
        write_json(restore_evidence / "RESTORATION_RESULT.json", result)
        return result
    except BaseException as error:
        write_json(restore_evidence / "RESTORATION_FAILURE.json", {
            "status": "FAILED_NO_NATIVE_AUTHORIZATION", "error_type": type(error).__name__, "error": str(error),
            "git_reads": reads, "original_artifact_requests": 0, "accepted_proof_processes": 0,
            "native_processes": 0, "ref_mutations": 0})
        raise
