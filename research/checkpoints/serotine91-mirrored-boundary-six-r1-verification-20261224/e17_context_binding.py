"""Validate the immutable, already accepted E17 context and actual copied bytes.

This module performs no I/O, subprocess launch, provider request, or proof execution.
"""
import hashlib
import json

MODULE = "P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming"
FOUNDATION = "P196.Foundations.LychrelDigitSums"
CONTEXT = {"bytes": 284854, "sha256": "2825c9a311744d4101f94b37e81f8abe6c439bae45afb6c296d64b57be41aa80",
           "git_blob": "a9f7276f94a59690b56bc4e732d5e276c73e647a"}
ADMISSION = {"bytes": 22424, "sha256": "545d511aea054e346a11088753e003307985add6db05f95cb21114388e9aa861",
             "git_blob": "f93b69f1ed46931473590e7d7ee4aa929a54ff2d"}
REUSE = {"bytes": 4511, "sha256": "7c93886ac5863f5e7736321d3948d43fc50a3ee3db376986c63193343823731d",
         "git_blob": "2142165466991f53de1c4740624a4e7ab64df07c"}
MANIFEST = {"bytes": 12969, "sha256": "f0415f39041a2cc22ee926cef54851b6d595ef252036a74a85191eccef9ce5ba",
            "git_blob": "80c0889bdcdd078d4cff4f1cefb287fa2b92aa29"}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def pin(raw):
    require(isinstance(raw, bytes), "Actual byte string required")
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def shape(item):
    return {key: item[key] for key in ("bytes", "sha256", "git_blob")}

def validate_context(context_raw, foundation, toolchain, checker_commit, runtime, parse_axioms, native_processes):
    require(native_processes == 0, "Existing E17 validation cannot launch native")
    require(pin(context_raw) == CONTEXT, "Exact existing E17 context packet required")
    packet = json.loads(context_raw)
    require(packet["schema"] == "p196-generic-three-existing-e17-copy-only-context-v1"
            and packet["new_native_acceptance"] == 0, "Existing context authority differs")
    files = {}
    require(len(packet["files"]) == 40, "Complete existing E17 context required")
    for name, entry in packet["files"].items():
        body = entry["content"].encode("utf-8")
        require(pin(body) == shape(entry), "Existing context file differs: " + name)
        files[name] = body
    require(pin(files["CONSOLE_MEMBER_MANIFEST.json"]) == MANIFEST
            and pin(files["ROOT_REUSE_CUSTODY_BINDING.json"]) == REUSE
            and pin(files["custody/ROOT_NATIVE_ACCEPTANCE.json"]) == ADMISSION,
            "Actual original Root authority or later custody binding differs")
    manifest = json.loads(files["CONSOLE_MEMBER_MANIFEST.json"])
    root = json.loads(files["custody/ROOT_NATIVE_ACCEPTANCE.json"])
    later = json.loads(files["ROOT_REUSE_CUSTODY_BINDING.json"])
    descriptor = json.loads(files["ACCEPTED_IMPORT.json"])
    require(root["module"] == MODULE
            and root["status"] == "PASS_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL1_AXIOMS"
            and root["all_checks_pass"] is True
            and root["checks_count"] == len(root["checks"]) == 100
            and all(item["pass"] is True for item in root["checks"]),
            "Exact original E17 Root acceptance required")
    require(root["candidate"] == "3894e542e87997f6e05cf1aed27589a7498b06c1"
            and root["run"] == 51951524217 and root["job"] == 160624276555 and root["attempt"] == 1
            and all(manifest[key] == root[key] for key in ("candidate", "run", "job", "attempt")),
            "Exact original E17 run identity required")
    require(later["binding"]["commit"] == "b72c528b4288e9776d6d5c41196e6b3d65858267"
            and later["binding"]["tree"] == "41a65c5c869c8c78f526bae3c37ab7166951ab33"
            and later["binding"]["prefix"] == "reports/research/Direct196Nongrowth/MirroredSeventeenNineIncomingR3/51951524217_1",
            "Actual later E17 custody location required")
    require(later["accepted_authority"]["acceptance"] == ADMISSION
            and later["accepted_authority"]["accepted_key"] == root["group"],
            "Later custody binding must refer to the unchanged original admission")
    intake = later["accepted_authority"]["original_intake"]
    require(intake["status"] == "CLOSED_COMPLETE_ORIGINAL_LOG_CUSTODY"
            and intake["log"] == 1 and intake["archive"] == 0,
            "Original E17 acquisition remains closed")
    require(root["remote_object_custody"]["binary_readback_attempt"]["status"] == "TOOL_REJECTED_NON_UTF8"
            and later["execution"]["binary_readback_this_recovery"] == 0,
            "Earlier failed UTF8 read must remain historical")
    encoded = [item for item in later["accepted_authority"]["complete_prior_readbacks"]
               if item["path"] == "original-object.olean.base64"]
    require(len(encoded) == 1 and encoded[0]["complete_body_exact"] is True
            and shape(encoded[0]) == {"bytes": 3000044,
                "sha256": "c0739583d0e084e44c3de16034b598b2c29441b451ca54938dd12d76f59bb877",
                "git_blob": "39ec843efdc41eb04a743631c25edbc1f59f1406"},
            "Root's later complete encoded-object readback required")
    require(manifest["decoded_members"] == 30 and len(manifest["files"]) == 38
            and len(manifest["absent_members"]) == 1,
            "Complete original thirty-member context and absent trace required")
    missing = []
    for entry in manifest["files"]:
        name = "custody/" + entry["path"]
        if name in files:
            require(pin(files[name]) == shape(entry), "Original custody byte mismatch: " + name)
        else:
            require(entry.get("binary") or entry["path"] in {
                "original-whole-job.log", "original-object.olean.base64"},
                "Required original text missing: " + name)
            missing.append(entry["path"])
    require(len(missing) == 3, "Only original object/log/encoded-object bodies may be references")
    prefix = "custody/original/r91-mirrored-seventeen-nine-incoming-"
    local = prefix + "run/modules/00-ElevenFiveFourMirroredSeventeenNineIncoming/"
    prepared_raw = files[prefix + "prepare/packet/control.json"]
    run_raw = files[prefix + "run/control.json"]
    prepared, running = json.loads(prepared_raw), json.loads(run_raw)
    aggregate = json.loads(files[prefix + "run/result.json"])
    result = json.loads(files[local + "result.json"])
    reuse = json.loads(files[local + "evidence/dependency-reuse.json"])
    require(prepared == running
            and pin(prepared_raw) == descriptor["original_context"]["prepared_control"]
            and pin(run_raw) == descriptor["original_context"]["run_control"]
            and result["control_sha256"] == pin(prepared_raw)["sha256"],
            "Preserve distinct exact JSON encodings and prepared-control result binding")
    require(prepared["toolchain"] == toolchain and prepared["checker_commit"] == checker_commit
            and prepared["runtime"] == runtime,
            "Original E17 compiler/checker/runtime identity differs")
    require(len(prepared["modules"]) == 1 and prepared["modules"][0]["module"] == MODULE,
            "Original single E17 target required")
    row = prepared["modules"][0]
    require(row["imports"] == [FOUNDATION] and prepared["dependencies"] == {FOUNDATION: foundation}
            and reuse["original_dependencies"] == prepared["dependencies"]
            and reuse["accepted_prior_targets"] == [],
            "Exact original Foundation-only dependency context required")
    require(reuse == root["dependency_reuse"]
            and reuse["dependency_compilations"] == reuse["dependency_replays"] == 0
            and prepared["dependency_compilations"] == prepared["dependency_replays"] == 0
            and result["dependency_compilations"] == result["dependency_replays"] == 0,
            "Accepted dependency native work must remain zero")
    endpoint = MODULE + ".physical_mirrored_seventeen_nine_incoming"
    require(row["endpoints"] == result["endpoints"] == root["endpoints"] == [endpoint]
            and len(row["type_examples"]) == 1
            and row["type_examples"] == result["explicit_type_examples"]
            and root["full_endpoint_example"] == row["type_examples"][0]
            and result["full_type_examples"] == 1,
            "Exact full1 endpoint and complete imported type required")
    source_path = prefix + "run/work/" + MODULE.replace(".", "/") + ".lean"
    source, audit = files[source_path], files[local + "ImportedAudit.lean"]
    require(pin(source) == root["source"] == descriptor["source"]
            and pin(audit) == root["audit"] == descriptor["audit"]
            and row["source_bytes"] == len(source) and row["audit_bytes"] == len(audit)
            and row["source_sha256"] == result["source_sha256"] == root["source"]["sha256"]
            and row["audit_sha256"] == result["audit_sha256"] == root["audit"]["sha256"],
            "Actual accepted source and full audit byte identities required")
    require(audit.decode() == row["audit_header"] + "\n".join(row["type_examples"]) + "\n"
            + "".join("#print axioms " + name + "\n" for name in row["endpoints"]),
            "Literal full imported audit differs")
    require(result["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
            and result["native_processes"] == 3 and len(result["records"]) == 3
            and result["records"] == root["native_records"],
            "Complete actual three-stage original result required")
    require(aggregate["status"] == "ONE_MODULE_ONE_ENDPOINT_PASS"
            and aggregate["native_processes"] == 3 and len(aggregate["accepted_modules"]) == 1,
            "Complete actual original aggregate required")
    object_pin = {"bytes": root["object"]["bytes"], "sha256": root["object"]["sha256"],
                  "git_blob": root["object"]["git_blob_sha1"]}
    require(object_pin == descriptor["object"]
            and result["object_bytes"] == object_pin["bytes"]
            and result["object_sha256"] == object_pin["sha256"]
            and root["object"] == manifest["object"] == later["object"],
            "Same accepted object must bind original stages and later custody")
    for index, stage in enumerate(("compile", "replay", "audit")):
        record = json.loads(files[local + "evidence/" + stage + ".json"])
        log = files[local + "evidence/" + stage + ".log"]
        require(record == result["records"][index] and record["stage"] == stage
                and record["status"] == "PASS" and record["exit_code"] == 0,
                stage + ": complete original successful record required")
        require(record["limits"] == {"memory_bytes": 8589934592, "cpu_seconds": 1200, "wall_seconds": 1200},
                stage + ": unchanged original native limits required")
        require(record["object_sha256"] == object_pin["sha256"]
                and (index == 0 or record["input_object_sha256"] == object_pin["sha256"])
                and pin(log)["sha256"] == record["log_sha256"],
                stage + ": exact log and same object required")
        require((record["command"][-2:] == ["-v", MODULE]) if index == 1 else
                ("-DwarningAsError=true" in record["command"] and "-j1" in record["command"]),
                stage + ": strict original command shape required")
    axioms = parse_axioms(files[local + "evidence/audit.log"].decode(), [endpoint])
    require(axioms == result["axioms"] == root["actual_axioms"]
            and axioms[endpoint] == ["propext", "Classical.choice", "Quot.sound"],
            "Actual original full1 standard axioms required")
    runtime_receipt = json.loads(files[prefix + "runtime-receipt.json"])
    require(runtime_receipt["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"
            and runtime_receipt["native_processes_launched"] == runtime_receipt["runtime_builds"]
            == runtime_receipt["p196_compilations"] == runtime_receipt["p196_replays"] == 0,
            "Original runtime hydration performed no proof execution")
    require(runtime_receipt["records_verified"] == 5145
            and runtime_receipt["regular_files_verified"] == 4672
            and runtime_receipt["source_workflow_catalogue_failure_preserved"] is True
            and root["runtime_qualification"]["historical_actual_records"] == 5151,
            "Original runtime catalogue qualifications must remain exact")
    require(descriptor["module"] == MODULE and descriptor["accepted_key"] == root["group"]
            and descriptor["root_admission"] == ADMISSION
            and descriptor["later_root_custody_binding"] == REUSE
            and descriptor["custody_manifest"] == MANIFEST
            and descriptor["full_endpoint_count"] == 1 and descriptor["argument_count"] == 33
            and descriptor["full_type_examples"] == row["type_examples"]
            and descriptor["trace"] == {"status": "ABSENT", "claimed": False},
            "Exact current copy-only descriptor required")
    require(shape(descriptor["source_material"]) == pin(source)
            and shape(descriptor["object_material"]) == object_pin
            and descriptor["source_material"]["commit"] == later["binding"]["commit"]
            and descriptor["object_material"]["commit"] == later["binding"]["commit"],
            "Actual committed copy materials required")
    return {"schema": "p196-existing-e17-context-python-binding-v1",
            "status": "EXACT_EXISTING_E17_ADMISSION_AND_ORIGINAL_CONTEXT_VALIDATED",
            "accepted_import": descriptor, "foundation": foundation,
            "original_module_count": 1, "original_endpoint_count": 1,
            "original_native_processes": 3, "current_native_processes": 0,
            "dependency_compilations": 0, "dependency_replays": 0,
            "provider_original_requests": 0, "current_binary_body_reads": 0,
            "binary_material_validation": "REQUIRED_WHEN_ACTUAL_BYTES_ARE_COPIED"}

def make_copy_receipt(validation, materials):
    require(validation["status"] == "EXACT_EXISTING_E17_ADMISSION_AND_ORIGINAL_CONTEXT_VALIDATED",
            "Existing original context validation required before copying")
    require(set(materials) == {".lean", ".olean"}, "Exact E17 source/object, with no claimed trace, required")
    descriptor = validation["accepted_import"]
    expected = {".lean": descriptor["source"], ".olean": descriptor["object"]}
    actual = {}
    for suffix in (".lean", ".olean"):
        actual[suffix] = pin(materials[suffix])
        require(actual[suffix] == expected[suffix], "Actual copied E17 bytes differ: " + suffix)
    return {"schema": "p196-existing-e17-actual-copy-receipt-v1",
            "status": "EXACT_ACCEPTED_E17_SOURCE_AND_OBJECT_COPIED_NO_NATIVE",
            "module": MODULE, "files": actual,
            "root_admission": descriptor["root_admission"],
            "later_root_custody_binding": descriptor["later_root_custody_binding"],
            "dependency_compilations": 0, "dependency_replays": 0, "native_processes": 0,
            "provider_original_requests": 0}
