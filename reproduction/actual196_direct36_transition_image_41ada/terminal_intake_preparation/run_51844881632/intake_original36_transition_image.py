"""Intake the original First36-transition-image artifact without a solver or proof execution.

Binding to the actual original First36-transition-image run is required before this source can execute.
The complete saved query is read once by the unchanged bounded reader. Completed
terminals use direct36_transition_image_records.checked_terminal unchanged. UNKNOWN uses the
separately documented query-only derivative, never a fabricated native verdict.
No candidate export, mathematical proof, or solver state is produced here.
"""
import argparse
import ast
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import resource
import shutil
import stat
import sys
import time
import zipfile

HERE = Path(__file__).resolve().parent
READERS = HERE / "reader_sources"
REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "research/41ada-actual196-direct36-transition-image"
WORKFLOW = ".github/workflows/research-41ada-direct36-transition-image-construct.yml"
SOURCE_COMMIT = "7d2f58296db48045c3cb6f9f1ebaadc78e0914f6"
ORIGINAL_RUN = 51844881632
MANIFEST_SHA = "35056a343f2358ab0e5c1f2e584ff2048e19d2f6a2b8c6360b766cec84468bf4"
DISPATCH_SHA = "12dacc50e25f6e84da5df330bf518a6a3bbdad03bbb05a82d28ce8f2fa76d56b"
PREPARATION_SOURCE_COMMIT = "b442e540e72512834b27525570475f4d78a7ccde"
CONSTRUCTION_PARENT_COMMIT = "7244811cf099a030c3f7601a1516a975420ec277"
if ORIGINAL_RUN is None:
    raise RuntimeError("UNBOUND_SOURCE_ONLY_FIRST36_TRANSITION_IMAGE_TEMPLATE_NO_INTAKE")
DRIVER_SHA = "87af8c54b3d01a93163f06fc537738c54eb62c2dc6bc85b8b23643b76a640ada"
BINDING_SHA = "cf2a08644fef8fa275d2032b30cad348cb437c3458b7b3a6abf60a244d692377"
PROOF_READBACK_SHA = "1600e8152cbfd501d371eabc0214f4486049ecaaa1b20c2d3206a32f2f4d336a"
OLD_QUERY_SHA = "4fc8a20cfb16b3a7b3fc5d170b68ee5288c2ae4403d64d10841369fbc0aaf379"
ANCHOR_READBACK_SHA = "b4d026894137d12f043fe739f7e2b0e9d02e6fb8ccde3a8ac49ad56091d3c1cc"
ORDER = "anchor20-symbol19-source-major-first-occurrence"
REACHABLE_ORDER = 'anchor20-symbol19-reachable-prefix-first-occurrence'
REACHABLE_READBACK_SHA = '979f52035272c34d4d5df83f1c1e6a80a7387132b30040f5ad3c632c00e7de1d'
INACTIVE_ORDER = 'anchor20-symbol19-slot11-inactive-tail-reset-start0'
INACTIVE_READBACK_SHA = 'bbbb60662a669161e786c53026a8520612f584ff670d714b8d235be6881ef6d7'
PROFILE_ORDER = 'anchor20-profile27-rc-both-coordinates-raw4-active-support'
COLLECTOR_ORDER = 'existing-pool-collector-support-left-before-right-diagonal-once'
PROFILE_READBACK_SHA = '7179d9bd8abea5549a389a1ebc59aa288182cbc7234a4f91c1da6b79318d85b1'
PROFILE_CONTROLS_SHA = '756d1424cd702907c983ec66b670498c33d006efeab2cef6f08ae0b046dd29bd'
REVERSE_ORDER = "source-set-major-a-b-then-target-input-major-a-b-output-order"
REVERSE_READBACK_SHA = "06fbd36f55f782a12dd93ec26da2ea8229d899c6acaf61909874e313a48a5e71"
REVERSE_CONTROLS_SHA = "3e813281a9c4641bf0259577ade01d0debba7324a797fc79a043437ba8399cd4"
STRENGTHENED_ORDER = "cutoff21-then-init-only-then-z-group-projection-then-rc-route-projection"
STRENGTHENED_READBACK_SHA = "a183b058565a1045fe2eec6d683e98e453dd78a2891e5a235723cc12d2a2a138"
OPERATIONS_CONTEXT_SHA = "fa6c7334c25aa0f63a88f9a565d2210efe75edf4f89b0cf5398eb0850baa53c3"
OPERATIONS_CONTEXT_REVIEW_SHA = "056a8f8639d0f781de38060fa30ed14f96463120b0f544670181b2e17389abce"
IMAGE_BINDING_SHA = "bf778e3bd4f25621775d23216c970addcb12d0a97c07cbd4e20fafb85f157b34"
IMAGE_READBACK_SHA = "313fa40c4b85172d982c5173e1ea9dbd31ba471f27ae1eaf6d07b4f2363d991d"
IMAGE_ORDER = "existing-strengthened-then-image-definitions-input-output-projections"
CANDIDATE_ADAPTER = {
    "status": "PENDING_DISTINCT36_TRANSITION_IMAGE_CANDIDATE_CONSUMER",
    "consumer": None, "reuses_first38_candidate_adapter": False,
    "candidate_export_performed": False, "formal_certificate_available": False,
}
READER_SHA = {
    "intake_preparation": "74623c98b8213e6128172c2814005ed8529e7de5c558b1af600b045223fc5f6b",
    "resume_protocol": "f72945e8cd298b0e383ac71e4f06df1b42f09ea0c167e39d4db1c503f368baa6",
    "sparse_dataset_journal": "85e86327148f71b1e45721b4bdad244d9d2573bfe48360fab677d7ddeb53fe2c",
    "warm_ice_records_sparse": "96dc25f9077d97a2a92e77316a1652d51ae4101996e6f04c587533cb74957396",
    "direct_query_stream": "cd8705043569d198609f58cae9ca162191fb44b502f200a9da300ab1b1989df5",
    "source_union_gate": "b47f8d2f9c165de9958e45b27947c5e4c1099198d254e5728e7c7e7577e33726",
    "incoming_profile_gate": "2318dc35aa75ecb6a87cf3e6b46f4483dec921d3678948dfcee924f72b1c5543",
    "native_proof_capture": "a04de27d55cb72e1c87575107af25051fa6db24074f6aa12a382bb384005f3ea",
    "anchored_successor_gate": "d8f3295e6bacdf1b98ff275ff86a82a301d0a4a00d8e23b21547327a097f8d9b",
    "reachable_cutoff_gate": "dcd7e774ac14731f1b8346685cce5d78a0268959652bb89d104ff2fb82e3a325",
    "inactive_tail_gate": "3694471c69bf90e8bb7c4de827379c1624566a34fdf9f84e057bb9ce139b7aa4",
    "inactive_profile_gate": "73c079b8d6648aa03a7a221ba8aef9beadfff3ccb9769656fdd25726245c6583",
    "reverse_profile_gate": "1f2843876d1588723be2359e8d904b3c6d431b08d1376a64cfb4b8563612caec",
    "profile_strengthened_gate": "2e6d6202adb0e8d3e8418d67934c2785df07de5170db812c097756f4a8af9372",
    "profile_transition_image_gate": "962597c04a1da50daf2f951fedb24726b2ab70bb9c82e6d985e1fdf20d1511d3",
    "direct36_transition_image_records": "0b40fc4fc063558212f44cad25486b9ed1ef4934d2b1094eff31e35fdd0d67eb",
    "unknown_query36_transition_image": "9fa5f250bae8324b1092f49dd7193b696da6a49ea36c4b54baaff4eb5b1c05a1"
}
INDEPENDENT_MANIFEST_SHA = "7e2d3ca78e82c26fddae6a23748453bca47364fcbafa8856aa1add3fc0bcb307"
MAX_ARCHIVE = 4 * 1024**3
MAX_EXPANDED = 8 * 1024**3
MAX_MEMBERS = 4096
MAX_SMALL = 16 * 1024**2
CHUNK = 1024**2
RUN_PREFIX = "workspace/scratch/41adaf5a294f/dfa196_search/runs/direct36_transition_image_actions_%d_1/" % ORIGINAL_RUN
WORKSPACE_PREFIX = "workspace/scratch/41adaf5a294f/"
PACKAGE_SUFFIX = "reproduction/actual196_direct36_transition_image_41ada/"
RESOURCES = {"memory_mib": 6144, "total_seconds": 1800, "solve_seconds": 1500, "storage_reserve_mib": 512}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def exact(left, right):
    return json.dumps(left, sort_keys=True, separators=(",", ":"), allow_nan=False) == json.dumps(
        right, sort_keys=True, separators=(",", ":"), allow_nan=False)


def strict_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, "Duplicate JSON key: " + key)
            result[key] = value
        return result
    def bad_constant(value):
        raise ValueError("Nonfinite JSON value: " + value)
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=bad_constant)


def small(path):
    path = Path(path)
    need(path.is_file() and not path.is_symlink(), "Missing regular small file: " + str(path))
    need(path.stat().st_size <= MAX_SMALL, "Small file is too large: " + str(path))
    return path.read_bytes()


def json_file(path):
    return strict_json(small(path))


def sha_file(path):
    value, count = hashlib.sha256(), 0
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(CHUNK), b""):
            value.update(block)
            count += len(block)
    return {"bytes": count, "sha256": value.hexdigest()}


def immutable(path, raw):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as handle:
        handle.write(raw)
        handle.flush()
        os.fsync(handle.fileno())


def dump(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()
    immutable(path, raw)
    return digest(raw)


def fields(actual, expected, label):
    need(isinstance(actual, dict), label + " is not an object")
    for key, value in expected.items():
        need(key in actual and exact(actual[key], value), label + " differs: " + key)


def pinned_readers():
    sys.dont_write_bytecode = True
    for name, expected in READER_SHA.items():
        need(digest(small(READERS / (name + ".py"))) == expected, "Reader source differs: " + name)
    need(digest(small(READERS / "source_manifest.json")) == INDEPENDENT_MANIFEST_SHA,
         "Original independent-checker source manifest differs")
    modules = {}
    for name in READER_SHA:
        path = READERS / (name + ".py")
        if name in sys.modules:
            existing = sys.modules[name]
            need(Path(getattr(existing, "__file__", "")).resolve() == path.resolve(),
                 "Unexpected preloaded reader module: " + name)
        else:
            spec = importlib.util.spec_from_file_location(name, path)
            module = importlib.util.module_from_spec(spec)
            sys.modules[name] = module
            spec.loader.exec_module(module)
        modules[name] = sys.modules[name]
    return modules


def original_metadata(metadata, source, artifact_id, artifact_sha):
    need(set(metadata) == {"run", "artifact"}, "Supply the two original GitHub metadata objects")
    run, artifact = metadata["run"], metadata["artifact"]
    need(source == SOURCE_COMMIT, "This helper is bound to the original First36-transition-image source")
    fields(run, {"id": ORIGINAL_RUN, "run_attempt": 1, "event": "push",
                 "status": "completed", "head_branch": BRANCH, "head_sha": source,
                 "path": WORKFLOW}, "Original First36-transition-image run")
    need(run.get("conclusion") in ("success", "failure", "timed_out", "cancelled"),
         "Original run is not terminal")
    need(isinstance(run.get("repository"), dict) and
         run["repository"].get("full_name") == REPOSITORY, "Original repository differs")
    fields(artifact, {"id": artifact_id, "expired": False,
                      "name": "p196-direct36-transition-image-construction-%d-1" % ORIGINAL_RUN,
                      "digest": "sha256:" + artifact_sha}, "Original First36-transition-image artifact")
    size = artifact.get("size_in_bytes")
    need(type(size) is int and 0 < size <= MAX_ARCHIVE, "Original artifact exceeds size bound")
    origin = artifact.get("workflow_run")
    fields(origin, {"id": ORIGINAL_RUN, "head_sha": source, "head_branch": BRANCH},
           "Artifact/run linkage")
    if "repository_id" in origin:
        need(type(origin["repository_id"]) is int and origin["repository_id"] == run["repository"].get("id"),
             "Artifact repository ID differs")
    return run, artifact


def checked_packet(package, proof_raw, anchored_raw, reachable_raw, inactive_raw, profile_raw, reverse_raw, modules):
    prep = modules["intake_preparation"]
    values = prep.check_packet(package, proof_raw, anchored_raw, reachable_raw, inactive_raw, profile_raw, reverse_raw)
    manifest_raw, manifest, prepare_sha, proof, anchored, reachable, inactive, profile, reverse, binding = values
    need(digest(manifest_raw) == MANIFEST_SHA, "Exact frozen First36-transition-image manifest differs")
    need(digest(proof_raw) == PROOF_READBACK_SHA, "Actual complete proof readback differs")
    need(digest(anchored_raw) == ANCHOR_READBACK_SHA, "Actual anchored4/16 readback differs")
    need(digest(reachable_raw) == REACHABLE_READBACK_SHA, "Actual reachable4/10 readback differs")
    need(digest(inactive_raw) == INACTIVE_READBACK_SHA, "Actual inactive-tail2/19 readback differs")
    need(digest(profile_raw) == PROFILE_READBACK_SHA, "Actual simultaneous profile1/9 readback differs")
    need(digest(reverse_raw) == REVERSE_READBACK_SHA, "Actual separate reverse1/4 readback differs")
    need(isinstance(manifest.get("files"), list) and len(manifest["files"]) == 414,
         "Exactly414 source/evidence files are required")
    strengthened_raw = prep.package_file(prep._ops(package).parent_package(package), "strengthened_binding/readback.json")
    need(digest(strengthened_raw) == STRENGTHENED_READBACK_SHA and
         manifest["profile_strengthened_copy_readback_sha256"] == STRENGTHENED_READBACK_SHA and
         manifest["operations_context_sha256"] == OPERATIONS_CONTEXT_SHA,
         "Actual five-proof/control copy and operations context differ")
    strengthened = manifest["strengthened_gate_identity"]
    image_raw = prep.package_file(package, "image_binding/readback.json")
    need(digest(image_raw) == IMAGE_READBACK_SHA and
         manifest["transition_image_copy_readback_sha256"] == IMAGE_READBACK_SHA and
         manifest["operations_context_review_sha256"] == OPERATIONS_CONTEXT_REVIEW_SHA,
         "Actual Image copy and independent operations context review differ")
    image = manifest["transition_image_gate_identity"]
    need(exact(strict_json(image_raw)["identity"], image), "Actual Image copied identity differs")
    image_binding_raw = prep.package_file(package, "source/dfa196_search/direct36_transition_image_binding.unbound.json")
    need(digest(image_binding_raw) == IMAGE_BINDING_SHA and
         image_binding_raw == small(HERE / "dfa196_search/direct36_transition_image_binding.unbound.json"),
         "The full actual Image source binding differs")
    image_binding = strict_json(image_binding_raw)
    dispatch_raw = prep.package_file(package, "dispatch.json")
    need(digest(dispatch_raw) == DISPATCH_SHA, "Exact original constructor dispatch differs")
    dispatch = strict_json(dispatch_raw)
    fields(dispatch, {"schema": "p196-reviewed-transition-image-direct36-dispatch-v1",
                      "status": "READY_AFTER_ACCEPTED_LEAN_AND_RUNTIME_PREPARATION",
                      "dispatch_number": 1, "states": 36, "native_query_repeated": False,
                      "expected_parent_commit": CONSTRUCTION_PARENT_COMMIT,
                      "preparation_source_commit": PREPARATION_SOURCE_COMMIT,
                      "manifest_sha256": MANIFEST_SHA, "resources": RESOURCES,
                      "operations_context_sha256": OPERATIONS_CONTEXT_SHA,
                      "profile_strengthened_copy_readback_sha256": STRENGTHENED_READBACK_SHA,
                      "transition_image_copy_readback_sha256": IMAGE_READBACK_SHA,
                      "operations_context_review_sha256": OPERATIONS_CONTEXT_REVIEW_SHA},
           "Frozen constructor dispatch")
    raw_files = {}
    for name, key in [("preparation_pass.json", "preparation_receipt_sha256"),
                      ("source_review.json", "source_review_sha256"),
                      ("launch.py", "launch_source_sha256")]:
        raw = prep.package_file(package, name)
        need(digest(raw) == dispatch.get(key), "Frozen dispatch file differs: " + name)
        raw_files[name] = raw
    workflow = prep.package_file(package, "workflow_drafts/research-41ada-direct36-transition-image-construct.yml")
    need(digest(workflow) == dispatch.get("workflow_source_sha256"), "Construction workflow differs")
    preparation = strict_json(raw_files["preparation_pass.json"])
    fields(preparation, {"status": "PASS_DIRECT36_TRANSITION_IMAGE_RUNTIME_PREPARATION",
                         "source_commit": dispatch["preparation_source_commit"],
                         "manifest_sha256": MANIFEST_SHA, "source_sha256": manifest["files"],
                         "states": 36, "parent_states": 36, "source_groups": 55,
                         "closure_clauses": 15247441, "global_safety_clauses": 97633,
                         "anchored_clauses": 23956, "anchored_new_variables": 6096,
                         "anchored_successor_order": ORDER,
                         "anchored_order_lean_status": "FULL_PASS_4_SOURCE_16_ENDPOINTS",
                         "anchored_successor_gate": anchored["identity"],
                         "reachable_cutoff_gate": reachable["identity"],
                         "reachable_cutoff_order": REACHABLE_ORDER,
                         "reachable_cutoff_lean_status": "FULL_PASS_4_SOURCE_10_ENDPOINTS",
                         "reachable_clauses": 12951, "reachable_new_variables": 16,
                         "reachable_literals": 2460166, "reachable_maximum_clause_length": 685,
                         "inactive_tail_gate": inactive["identity"],
                         "inactive_tail_order": INACTIVE_ORDER,
                         "inactive_tail_lean_status": "FULL_PASS_2_SOURCE_19_ENDPOINTS",
                         "inactive_tail_clauses": 480, "inactive_tail_new_variables": 0,
                         "inactive_tail_literals": 960, "inactive_tail_maximum_clause_length": 2,
                         "inactive_profile_gate": profile["identity"],
                         "inactive_profile_order": PROFILE_ORDER, "inactive_collector_order": COLLECTOR_ORDER,
                         "inactive_profile_lean_status": "FULL_PASS_1_SOURCE_9_ENDPOINTS",
                         "inactive_profile_clauses": 30736, "inactive_profile_new_variables": 0,
                         "inactive_profile_literals": 61472, "inactive_profile_maximum_clause_length": 2,
                         "inactive_collector_clauses": 361552, "inactive_collector_new_variables": 0,
                         "inactive_collector_literals": 723104, "inactive_collector_maximum_clause_length": 2,
                         "profile_support_added_clauses": 392288, "profile_support_added_variables": 0,
                         "inactive_profile_controls_sha256": PROFILE_CONTROLS_SHA,
                         "reverse_profile_gate": reverse["identity"],
                         "reverse_profile_order": REVERSE_ORDER,
                         "reverse_profile_lean_status": "FULL_PASS_1_SOURCE_4_ENDPOINTS",
                         "reverse_profile_clauses": 90720, "reverse_profile_new_variables": 0,
                         "reverse_profile_literals": 524880, "reverse_profile_maximum_clause_length": 12,
                         "reverse_profile_controls_sha256": REVERSE_CONTROLS_SHA,
                         "profile_strengthened_gate": strengthened,
                         "profile_strengthened_order": STRENGTHENED_ORDER,
                         "profile_strengthened_lean_status": "FULL_PASS_5_SOURCE_29_ENDPOINTS",
                         "operations_context_sha256": OPERATIONS_CONTEXT_SHA,
                         "profile_strengthened_copy_readback_sha256": STRENGTHENED_READBACK_SHA,
                         "strengthened_predicted_accounting": strengthened["predicted_accounting"],
                         "transition_image_gate": image,
                         "transition_image_order": IMAGE_ORDER,
                         "transition_image_lean_status": "FULL_PASS_1_SOURCE_4_ENDPOINTS",
                         "transition_image_copy_readback_sha256": IMAGE_READBACK_SHA,
                         "transition_image_fixture_delta_N36": image["observed_fixture_delta_N36"],
                         "cutoff_fixed_in_advance": False,
                         "p196_native_queries": 0, "solver_calls": 0, "lean_started": False,
                         "controls_repeated": False, "incoming_profile_gate": proof["identity"]},
           "Original successful preparation receipt")
    review = strict_json(raw_files["source_review.json"])
    fields(review, {"status": "PASS_DIRECT36_TRANSITION_IMAGE_CONSTRUCTION_SOURCE_REVIEW",
                    "source_sha256": {row["path"]: row["sha256"] for row in manifest["files"]},
                    "manifest_sha256": MANIFEST_SHA, "prepare_source_sha256": prepare_sha,
                    "launch_source_sha256": dispatch["launch_source_sha256"],
                    "workflow_source_sha256": dispatch["workflow_source_sha256"],
                    "operations_context_sha256": OPERATIONS_CONTEXT_SHA,
                    "operations_context_review_sha256": OPERATIONS_CONTEXT_REVIEW_SHA,
                    "transition_image_copy_readback_sha256": IMAGE_READBACK_SHA},
           "Reviewed original constructor sources")
    driver_raw = prep.package_file(package, "source/dfa196_search/run_actual196_direct36_transition_image.py")
    need(digest(driver_raw) == DRIVER_SHA, "Original constructor driver differs")
    tree = ast.parse(driver_raw)
    source_nodes = [node for node in tree.body if isinstance(node, ast.Assign)
                    and any(isinstance(t, ast.Name) and t.id == "SOURCES" for t in node.targets)]
    need(len(source_nodes) == 1, "Original driver source bindings are ambiguous")
    sources = ast.literal_eval(source_nodes[0].value)
    expected_sources = {name: {"path": value[0], "sha256": value[1]}
                        for name, value in sources.items()}
    expected_sources["independent_checker"] = json_file(READERS / "source_manifest.json")
    expected_sources["incoming_profile_lean_gate"] = proof["identity"]
    expected_sources["anchored_successor_lean_gate"] = anchored["identity"]
    expected_sources["reachable_cutoff_lean_gate"] = reachable["identity"]
    expected_sources["inactive_tail_lean_gate"] = inactive["identity"]
    expected_sources["inactive_profile_lean_gate"] = profile["identity"]
    expected_sources["reverse_profile_lean_gate"] = reverse["identity"]
    expected_sources["profile_strengthened_lean_gate"] = strengthened
    expected_sources["transition_image_lean_gate"] = image
    need(len(expected_sources) == 55, "Exactly55 source groups are required")
    return dict(manifest=manifest, manifest_raw=manifest_raw, prepare_sha=prepare_sha,
                proof=proof, anchored=anchored, reachable=reachable, inactive=inactive, profile=profile, reverse=reverse, binding=binding, dispatch=dispatch, dispatch_raw=dispatch_raw,
                files=raw_files, expected_sources=expected_sources,
                strengthened=strengthened, strengthened_raw=strengthened_raw,
                image=image, image_raw=image_raw, image_binding=image_binding)


def zip_inventory(archive):
    rows, seen, total = [], set(), 0
    with zipfile.ZipFile(archive) as source:
        infos = source.infolist()
        need(0 < len(infos) <= MAX_MEMBERS, "Archive member count is outside its bound")
        for item in infos:
            name = item.filename
            need(isinstance(name, str) and 0 < len(name) <= 1024 and
                 "\\" not in name and "\0" not in name and not name.startswith("/"),
                 "Unsafe archive name")
            stripped = name[:-1] if item.is_dir() else name
            parts = PurePosixPath(stripped).parts
            need(parts and all(x not in ("", ".", "..") for x in stripped.split("/")) and
                 str(PurePosixPath(stripped)) == stripped, "Noncanonical archive path")
            need(name not in seen, "Duplicate archive member")
            seen.add(name)
            mode = stat.S_IFMT(item.external_attr >> 16)
            need(mode in ((0, stat.S_IFDIR) if item.is_dir() else (0, stat.S_IFREG)),
                 "Symlink or special archive member")
            need(not item.flag_bits & 1 and item.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                 "Encrypted or unsupported archive member")
            need(0 <= item.file_size <= MAX_ARCHIVE and 0 <= item.compress_size <= MAX_ARCHIVE,
                 "Archive member exceeds bound")
            total += item.file_size
            need(total <= MAX_EXPANDED, "Expanded archive exceeds bound")
            rows.append({"path": name, "directory": item.is_dir(), "bytes": item.file_size,
                         "compressed_bytes": item.compress_size, "crc32": "%08x" % item.CRC})
    files = {row["path"] for row in rows if not row["directory"]}
    need(RUN_PREFIX + "run.json" in files and RUN_PREFIX + "config.json" in files,
         "Archive has no original First36-transition-image run/config")
    need(all(name.startswith(RUN_PREFIX) for name in files
             if "/dfa196_search/runs/" in name), "Archive contains another native attempt")
    return rows, total


def copy_original(source, target, expected):
    value, count = hashlib.sha256(), 0
    with Path(source).open("rb") as src, Path(target).open("xb") as dst:
        for block in iter(lambda: src.read(CHUNK), b""):
            dst.write(block)
            value.update(block)
            count += len(block)
        dst.flush()
        os.fsync(dst.fileno())
    need({"bytes": count, "sha256": value.hexdigest()} == expected, "Preserved original ZIP differs")


def extract_original(archive, target, rows):
    by_name = {row["path"]: row for row in rows}
    with zipfile.ZipFile(archive) as source:
        for item in source.infolist():
            path = target / item.filename
            if item.is_dir():
                path.mkdir(parents=True, exist_ok=True)
                continue
            path.parent.mkdir(parents=True, exist_ok=True)
            value, count = hashlib.sha256(), 0
            with source.open(item) as src, path.open("xb") as dst:
                for block in iter(lambda: src.read(CHUNK), b""):
                    count += len(block)
                    need(count <= item.file_size, "Archive member exceeded declared size")
                    value.update(block)
                    dst.write(block)
                dst.flush()
                os.fsync(dst.fileno())
            need(count == item.file_size, "Original member size differs")
            by_name[item.filename]["sha256"] = value.hexdigest()
    return rows


def find_member(rows, suffix):
    matches = [row["path"] for row in rows if not row["directory"] and
               (row["path"] == suffix or row["path"].endswith("/" + suffix))]
    need(len(matches) == 1, "Missing or ambiguous original member: " + suffix)
    return matches[0]


def check_outer_members(members, rows, packet):
    raw_files = dict(packet["files"], **{"manifest.json": packet["manifest_raw"],
                                       "dispatch.json": packet["dispatch_raw"]})
    for name in ("manifest.json", "dispatch.json", "preparation_pass.json", "source_review.json"):
        member = find_member(rows, PACKAGE_SUFFIX + name)
        need(small(members / member) == raw_files[name], "Original packaged metadata differs: " + name)
    preparation_zip = members / (WORKSPACE_PREFIX + "direct36_transition_image_preparation_original.zip")
    preparation_pin = packet["dispatch"]["preparation_artifact"]
    need(sha_file(preparation_zip) == {"bytes": preparation_pin["bytes"], "sha256": preparation_pin["sha256"]},
         "Retained original preparation archive differs")
    prep = sys.modules["intake_preparation"]
    payloads = {"manifest.json": ("manifest.json", packet["manifest_raw"]),
                "direct36_transition_image_preparation_receipt.json": (
                    "direct36_transition_image_preparation_receipt.json", packet["files"]["preparation_pass.json"])}
    for name in ("actions_preflight.json", "direct_actions_preflight.json",
                 "materialization_receipt.json", "direct_overlay_receipt.json"):
        payloads[name] = (WORKSPACE_PREFIX + name, small(members / (WORKSPACE_PREFIX + name)))
    prep.check_receipts(payloads, packet["manifest_raw"], packet["manifest"], packet["prepare_sha"],
                        packet["proof"], packet["anchored"], packet["reachable"], packet["inactive"], packet["profile"], packet["reverse"], packet["binding"], packet["dispatch"]["preparation_source_commit"])
    receipt_raw = small(members / (WORKSPACE_PREFIX + "direct36_transition_image_dispatch_receipt.json"))
    receipt = strict_json(receipt_raw)
    dispatch = packet["dispatch"]
    fields(receipt, {"status": "LAUNCHING_ONE_REVIEWED36_TRANSITION_IMAGE_QUERY",
                     "run_id": str(ORIGINAL_RUN), "run_attempt": "1", "source_commit": SOURCE_COMMIT,
                     "manifest_sha256": MANIFEST_SHA,
                     "preparation_receipt_sha256": dispatch["preparation_receipt_sha256"],
                     "source_review_sha256": dispatch["source_review_sha256"],
                     "dispatch_sha256": digest(packet["dispatch_raw"]), "resources": RESOURCES,
                     "incoming_profile_gate": packet["proof"]["identity"],
                     "anchored_successor_gate": packet["anchored"]["identity"],
                     "anchored_successor_order": ORDER,
                     "reachable_cutoff_gate": packet["reachable"]["identity"],
                     "reachable_cutoff_order": REACHABLE_ORDER,
                     "inactive_tail_gate": packet["inactive"]["identity"],
                     "inactive_tail_order": INACTIVE_ORDER,
                     "inactive_profile_gate": packet["profile"]["identity"],
                     "inactive_profile_order": PROFILE_ORDER, "inactive_collector_order": COLLECTOR_ORDER,
                     "inactive_profile_controls_sha256": PROFILE_CONTROLS_SHA,
                     "reverse_profile_gate": packet["reverse"]["identity"],
                     "reverse_profile_order": REVERSE_ORDER,
                     "reverse_profile_controls_sha256": REVERSE_CONTROLS_SHA,
                     "profile_strengthened_gate": packet["strengthened"],
                     "profile_strengthened_order": STRENGTHENED_ORDER,
                     "operations_context_sha256": OPERATIONS_CONTEXT_SHA,
                     "profile_strengthened_copy_readback_sha256": STRENGTHENED_READBACK_SHA,
                     "strengthened_predicted_accounting": packet["strengthened"]["predicted_accounting"],
                     "transition_image_gate": packet["image"],
                     "transition_image_order": IMAGE_ORDER,
                     "transition_image_lean_status": "FULL_PASS_1_SOURCE_4_ENDPOINTS",
                     "transition_image_copy_readback_sha256": IMAGE_READBACK_SHA,
                     "transition_image_fixture_delta_N36": packet["image"]["observed_fixture_delta_N36"],
                     "native_state_reused": False, "previous_queries_repeated": False,
                     "controls_repeated": False, "p196_status": "UNRESOLVED"}, "Original launch receipt")
    fields(receipt["original_preparation_readback"],
           {"artifact_id": preparation_pin["id"], "artifact_bytes": preparation_pin["bytes"],
            "artifact_sha256": preparation_pin["sha256"],
            "receipt_sha256": dispatch["preparation_receipt_sha256"],
            "original_receipt_bytes_equal": True, "control_replay": False},
           "Original preparation-byte comparison")
    command = receipt.get("command")
    need(isinstance(command, list) and command and isinstance(command[0], str) and command[0].startswith("/"),
         "Original launch interpreter is absent")
    binding = packet["binding"]
    expected_command = [
        "/workspace/scratch/41adaf5a294f/dfa196_search/run_actual196_direct36_transition_image.py",
        "--run-dir", "/workspace/scratch/41adaf5a294f/dfa196_search/runs/direct36_transition_image_actions_%d_1" % ORIGINAL_RUN,
        "--states", "36", "--memory-mib", "6144", "--total-seconds", "1800",
        "--solve-seconds", "1500", "--storage-reserve-mib", "512",
        "--samples", "/workspace/scratch/41adaf5a294f/" + binding["samples"]["path"],
        "--samples-sha256", binding["samples"]["sha256"],
        "--probe-cache", "/workspace/scratch/41adaf5a294f/" + binding["cache"]["path"],
        "--probe-cache-sha256", binding["cache"]["sha256"],
    ]
    need(command[1:] == expected_command, "Original launch command differs")
    return receipt


def check_run_records(rd, packet, modules):
    cfg, run = json_file(rd / "config.json"), json_file(rd / "run.json")
    protocol = modules["resume_protocol"]
    config_sha = protocol.sha(protocol.enc(cfg))
    binding = packet["binding"]
    fields(cfg, {"base": 10, "seed": 196, "states": 36, "states_include_all_pair_reading_states": True,
                 "required_sink": False, "solver": "cadical195", "python_sat": "1.8.dev24",
                 "sources": packet["expected_sources"], "dataset_sha256": binding["samples"]["sha256"],
                 "probe_cache_sha256": binding["cache"]["sha256"],
                 "direct_closure_binding_sha256": BINDING_SHA,
                 "retained_completed_refinements": 6805, "full_original_closure": True,
                 "global_safety_monitor": True, "four_case_constraints": False, "native_proof_logging": True,
                 "compressed_datasets": True, "compact_clause_storage": True,
                 "dataset_storage_scheme": "p196-sparse-dataset-journal-v1", "dataset_checkpoint_interval": 128,
                 "memoized_negative_probes": True, "prefix_exclusions": "explicit_new_common_suffix_213",
                 "closure_representation": "shared-native-incoming-profile-source-sets-before-output",
                 "incoming_profile_gate": binding["incoming_profile_gate"],
                 "anchored_successor_gate": binding["anchored_successor_gate"],
                 "anchored_successor_order": ORDER,
                 "reachable_cutoff_gate": binding["reachable_cutoff_gate"],
                 "reachable_cutoff_order": REACHABLE_ORDER,
                 "inactive_tail_gate": binding["inactive_tail_gate"],
                 "inactive_tail_order": INACTIVE_ORDER,
                 "inactive_profile_gate": binding["inactive_profile_gate"],
                 "inactive_profile_order": PROFILE_ORDER, "inactive_collector_order": COLLECTOR_ORDER,
                 "reverse_profile_gate": binding["reverse_profile_gate"],
                 "reverse_profile_order": REVERSE_ORDER,
                 "profile_strengthened_gate": binding["profile_strengthened_gate"],
                 "profile_strengthened_order": STRENGTHENED_ORDER,
                 "transition_image_gate": packet["image_binding"],
                 "transition_image_order": IMAGE_ORDER,
                 "native_search_state_reused": False, "native_learned_clauses_restored": False,
                 "recovery_mode": "new_process_from_saved_constraints_with_full_original_closure",
                 "parent_logical_query_sha256": binding["final_logical_query_sha256"]},
           "Original configuration")
    fields(run, {"config_sha256": config_sha, "driver_sha256": DRIVER_SHA,
                 "owner_guard_sha256": READER_SHA["resume_protocol"],
                 "records_checker_sha256": READER_SHA["direct36_transition_image_records"],
                 "memory_mib": 6144, "total_seconds": 1800.0, "single_solve_seconds": 1500.0,
                 "storage_reserve_bytes": 512 * 1024**2,
                 "retained_completed_refinements": 6805, "lean_theorem": False,
                 "mathematical_status": "UNRESOLVED", "exact_native_resume_available": False,
                 "native_search_state_reused": False, "native_learned_clauses_restored": False,
                 "native_restart": False, "phase": "FINISHED",
                 "parent_logical_query_sha256": binding["final_logical_query_sha256"],
                 "recovery_mode": "new_process_from_saved_constraints_with_full_original_closure"},
           "Original terminal run record")
    need(run.get("outcome") in ("UNKNOWN", "UNSAT_COMPUTED_UNFORMALIZED", "CANDIDATE_EXACT_CHECK_PASSED"),
         "Unrecognized original native outcome")
    for name, key in [
        ("samples.json", "dataset_sha256"), ("initial_probe_cache.json", "probe_cache_sha256"),
        ("prefix_certificate.json", "prefix_certificate_sha256"),
        ("prefix_exclusion_report.json", "prefix_exclusion_report_sha256"),
        ("prefix_exclusion_core_receipt.json", "prefix_exclusion_core_receipt_sha256"),
    ]:
        need(sha_file(rd / name)["sha256"] == cfg.get(key), "Original input/record differs: " + name)
    need(cfg["prefix_certificate_sha256"] == "50ca9bb6c4347103e1f828e462e317ffe68f5ee31b364abcd72f6d407a2ac4fb",
         "Original twenty-anchor certificate differs")
    need(cfg["prefix_exclusion_report_sha256"] == packet["expected_sources"]["prefix_exclusion_report"]["sha256"]
         and cfg["prefix_exclusion_core_receipt_sha256"] == packet["expected_sources"]["prefix_lemma_receipt"]["sha256"],
         "Original prefix evidence source bindings differ")
    modules["warm_ice_records_sparse"].validate_config(cfg, json_file(rd / "prefix_certificate.json")["prefixes"])
    need(exact(cfg.get("sample_provenance"), json_file(rd / "samples.json").get("continuation_provenance")),
         "Recovered sample provenance differs")
    need(sha_file(rd / "worker.log")["sha256"] == run.get("worker_log_sha256"), "Original worker log differs")
    created = []
    for name in ("queries", "query_commits", "datasets", "candidates", "refinements",
                 "validation", "discovered_evidence"):
        path = rd / name
        if not path.exists():
            path.mkdir()
            created.append(name)
    return cfg, run, created


def inspect_outcome(rd, cfg, run, github_run, modules):
    outcome = run["outcome"]
    if outcome == "UNKNOWN":
        history = modules["unknown_query36_transition_image"].audit_unknown_history(rd, cfg)
        candidates = sorted((rd / "candidates").glob("*.json"))
        need([p.name for p in candidates] in ([], ["000000.json"]), "Unknown run has extra candidate records")
        classification = "UNKNOWN_NO_VALIDATED_CANDIDATE"
        if candidates:
            classification = "UNKNOWN_WITH_UNVALIDATED_SAVED_CANDIDATE"
        terminal = json_file(rd / "terminal.json") if (rd / "terminal.json").is_file() else None
        native_proof_checked = False
        candidate_ready = False
    else:
        fields(github_run, {"conclusion": "success"}, "Completed native verdict workflow")
        fields(run, {"exit_code": 0, "stop_reason": None}, "Completed native verdict process")
        terminal = modules["direct36_transition_image_records"].checked_terminal(rd, cfg)
        need(terminal["outcome"] == outcome, "Run and checked terminal verdict differ")
        history = {k: terminal[k] for k in ("iteration", "query_sha256", "total_clauses",
                                          "total_variables", "config_sha256", "native_proof_sha256")}
        native_proof_checked = True
        candidate_ready = False
        classification = ("SAVED_EXACT_CANDIDATE_PENDING_DISTINCT36_TRANSITION_IMAGE_INTAKE"
                          if outcome == "CANDIDATE_EXACT_CHECK_PASSED" else
                          "COMPUTATIONAL_UNSAT_WITH_UNCHECKED_NATIVE_REFUTATION")
    need(history["query_sha256"] != OLD_QUERY_SHA and history["iteration"] == 0,
         "Original36-transition-image cannot reuse the completed original36-strengthened-profile query")
    need(type(history["total_clauses"]) is int and history["total_clauses"] == 25817775
         and type(history["total_variables"]) is int and history["total_variables"] == 639186,
         "Saved full query has invalid counts")
    return {"outcome": outcome, "classification": classification, "query": history,
            "terminal": terminal, "native_proof_byte_integrity_checked": native_proof_checked,
            "native_refutation_proof_checked": False,
            "candidate_ready_for_existing_intake": candidate_ready,
            "saved_candidate_has_three_completed_original_checks": outcome == "CANDIDATE_EXACT_CHECK_PASSED",
            "candidate_exact_checks_repeated_here": False, "candidate_exported": False,
            "p196_status": "UNRESOLVED", "lean_theorem": False}


def main():
    need(__debug__ and sys.flags.optimize == 0, "Existing reader assertions must stay enabled")
    resource.setrlimit(resource.RLIMIT_AS, (1024**3,) * 2)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", type=Path, required=True)
    parser.add_argument("--artifact-id", type=int, required=True)
    parser.add_argument("--artifact-sha256", required=True)
    parser.add_argument("--run-metadata", type=Path, required=True)
    parser.add_argument("--source-commit", required=True)
    parser.add_argument("--package", type=Path, required=True)
    parser.add_argument("--proof-readback", type=Path, required=True)
    parser.add_argument("--anchored-proof-readback", type=Path, required=True)
    parser.add_argument("--reachable-proof-readback", type=Path, required=True)
    parser.add_argument("--inactive-proof-readback", type=Path, required=True)
    parser.add_argument("--profile-proof-readback", type=Path, required=True)
    parser.add_argument("--reverse-proof-readback", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    need(len(args.artifact_sha256) == 64 and all(c in "0123456789abcdef" for c in args.artifact_sha256)
         and args.artifact_id > 0, "Invalid original artifact identity")
    need(not args.output.exists() and not args.output.resolve().is_relative_to(args.package.resolve()),
         "Use a fresh output directory outside the frozen package; never repeat a completed intake")
    metadata_raw, proof_raw = small(args.run_metadata), small(args.proof_readback)
    anchored_raw = small(args.anchored_proof_readback)
    reachable_raw = small(args.reachable_proof_readback)
    inactive_raw = small(args.inactive_proof_readback)
    profile_raw = small(args.profile_proof_readback)
    reverse_raw = small(args.reverse_proof_readback)
    github_run, artifact = original_metadata(strict_json(metadata_raw), args.source_commit,
                                             args.artifact_id, args.artifact_sha256)
    need(args.artifact.is_file() and args.artifact.stat().st_size == artifact["size_in_bytes"],
         "Original archive file size differs from metadata")
    actual_archive = sha_file(args.artifact)
    need(actual_archive == {"bytes": artifact["size_in_bytes"], "sha256": args.artifact_sha256},
         "Exact original ZIP bytes differ")
    need(digest(small(HERE / "dfa196_search/direct36_transition_image_binding.unbound.json")) == IMAGE_BINDING_SHA,
         "The exact Image source binding must precede reader imports")
    modules = pinned_readers()
    packet = checked_packet(args.package, proof_raw, anchored_raw, reachable_raw, inactive_raw, profile_raw, reverse_raw, modules)
    rows, expanded = zip_inventory(args.artifact)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    need(shutil.disk_usage(args.output.parent).free >= expanded + artifact["size_in_bytes"] + 64 * 1024**2,
         "Insufficient space for exact original archive and evidence preservation")
    args.output.mkdir()
    started = time.monotonic()
    copied_archive = args.output / "original_artifact.zip"
    copy_original(args.artifact, copied_archive, actual_archive)
    immutable(args.output / "original_run_metadata.json", metadata_raw)
    immutable(args.output / "accepted_proof_readback.json", proof_raw)
    immutable(args.output / "accepted_anchored_proof_readback.json", anchored_raw)
    immutable(args.output / "accepted_reachable_proof_readback.json", reachable_raw)
    immutable(args.output / "accepted_inactive_proof_readback.json", inactive_raw)
    immutable(args.output / "accepted_profile_support_proof_readback.json", profile_raw)
    immutable(args.output / "accepted_reverse_profile_proof_readback.json", reverse_raw)
    immutable(args.output / "accepted_strengthened_profile_copy_readback.json", packet["strengthened_raw"])
    immutable(args.output / "accepted_transition_image_copy_readback.json", packet["image_raw"])
    immutable(args.output / "frozen_manifest.json", packet["manifest_raw"])
    immutable(args.output / "frozen_dispatch.json", packet["dispatch_raw"])
    try:
        members = args.output / "members"
        members.mkdir()
        rows = extract_original(copied_archive, members, rows)
        dump(args.output / "original_member_inventory.json",
             {"archive": actual_archive, "expanded_bytes": expanded, "members": rows,
              "crc_checked_by_streaming_every_member": True})
        launch = check_outer_members(members, rows, packet)
        rd = members / RUN_PREFIX
        cfg, run, created_dirs = check_run_records(rd, packet, modules)
        result = inspect_outcome(rd, cfg, run, github_run, modules)
        # Existing readers retain six inherited proof groups, the same-witness 5/29 group, and the separate Image 1/4 group.
        need(exact(cfg["sources"]["incoming_profile_lean_gate"], packet["proof"]["identity"]),
             "Actual copied proof identity differs from the accepted readback")
        need(exact(cfg["sources"]["anchored_successor_lean_gate"], packet["anchored"]["identity"]),
             "Actual copied4/16 identity differs from the accepted readback")
        need(exact(cfg["sources"]["reachable_cutoff_lean_gate"], packet["reachable"]["identity"]),
             "Actual copied4/10 identity differs from the accepted readback")
        need(exact(cfg["sources"]["inactive_tail_lean_gate"], packet["inactive"]["identity"]),
             "Actual copied2/19 identity differs from the accepted readback")
        need(exact(cfg["sources"]["inactive_profile_lean_gate"], packet["profile"]["identity"]),
             "Actual copied1/9 identity differs from the accepted readback")
        need(exact(cfg["sources"]["reverse_profile_lean_gate"], packet["reverse"]["identity"]),
             "Actual copied1/4 identity differs from the accepted readback")
        need(exact(cfg["sources"]["profile_strengthened_lean_gate"], packet["strengthened"]),
             "Actual copied strengthened identity differs from the accepted readback")
        need(exact(cfg["sources"]["transition_image_lean_gate"], packet["image"]),
             "Actual copied Image identity differs from the accepted readback")
        result.update({
            "schema": "p196-original-first36_transition_image-artifact-and-terminal-intake-v1",
            "status": "PASS_ORIGINAL_ARTIFACT_AND_COMPLETE_QUERY_RECORDS",
            "source_commit": SOURCE_COMMIT, "run_id": ORIGINAL_RUN, "run_attempt": 1,
            "artifact_id": args.artifact_id, "artifact_bytes": artifact["size_in_bytes"],
            "artifact_sha256": args.artifact_sha256, "github_conclusion": github_run["conclusion"],
            "manifest_sha256": MANIFEST_SHA, "dispatch_sha256": digest(packet["dispatch_raw"]),
            "proof_readback_sha256": PROOF_READBACK_SHA,
            "anchored_proof_readback_sha256": ANCHOR_READBACK_SHA,
            "anchored_successor_gate": packet["anchored"]["identity"],
            "anchored_successor_order": ORDER,
            "construction_parent_commit": CONSTRUCTION_PARENT_COMMIT,
            "preparation_source_commit": PREPARATION_SOURCE_COMMIT,
            "inactive_proof_readback_sha256": INACTIVE_READBACK_SHA,
            "inactive_tail_gate": packet["inactive"]["identity"],
            "inactive_tail_order": INACTIVE_ORDER,
            "inactive_profile_proof_readback_sha256": PROFILE_READBACK_SHA,
            "inactive_profile_gate": packet["profile"]["identity"],
            "inactive_profile_order": PROFILE_ORDER, "inactive_collector_order": COLLECTOR_ORDER,
            "inactive_profile_controls_sha256": PROFILE_CONTROLS_SHA,
            "reverse_profile_proof_readback_sha256": REVERSE_READBACK_SHA,
            "reverse_profile_gate": packet["reverse"]["identity"],
            "reverse_profile_order": REVERSE_ORDER,
            "reverse_profile_controls_sha256": REVERSE_CONTROLS_SHA,
            "profile_strengthened_copy_readback_sha256": STRENGTHENED_READBACK_SHA,
            "profile_strengthened_gate": packet["strengthened"],
            "profile_strengthened_order": STRENGTHENED_ORDER,
            "operations_context_sha256": OPERATIONS_CONTEXT_SHA,
            "operations_context_review_sha256": OPERATIONS_CONTEXT_REVIEW_SHA,
            "transition_image_copy_readback_sha256": IMAGE_READBACK_SHA,
            "transition_image_gate": packet["image"],
            "transition_image_order": IMAGE_ORDER,
            "transition_image_binding_sha256": IMAGE_BINDING_SHA,
            "reachable_proof_readback_sha256": REACHABLE_READBACK_SHA,
            "reachable_cutoff_gate": packet["reachable"]["identity"],
            "reachable_cutoff_order": REACHABLE_ORDER,
            "incoming_profile_gate": packet["proof"]["identity"],
            "run": run, "dispatch_receipt": launch,
            "query_compressed": sha_file(rd / "queries/000000.json.gz"),
            "dataset_storage": json_file(rd / "dataset_storage/000000.json"),
            "original_member_count": len(rows), "empty_reader_directories_created": created_dirs,
            "reader_source_sha256": READER_SHA, "intake_source_sha256": digest(Path(__file__).read_bytes()),
            "original_first35_auditor_sha256": "588ac385c57ce12246b5afc84e2e78147ad992bb9f52aae3203e734312984438",
            "candidate_intake_route": CANDIDATE_ADAPTER,
            "execution": {"native_queries": 0, "solver_calls": 0, "Lean_calls": 0,
                          "proof_replays": 0, "semantic_control_replays": 0,
                          "candidate_exports": 0, "query_emissions": 0,
                          "original_query_scans": 1},
            "duplicate_native_query_forbidden": True, "elapsed_seconds": time.monotonic() - started,
        })
        for name, row in READER_SHA.items():
            need(digest(small(READERS / (name + ".py"))) == row, "Reader changed during intake")
        need(digest(small(HERE / "dfa196_search/direct36_transition_image_binding.unbound.json")) == IMAGE_BINDING_SHA,
             "Image source binding changed during intake")
        result_sha = dump(args.output / "original_terminal_readback.json", result)
    except Exception as exc:
        dump(args.output / "intake_incomplete.json",
             {"status": "INCOMPLETE_NO_TERMINAL_ACCEPTANCE", "error_type": type(exc).__name__,
              "error": str(exc), "source_commit": SOURCE_COMMIT, "run_id": ORIGINAL_RUN,
              "artifact": actual_archive, "solver_calls": 0, "Lean_calls": 0,
              "native_queries": 0, "candidate_exported": False, "p196_status": "UNRESOLVED"})
        raise
    print(json.dumps({"status": result["status"], "outcome": result["outcome"],
                      "classification": result["classification"],
                      "readback": str(args.output / "original_terminal_readback.json"),
                      "sha256": result_sha, "p196_status": "UNRESOLVED"}, sort_keys=True))


if __name__ == "__main__":
    main()

