"""Read-only verification of the already-acquired Fifteenth original artifact.

This program only parses saved JSON, text, ZIP and byte identities. It never
loads project Python, invokes Lean, fetches a provider, or changes a Git ref.
Root remains the sole original collector and native-admission authority.
"""
from pathlib import Path, PurePosixPath
import argparse
import binascii
import hashlib
import json
import re
import stat
import zipfile


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def fingerprint(data):
    return {"bytes": len(data), "sha256": sha(data), "git_blob_sha1": git(data)}


def json_file(path):
    if path.name == "TRANSFER_PRIVATE.json":
        raise ValueError("Private transfer file is outside the verification scope")
    return json.loads(path.read_text())


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--original", type=Path, default=Path("/workspace/scratch/f86b97150128/current-recovery/fifteenth-f1-original"))
    parser.add_argument("--active", type=Path, default=Path("/workspace/scratch/f86b97150128/current-recovery/root-fifteenth-active-finalization"))
    parser.add_argument("--candidate", type=Path, default=Path("/workspace/scratch/f86b97150128/current-recovery/root-fifteenth53-native/packet"))
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    R, A, P, O = args.original, args.active, args.candidate, args.output
    O.mkdir(parents=True, exist_ok=True)
    W = "r64-fourteen-four-fifteenth-native"
    B = "r64-fourteen-four-fifteenth-bootstrap"
    HEAD = "96b18a6568c7eb9bda98c561ee67f2b3c73d7a28"
    MODULE = "P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthSupport"
    ENDPOINT = MODULE + ".actual196_0001000_ten_eight_seventeen_fourteen_four_fifteenth_support"
    SCOPE = {"accepted_inputs": 53, "new_modules": 1, "new_endpoints": 1, "native_stages": 3}
    LIMITS = {"memory_bytes": 8589934592, "cpu_seconds": 1200, "wall_seconds": 1200, "cpus": 1, "stack_bytes": 67108864}
    RUNTIME_HASH = "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
    RECORDS_HASH = "8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"
    NATIVE_HASH = "cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4"
    checks, targets, inputs, inventory, omissions = [], [], [], [], []
    result_details = {}

    def ck(name, passed, detail=None):
        row = {"name": name, "pass": bool(passed)}
        if detail is not None:
            row["detail"] = detail
        checks.append(row)

    def local_bytes(path):
        if path.name == "TRANSFER_PRIVATE.json":
            raise ValueError("Private transfer file is outside the verification scope")
        data = path.read_bytes()
        inputs.append({"path": str(path), **fingerprint(data)})
        return data

    def runtime_check(label, record):
        ck(label + ".status", record["status"] == "passed")
        ck(label + ".exact_inventory", (record["manifest_sha256"], record["declared_records"], record["actual_entries"], record["declared_regular_files"]) == (RUNTIME_HASH, 5145, 5151, 4672))
        expected_parents = ["runtime/checker", "runtime/system-libraries", "runtime/system-libraries/usr", "runtime/system-libraries/usr/lib", "runtime/system-libraries/usr/lib/x86_64-linux-gnu", "runtime/toolchain"]
        ck(label + ".six_exact_parent_directories", record["hydrator_parent_directories"] == {p: {"path": p, "type": "directory", "mode": 493} for p in expected_parents})
        ck(label + ".unchanged", record["missing"] == record["extra"] == record["changed"] == [] and record["expected_records_sha256"] == record["actual_records_sha256"] == RECORDS_HASH)

    try:
        outer = local_bytes(R / "ORIGINAL_ARTIFACT.zip")
        inner = local_bytes(R / "ORIGINAL_INNER.zip")
        ck("outer.exact_original_identity", len(outer) == 37849006 and sha(outer) == "30cf701dad088b83fa7a766e5b1fa9b91ae2b5157fb2b03c68294a6b96566a1f")
        ck("inner.exact_original_identity", len(inner) == 38735268 and sha(inner) == "0738eefa629cb7586b60fe658ec62150dce98f9fa7050134afee29cf407d7649")
        with zipfile.ZipFile(R / "ORIGINAL_ARTIFACT.zip") as z:
            ck("outer.exact_single_carrier", z.namelist() == [W + "-evidence.zip"])
            carrier = z.read(W + "-evidence.zip")
            ck("outer.complete_crc_and_exact_inner", carrier == inner and binascii.crc32(carrier) & 0xffffffff == z.getinfo(W + "-evidence.zip").CRC)

        slots = json.loads(local_bytes(R / "CLOSED_ORIGINAL_SLOTS.json"))
        rm = json.loads(local_bytes(R / "ACTUAL_RUN_METADATA.json"))
        jm = json.loads(local_bytes(R / "ACTUAL_JOB_METADATA.json"))
        am = json.loads(local_bytes(R / "ACTUAL_ARTIFACT_METADATA.json"))
        ck("original.single_acquisition_slot", slots["run_id"] == 52022362060 and slots["job_id"] == 160849428518 and slots["head"] == HEAD and slots["attempt"] == slots["fence"] == 1 and slots["LOG"] == {"count": 0, "status": "NOT_REQUESTED"} and slots["ART"]["count"] == 1 and slots["ART"]["status"] == "COMPLETE_CLOSED" and slots["ART"]["artifact_id"] == 17941650355)
        ck("original.run_identity_and_success", rm["id"] == 52022362060 and rm["run_attempt"] == 1 and rm["head_sha"] == HEAD and rm["status"] == "completed" and rm["conclusion"] == "success" and rm["event"] == "push" and rm["head_branch"] == "research/f86-fourteen-four-fifteenth-native-20261225")
        ck("original.only_job_identity_and_success", len(jm["jobs"]) == 1 and jm["jobs"][0]["id"] == 160849428518 and jm["jobs"][0]["run_id"] == 52022362060 and jm["jobs"][0]["status"] == "completed" and jm["jobs"][0]["conclusion"] == "success")
        ck("original.all_job_steps_success", all(x["status"] == "completed" and x["conclusion"] == "success" for x in jm["jobs"][0]["steps"]))
        artifact = am["artifacts"][0]
        ck("original.artifact_identity", len(am["artifacts"]) == 1 and artifact["id"] == 17941650355 and artifact["size_in_bytes"] == len(outer) and artifact["digest"] == "sha256:" + sha(outer) and artifact["workflow_run"]["id"] == 52022362060 and artifact["workflow_run"]["head_sha"] == HEAD)

        with zipfile.ZipFile(R / "ORIGINAL_INNER.zip") as z:
            names = z.namelist()
            ns = set(names)
            ck("inner.exact_unique_member_count", len(names) == len(ns) == 2672)
            ck("inner.safe_relative_names", all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts and "\\" not in n and "\0" not in n for n in names))
            private = [n for n in names if PurePosixPath(n).name == "TRANSFER_PRIVATE.json"]
            ck("inner.no_private_transfer_member", private == [])
            if private:
                raise ValueError("Private transfer member found; no private member was read")

            def read_member(name):
                if PurePosixPath(name).name == "TRANSFER_PRIVATE.json":
                    raise ValueError("Private transfer member excluded")
                return z.read(name)

            export_name = W + "-export-manifest.json"
            export_body = read_member(export_name)
            export = json.loads(export_body)
            ck("export.exact_2671_payload_members", len(export["members"]) == 2671 and ns == set(export["members"]) | {export_name})
            ck("export.original_success_and_scope", export["schema"] == "p196-r64-fourteen-four-fifteenth-evidence-export-v1" and export["job_status"] == "success" and export["old_import_roots_exported"] is False and export["provider_cache_exported"] is False and export["runtime_binary_archive_exported"] is False)
            indexed = {}
            mode_counts = {}
            for name in names:
                body = read_member(name)
                info = z.getinfo(name)
                mode = info.external_attr >> 16
                row = {"path": name, **fingerprint(body), "crc32": info.CRC, "full_posix_mode": mode, "permission_mode": stat.S_IMODE(mode)}
                indexed[name] = row
                inventory.append(row)
                mode_counts[str(mode)] = mode_counts.get(str(mode), 0) + 1
                ck("zip.crc_regular_identity." + name, len(body) == info.file_size and binascii.crc32(body) & 0xffffffff == info.CRC and stat.S_ISREG(mode) and stat.S_IMODE(mode) in (0o444, 0o600, 0o644))
                if name != export_name:
                    desc = export["members"][name]
                    ck("export.full_body." + name, row["bytes"] == desc["bytes"] and row["sha256"] == desc["sha256"])
            ck("zip.every_original_member_fully_read", len(inventory) == 2672)

            selected = json.loads(local_bytes(R / "SELECTED_ORIGINAL_ROWS.json"))
            ck("selected.exact12_originals", len(selected) == 12)
            for row in selected:
                name = row["original_path"]
                body = local_bytes(R / "selected_originals" / name)
                i = indexed[name]
                ck("selected.complete_exact." + name, body == read_member(name) and all(i[k] == row[k] for k in ("bytes", "sha256", "git_blob_sha1", "crc32", "full_posix_mode")))

            pb = read_member(B + "/gate_pins.json")
            pins = json.loads(pb)
            cb = read_member(B + "/INDEPENDENT_CONTROL_REVIEW.json")
            control = json.loads(cb)
            req = json.loads(read_member(B + "/CONTROL_REVIEW_REQUIREMENTS.json"))
            oldpins = json.loads(local_bytes(P / "gate_pins.json"))
            finalization = json.loads(local_bytes(A / "FINALIZATION.json"))
            ck("active.pins_exact", pb == local_bytes(A / "gate_pins.json") and sha(pb) == "ad42993a5118f7d6ced7636c92c0dbaa5308f1eac9c6318578b720c5ee7e5456")
            ck("active.current_genuine_control_body", cb == local_bytes(A / "INDEPENDENT_CONTROL_REVIEW.json") and sha(cb) == "2a937c35bc0e64cd629862d28adf838c26937bf1c464e5f0e8fa0a93a48d91ef")
            ck("active.current_head_and_packet", finalization["commit"] == HEAD and finalization["tree"] == "8fdab75a66087edf942e4e38a80134b40e2300fb" and finalization["packet"] == "5bea42199bd07c65db947415b21ce9718d01e5a6" and finalization["packet_changes"] == ["INDEPENDENT_CONTROL_REVIEW.json", "gate_pins.json"])
            ck("active.scope_fence_flags", pins["enabled"] is True and pins["native_task_fence"] == 1 and pins["activation_blockers"] == [] and pins["new_scope"] == SCOPE and pins["limits"] == LIMITS and pins["toolchain"] == "leanprover/lean4:v4.19.0")
            ck("active.review_descriptor", pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json", "sha256": sha(cb)})
            ck("active.only_permitted_pin_finalization", {k: v for k, v in pins.items() if k not in ("enabled", "activation_blockers", "control_review", "files")} == {k: v for k, v in oldpins.items() if k not in ("enabled", "activation_blockers", "control_review", "files")} and {k: v for k, v in pins["files"].items() if k != "INDEPENDENT_CONTROL_REVIEW.json"} == {k: v for k, v in oldpins["files"].items() if k != "INDEPENDENT_CONTROL_REVIEW.json"})
            ck("review.genuine_current_inactive_approval", control["schema"] == 1 and control["status"] == req["required_status"] == "PASS_FOURTEEN_FOUR_FIFTEENTH53_SOURCE_CONTROL_REVIEW_INACTIVE" and control["candidate"]["commit"] == "f379a7083db425d3fb9b78fed4ae48238c77914f" and control["candidate"]["packet_tree"] == "f88744cc5f93652d9712bfd60042641efc7fa8bf")
            ck("review.exact_scope_limits_and_maps", control["approved_scope"] == SCOPE and control["approved_limits"] == LIMITS and control["approved_code_sha256"] == req["approved_code_sha256"] and len(control["approved_code_sha256"]) == 6 and control["approved_immutable_input_sha256"] == {k: v for k, v in pins["files"].items() if k != "INDEPENDENT_CONTROL_REVIEW.json"} and len(control["approved_immutable_input_sha256"]) == 2556)
            ck("review.exact_workflow_handoff", sha(read_member(B + "/WORKFLOW.yml")) == control["approved_workflow_sha256"] and sha(read_member(B + "/ACCEPTED53_HANDOFF.json")) == control["approved_input_handoff_sha256"])
            for name, digest in control["approved_code_sha256"].items():
                ck("review.exact_code." + name, indexed[B + "/" + name]["sha256"] == digest)
            controller = read_member(B + "/run_gate.py").decode()
            a = controller.index("        def stage(")
            b = controller.index('        need(len(record["targets"])', a)
            native = controller[a:b].encode()
            ck("native.unit_exact3921", len(native) == req["whole_native_body_bytes"] == 3921 and sha(native) == req["whole_native_body_sha256"] == NATIVE_HASH)
            ck("native.bounded_process_policy", 'preexec_fn=limits' in native.decode() and 'proc.wait(timeout=WALL_SECONDS)' in native.decode() and '"Refusing an existing new target object"' in native.decode() and '"Same-object replay identity changed"' in native.decode() and '"Same-object imported audit identity changed"' in native.decode())

            omitted_paths = {n for n in pins["files"] if n.endswith(".olean")}
            omissions = export["omitted_regular_files"]
            ck("pins.four_exact_historical_object_omissions", len(omitted_paths) == 4 and len(omissions) == 4 and {r["path"] for r in omissions} == {B + "/" + n for n in omitted_paths} and all(r["reason"] == "not_the_new_object" for r in omissions))
            ck("pins.exact2557", len(pins["files"]) == 2557)
            for name, digest in pins["files"].items():
                member = B + "/" + name
                ck("pin.exact_or_explicit_omission." + name, member not in ns if name in omitted_paths else member in indexed and indexed[member]["sha256"] == digest)
            bootstrap_names = {n for n in names if n.startswith(B + "/")}
            ck("bootstrap.exact2554_exported", bootstrap_names == {B + "/" + n for n in pins["files"] if n not in omitted_paths} | {B + "/gate_pins.json"} and len(bootstrap_names) == 2554)
            baseline = json.loads(read_member(B + "/BASELINE51_PRESERVATION.json"))
            ck("baseline2392.identity", baseline["baseline_commit"] == "cfda06fa3779c6067bacbcefa00816abbfbdb824" and baseline["baseline_packet_tree"] == "08972354fc6233d505e7478869e0ecee3512d046" and len(baseline["files"]) == 2392)
            for row in baseline["files"]:
                name = row["current_path"]
                member = B + "/" + name
                ok = pins["files"][name] == row["sha256"]
                if name in omitted_paths:
                    ok = ok and member not in ns
                else:
                    ok = ok and all(indexed[member][k] == row[k] for k in ("bytes", "sha256", "git_blob_sha1"))
                ck("baseline.exact_preservation." + row["original_path"], ok)

            manifest_body = read_member(B + "/accepted_imports.json")
            manifest = json.loads(manifest_body)
            old_manifest = json.loads(read_member(B + "/original51/accepted_imports.json"))
            run_body = read_member(W + "/evidence/run.json")
            run = json.loads(run_body)
            ck("run.original_success_identity", run["schema"] == "p196-r64-fourteen-four-fifteenth-native-v1-receipt" and run["source_commit"] == HEAD and run["status"] == "passed" and run["pins_sha256"] == sha(pb))
            ck("run.only_three_current_stages", run["scope"] == SCOPE and len(run["targets"]) == 1 and len(run["stages"]) == run["native_processes_started"] == run["native_launch_attempts"] == 3)
            ck("run.no_old_proof_or_canonical_execution", all(run[k] == 0 for k in ("old_source_compilations", "old_replays", "canonical_key_updates", "version_probes")) and run["canonical_activation"] is False)
            ck("accepted53.exact_manifest_bytes", manifest_body == local_bytes(P / "accepted_imports.json") and sha(manifest_body) == pins["closure"]["sha256"] == "0fb59232a6690844115c6947f1ff1c6fc5a6ec0ea763b692efd8345e0b4950f1" and pins["closure"]["expected_import_count"] == 53)
            ck("accepted53.preserve_complete_original51", manifest["imports"][:51] == old_manifest["imports"] and len(old_manifest["imports"]) == 51 and len(manifest["imports"]) == 53)
            added_names = [x["module"] for x in manifest["imports"][51:]]
            ck("accepted53.only_fourth_and_pruning_added", added_names == ["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumn", "P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumnPruning"] and all(not x["module"].endswith("FourteenFifthColumnSupport") for x in manifest["imports"]))
            snapshot = {x["module"].replace(".", "/") + ".olean": x["object"]["sha256"] for x in manifest["imports"]}
            ck("accepted53.original_snapshot", len(snapshot) == run["accepted_import_count"] == 53 and run["accepted_import_snapshot"] == snapshot)
            ck("accepted53.original_links", len(run["accepted_import_links"]) == 53 and {k: v["object_sha256"] for k, v in run["accepted_import_links"].items()} == snapshot and all(v["target"] == "/home/runner/work/_temp/" + W + "-imports/" + k for k, v in run["accepted_import_links"].items()))
            count_fields = {"original35_count": 35, "accepted91_count": 3, "accepted_prior_ten_count": 2, "accepted_boundary_count": 1, "accepted_eight_count": 1, "accepted_eight17_count": 1, "accepted_eleventh33_count": 1, "accepted_twenty_count": 1, "accepted_nineteen_count": 1, "accepted_qfour_count": 1, "accepted_qonetwo_count": 1, "accepted_twelve_count": 1, "accepted_fourteen_count": 1, "accepted_third_column_count": 1, "accepted_fourth_column_count": 1, "accepted_fourth_pruning_count": 1}
            ck("accepted53.exact_all_historical_cohort_counts", all(run[k] == v for k, v in count_fields.items()) and sum(count_fields.values()) == 53)
            graph = json.loads(read_member(B + "/EXACT_SOURCE_CLOSURE.json"))
            ck("closure.exact54_90_5", run["source_graph"] == graph["graph"] and len(run["source_graph"]) == graph["total_nodes"] == 54 and graph["project_edges"] == 90 and graph["standard_edges"] == 5 and graph["accepted_inputs"] == 53 and graph["new_modules"] == 1)
            intake_body = read_member(W + "/evidence/imports/intake.json")
            intake = json.loads(intake_body)
            ck("intake.original_identity_and_scope", sha(intake_body) == run["intake_sha256"] == "4bd7ed2ef5d5ff1a2b9e2d1cd0990d816ba6901c34bff5c1a4807dab8eea70ae" and intake["status"] == "passed" and intake["manifest_sha256"] == sha(manifest_body) and len(intake["modules"]) == 53 and intake["records"] == intake["context_conflicts"] == [] and intake["native_commands_run"] == 0 and intake["object_snapshot"] == snapshot)
            for row, observed in zip(manifest["imports"], intake["modules"]):
                mod = row["module"]
                path = mod.replace(".", "/")
                src_member = W + "/evidence/imports/" + path + ".lean"
                ck("intake.source_bytes." + mod, observed["module"] == mod and observed["imports"] == row["imports"] and observed["source_path"] == "/home/runner/work/_temp/" + src_member and observed["source_bytes"] == indexed[src_member]["bytes"] == row["source"]["bytes"] and observed["source_sha256"] == indexed[src_member]["sha256"] == row["source"]["sha256"])
                ck("intake.exact_object_and_provider_records." + mod, observed["object_path"] == "/home/runner/work/_temp/" + W + "-imports/" + path + ".olean" and observed["object_bytes"] == row["object"]["bytes"] and observed["object_sha256"] == row["object"]["sha256"] and observed["source_provider"] == row["source"] and observed["object_provider"] == row["object"] and observed["original_acceptance"] == row["original_acceptance"])
            for i, receipt in enumerate(intake["receipts"]):
                provider = manifest
                for key in receipt["manifest_pointer"].strip("/").split("/"):
                    key = key.replace("~1", "/").replace("~0", "~")
                    provider = provider[int(key)] if isinstance(provider, list) else provider[key]
                member = receipt["path"].removeprefix("/home/runner/work/_temp/")
                ck("intake.exact_saved_original_receipt." + str(i), provider == receipt["provider"] and indexed[member]["bytes"] == receipt["bytes"] == provider["bytes"] and indexed[member]["sha256"] == receipt["sha256"] == provider["sha256"])
            for i, download in enumerate(intake["downloads"]):
                ck("intake.original_download_identity." + str(i), download["bytes"] == download["provider"]["bytes"] and download["sha256"] == download["provider"]["sha256"])

            ck("runtime.exact_pinned_runtime", run["runtime"] == pins["runtime"] and run["runtime"]["compiler_sha256"] == "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023" and indexed[B + "/runtime_manifest.json"]["sha256"] == RUNTIME_HASH)
            ck("runtime.historical_unknowns_preserved", run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None and run["original_unknown_runtime_fields_preserved"] is True)
            ck("runtime.only_current_lean_root", run["lean_path"] == "/home/runner/work/_temp/" + W + "/objects" and run["project_lean_roots"] == [run["lean_path"]])
            runtime_check("runtime.before_native", run["runtime_inventory_before_native"])
            hydration = json.loads(read_member("r64-fourteen-four-fifteenth-runtime-hydration.log"))
            ck("runtime.original_hydration", hydration["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH" and hydration["records_verified"] == 5145 and hydration["regular_files_verified"] == 4672 and hydration["manifest_sha256"] == RUNTIME_HASH and all(hydration[k] == 0 for k in ("native_processes_launched", "p196_compilations", "p196_replays", "proof_acceptance_credit", "runtime_builds")))
            bootstrap_log = json.loads(read_member(B + ".log"))
            ck("bootstrap.preflight_zero_native", bootstrap_log == {"status": "preflight_passed", "scope": SCOPE, "native_processes_started": 0})
            controller_rows = [json.loads(line) for line in read_member(W + "-controller.log").decode().splitlines() if line.strip()]
            ck("controller.original_stage_records_exact", controller_rows == run["stages"])

            target = pins["targets"][0]
            actual = run["targets"][0]
            endpoint = json.loads(read_member(B + "/ENDPOINTS.json"))["endpoints"][0]
            stem = MODULE.split(".")[-1]
            module_path = MODULE.replace(".", "/")
            src_name = W + "/lean/" + module_path + ".lean"
            aud_name = W + "/lean/Audits/" + stem + ".lean"
            obj_name = W + "/objects/" + module_path + ".olean"
            src, aud, obj = (read_member(n) for n in (src_name, aud_name, obj_name))
            object_hash = sha(obj)
            ck("target.only_exact_module_endpoint", len(pins["targets"]) == 1 and target["module"] == actual["module"] == endpoint["module"] == MODULE and target["endpoints"] == [ENDPOINT] and endpoint["endpoint"] == ENDPOINT and actual["status"] == "passed")
            ck("target.exact_source", src == read_member(B + "/" + target["source_file"]) and len(src) == target["source_bytes"] == 16321 and sha(src) == target["source_sha256"] == actual["source_sha256"] == "355417f57566cd8866c35595f420408ef2d5e22a7bd367ab11ab35b655f7bd3c")
            ck("target.exact_full_audit", aud == read_member(B + "/" + target["audit_file"]) and len(aud) == target["audit_bytes"] == 8295 and sha(aud) == target["audit_sha256"] == actual["audit_sha256"] == "fc93bacd6c155bfe6013f1270893316f2069e660ccee7c2423f43c414f0ad1c1")
            ck("target.exact_original_object", len(obj) == 2092800 and object_hash == actual["object_sha256"] == "aa6c91bda0a71e4c3d84cb0a398277cad3d229bd903ebbe08a9e1bdf01625558" and git(obj) == "c6eb60a9cd374256fd690390757bebaa290f99af" and indexed[obj_name]["full_posix_mode"] == 33188 and indexed[obj_name]["permission_mode"] == 420)
            src_text, aud_text = src.decode(), aud.decode()
            source_start = src_text.index("theorem " + ENDPOINT.split(".")[-1]) + len("theorem " + ENDPOINT.split(".")[-1])
            source_type = src_text[source_start:src_text.index(" := by", source_start)]
            audit_match = re.search(r"^example\b", aud_text, re.M)
            audit_start = audit_match.end()
            audit_type = aud_text[audit_start:aud_text.index(" := by", audit_start)]
            ck("type.whole_original_source_and_literal_audit", source_type == endpoint["literal_type"] and audit_type == endpoint["audit_literal_type"] and sha(source_type.encode()) == endpoint["literal_type_sha256"] and sha(audit_type.encode()) == endpoint["audit_literal_type_sha256"] and endpoint["full_declaration"] in src_text)
            binders = re.findall(r"\(([A-Za-z][A-Za-z0-9_]*)\s*:", endpoint["public_telescope"])
            ck("type.exact_original17_14_five", binders == ["t", "ht", "d", "L", "hcan", "hL", "hcU", "hcT", "hcR", "hQ", "hg", "h0", "h1", "h2", "hpal", "hQone", "hUthree"] and (endpoint["original_binders"], endpoint["original_premises"], endpoint["conclusion_implications"], endpoint["additional_public_premises"]) == (17, 14, 5, 0) and source_type.startswith(endpoint["public_telescope"]) and endpoint["retained_entire_pruning_conclusion"] is True)
            authority = pins["source_authorities"][MODULE]
            rb = read_member(B + "/" + authority["file"])
            source_review = json.loads(rb)
            ck("source_review.genuine_identity", len(rb) == authority["bytes"] == 41548 and sha(rb) == authority["sha256"] == "c3db1811edb6b7d753b4e19f2552a0941c2ac5f5b69d95c66b8e1fd2e04b949f" and git(rb) == authority["git_blob_sha1"] and authority["review_commit"] == "88779732c1e0cfe8334961c7ffa4f8dec2fcc33a")
            ck("source_review.current_contract", source_review["schema"] == 1 and source_review["status"] == "PASS_UNCOMPILED" and source_review["candidate"]["commit"] == authority["candidate_commit"] == "82be700eac045dd95701d657bbb0c2463ad88db1" and source_review["module"] == MODULE and source_review["endpoint"] == ENDPOINT and source_review["exact_source_scope"] == {"new_modules": 1, "endpoints": 1} and source_review["complete_source_type"] == source_type and source_review["complete_literal_audit_type"] == audit_type and source_review["public_telescope"] == endpoint["public_telescope"])
            ck("source_review.exact_source_audit_identities", source_review["source"]["sha256"] == sha(src) and source_review["source"]["bytes"] == len(src) and source_review["source"]["git_blob_sha1"] == git(src) and source_review["audit"]["sha256"] == sha(aud) and source_review["audit"]["bytes"] == len(aud) and source_review["audit"]["git_blob_sha1"] == git(aud))
            ck("target.standard_axioms_and_null_originals", actual["endpoint_axioms"] == {ENDPOINT: ["propext", "Classical.choice", "Quot.sound"]} and actual["trace_sha256"] is None and actual["canonical_replay_key"] is None)
            exact_log = ("'" + ENDPOINT + "' depends on axioms: [propext, Classical.choice, Quot.sound]").encode()
            compiler = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
            checker = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
            flags = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]
            commands = [[compiler, *flags, "-o", run["lean_path"] + "/" + module_path + ".olean", module_path + ".lean"], [checker, MODULE], [compiler, *flags, "Audits/" + stem + ".lean"]]
            times = [20.609980605000004, 3.2768688370000234, 0.9710907359999794]
            for i, stage in enumerate(run["stages"]):
                label = ["compile", "official_replay", "imported_audit"][i]
                log = read_member(W + "/evidence/" + stage["log"])
                ck("stage." + label + ".actual_success_command", stage["module"] == MODULE and stage["stage"] == label and stage["status"] == "passed" and stage["returncode"] == 0 and stage["command"] == commands[i] and stage["cwd"] == "/home/runner/work/_temp/" + W + "/lean" and stage["seconds"] == times[i] and 0 <= stage["seconds"] < LIMITS["wall_seconds"])
                ck("stage." + label + ".exact_original_log", sha(log) == stage["log_sha256"] and (log == b"" if i == 1 else b" ".join(log.split()) == exact_log) and b"sorryAx" not in log and b"error:" not in log)
                post = stage["postcheck"]
                ck("stage." + label + ".unchanged53_modes_links", post["status"] == "passed" and post["accepted_import_count"] == post["actual_link_count"] == 53 and post["restored_objects"] == {"status": "passed", "count": 53} and post["failures"] == post["mode_failures"] == [])
                ck("stage." + label + ".same_original_new_object", post["new_object_hashes"] == {module_path + ".olean": object_hash})
                runtime_check("stage." + label + ".runtime", post["runtime"])
            ck("run.exact_final_postcheck", run["latest_postcheck"] == run["stages"][-1]["postcheck"])
            ck("export.only_current_new_object", [n for n in names if n.endswith(".olean")] == [obj_name] and export["allowed_new_objects"] == [obj_name])
            targets.append({"module": MODULE, "endpoint": ENDPOINT, "status": "ORIGINAL_COMPILE_REPLAY_FULL_AUDIT_VERIFIED_PENDING_ROOT_ADMISSION", "source": {"member": src_name, **fingerprint(src)}, "audit": {"member": aud_name, **fingerprint(aud)}, "object": {"member": obj_name, **fingerprint(obj), "crc32": indexed[obj_name]["crc32"], "original_full_posix_mode": 33188, "original_permission_mode": 420}, "trace_sha256": None, "canonical_replay_key": None, "original_binders": 17, "original_premises": 14, "conclusion_implications": 5, "additional_public_premises": 0, "complete_source_type": source_type, "complete_literal_audit_type": audit_type, "public_telescope": endpoint["public_telescope"], "genuine_source_review": authority, "actual_stage_records": run["stages"], "endpoint_axioms": actual["endpoint_axioms"]})
            result_details.update({"complete_member_count": len(names), "export_payload_count": len(export["members"]), "mode_counts": mode_counts, "bootstrap_files_original": len(pins["files"]) + 1, "bootstrap_files_exported": len(bootstrap_names), "historical_old_binary_omissions": omissions, "original51_bootstrap_rows": len(baseline["files"]), "accepted_source_bodies_checked": len(intake["modules"]), "original_receipt_bodies_checked": len(intake["receipts"]), "original_download_metadata_records": len(intake["downloads"]), "manifest": {"member": export_name, **fingerprint(export_body)}, "run_receipt": {"member": W + "/evidence/run.json", **fingerprint(run_body)}, "original_active_pins": fingerprint(pb), "current_genuine_control_review": fingerprint(cb), "current_genuine_control_review_commit": "1aaf72fe2df47766049d1e122ce8320bda666595", "current_genuine_source_review_commit": "88779732c1e0cfe8334961c7ffa4f8dec2fcc33a", "native_unit": {"bytes": len(native), "sha256": sha(native)}, "resource_limits": LIMITS})
    except Exception as exc:
        ck("verifier.completed_all_required_sections", False, {"exception_type": type(exc).__name__, "message": str(exc), "classification": "DATA verifier/input inspection exception; no native failure inferred"})

    bad = [x for x in checks if not x["pass"]]
    ck("target.exact_one_complete_verified_target", len(targets) == 1)
    bad = [x for x in checks if not x["pass"]]
    report = {"schema": 1, "status": "PASS_HELD_ORIGINAL_FIFTEENTH_DATA_VERIFICATION" if not bad else "FAIL_HELD_ORIGINAL_FIFTEENTH_DATA_VERIFICATION", "P196": "UNDECIDED", "original": {"run": 52022362060, "job": 160849428518, "attempt": 1, "head": HEAD, "artifact_id": 17941650355, "outer_bytes": 37849006, "outer_sha256": "30cf701dad088b83fa7a766e5b1fa9b91ae2b5157fb2b03c68294a6b96566a1f", "inner_bytes": 38735268, "inner_sha256": "0738eefa629cb7586b60fe658ec62150dce98f9fa7050134afee29cf407d7649"}, "scope": SCOPE, "checks": checks, "check_count": len(checks), "failed_checks": bad, "targets": targets, "details": result_details, "original_acquisition_counters": {"LOG": 0, "ART": 1, "ART_closed": True, "collector": "Root64", "new_original_calls_by_this_verifier": 0}, "role_disclosure": {"data_verifier": "uniform_gluing", "prior_current_control_author": True, "prior_current_source_reviewer": True, "genuine_current_control_reviewer": "audit_existing", "original_provider_collector": "root", "new_native_admission_by_verifier": False}, "qualifications": {"complete_saved_outer_and_inner_archives_read": not bad, "old_import_object_roots_not_exported": True, "old_objects_not_rehashed_by_this_verifier": True, "unchanged53_evidence": "Exact original source bodies, intake providers/acceptance records, snapshot/link identities and all three actual stage postchecks; original object roots remain intentionally outside the export.", "runtime_evidence": "Exact original runtime manifest, hydration record, initial and all stage postchecks; no runtime binary execution or rebuild.", "historical_trace_keys_modes_unknowns_preserved": True, "no_current_raw_job_log_acquisition": True, "native_acceptance_requires_root_custody_publication": True}, "execution": {"project_code_loaded": 0, "controller": 0, "project_helper": 0, "AST": 0, "Lean": 0, "compiler": 0, "official_replay": 0, "native": 0, "model": 0, "provider": 0, "original_endpoint": 0, "ref_mutation": 0}}
    report_path = O / "FIFTEENTH_ORIGINAL_DATA_CHECKS.json"
    report_body = (json.dumps(report, indent=2, ensure_ascii=False) + "\n").encode()
    report_path.write_bytes(report_body)
    bindings = {"schema": 1, "original_local_inputs": inputs, "complete_original_zip_member_identities": inventory, "private_transfer_files_read": 0}
    binding_body = (json.dumps(bindings, indent=2, ensure_ascii=False) + "\n").encode()
    (O / "ORIGINAL_DATA_BINDINGS.json").write_bytes(binding_body)
    reproduction = {"schema": 1, "kind": "standalone_saved_original_DATA_only", "script": {"file": "VERIFY_ORIGINAL_NATIVE.py", **fingerprint(Path(__file__).read_bytes())}, "input_directories": {"original": str(R), "active": str(A), "candidate": str(P)}, "command": ["python", str(Path(__file__).resolve()), "--original", str(R), "--active", str(A), "--candidate", str(P), "--output", str(O)], "report": {"file": report_path.name, **fingerprint(report_body)}, "bindings": {"file": "ORIGINAL_DATA_BINDINGS.json", **fingerprint(binding_body)}, "no_project_or_native_execution": True, "root_retains_custody_and_admission": True}
    (O / "REPRODUCTION.json").write_text(json.dumps(reproduction, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({"status": report["status"], "checks": len(checks), "failed": bad, "report": fingerprint(report_body), "targets": [{"module": t["module"], "object": t["object"]} for t in targets]}, ensure_ascii=False))
    return bool(bad)


if __name__ == "__main__":
    raise SystemExit(main())
