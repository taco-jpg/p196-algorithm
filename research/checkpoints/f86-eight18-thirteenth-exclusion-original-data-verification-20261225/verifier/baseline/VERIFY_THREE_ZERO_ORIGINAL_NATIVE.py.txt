"""Standalone DATA verification of Root's closed original 52024986989 artifact.

Only standard-library parsing of held JSON/text/ZIP bytes is performed. Project
code, Lean, checker, controllers, helpers, network and Git actions are absent.
The original two proof executions are observed evidence, never reexecuted here.
Root alone retains original custody publication and native admission authority.
"""
from pathlib import Path, PurePosixPath
import argparse
import binascii
import hashlib
import io
import json
import re
import stat
import zipfile

HEAD = "e544234ae062f8cd81dfd683bb16dd33e19eb1bd"
CANDIDATE = "99c06bca8c72283cadc982b73c02356ff4798689"
CONTROL_COMMIT = "0cfaeaba335357d126ce502ca893867a3999cbbc"
SOURCE_REVIEW = "51bed36f2cf291672eae2a2e5a7cc9bea2bc8aa2"
W = "r64-fourteen-three-zero-cut-native"
B = "r64-fourteen-three-zero-cut-bootstrap"
PREFIX = "/home/runner/work/_temp/"
SCOPE = {"accepted_inputs": 54, "new_modules": 2, "new_endpoints": 2, "native_stages": 6}
LIMITS = {"memory_bytes": 8589934592, "cpu_seconds": 1200, "wall_seconds": 1200, "cpus": 1, "stack_bytes": 67108864}
RUNTIME_HASH = "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
RECORDS_HASH = "8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"
NATIVE_HASH = "cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4"
MODULE_PREFIX = "P196.Actual196NongrowthAdjacency."
TARGETS = [
    {"module": MODULE_PREFIX + "ZeroGapGrowingNineMirrorTailForcesHighCut",
     "endpoint": MODULE_PREFIX + "ZeroGapGrowingNineMirrorTailForcesHighCut.growing_nine_mirror_boundary_forces_high_output_cut",
     "source": [4455, "c9fb3f11c44770355391ca44e8cf1d347863e483b44052a9901a4d864b669f09"],
     "audit": [794, "30b67bff927b6f410baeabc4905067879810ceb192f6b7445a97af1048f0351c"],
     "object": [610800, "b81e46d8a86a5f819284d046a85ee109abddd45747ecff86084ce632408ef811"],
     "source_review": [9302, "aea5430c8bb824afa8cfe38411109ba2ee51754e5a24209cdccdd7fe1d9e3220"],
     "telescope": [16, 11, 0], "axioms": ["propext", "Quot.sound"],
     "argument_names": ["v", "q", "V", "Q", "s", "hv", "hq", "hvG", "hWidth", "hvq", "hs", "hsV", "hHead", "hPrevious", "hLow", "hHigh"],
     "times": [1.723135936999995, 1.1210537960000124, 0.21959809100000882],
     "log": [171, "c60dadc991ece085285190775190541e9c6eab1f46ab815761d8974d4bdde2a8"]},
    {"module": MODULE_PREFIX + "OuterElevenTenEightSeventeenFourteenThreeZeroCut",
     "endpoint": MODULE_PREFIX + "OuterElevenTenEightSeventeenFourteenThreeZeroCut.actual196_0001000_ten_eight_seventeen_fourteen_three_zero_cut",
     "source": [32012, "52780be4faa6559f03a07d714a83daf8f73b8de88bdb69d360232d21a7ce4782"],
     "audit": [8521, "464c1c16b5171f67fed1ead9c33252ededa9c77cdac402d5a688d6a9978df34d"],
     "object": [3030696, "3cc7ea744c39d14f4ea2939d97372d915f802f177a2ec391a9bc748e01efffed"],
     "source_review": [30398, "9b152d6de8835b1cc724dfdd97ba1f090b522fd743b1529e8e7333f50be259da"],
     "telescope": [17, 14, 5], "axioms": ["propext", "Classical.choice", "Quot.sound"],
     "argument_names": ["t", "ht", "d", "L", "hcan", "hL", "hcU", "hcT", "hcR", "hQ", "hg", "h0", "h1", "h2", "hpal", "hQone", "hUthree"],
     "times": [11.599159222000011, 5.682372913000009, 1.271551400000007],
     "log": [207, "2ddfe3e57e2db89510372cba17fa92f52dd53995a89f6db7b8e3c8b76083731c"]},
]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(data, kind="blob"):
    return hashlib.sha1(kind.encode() + b" " + str(len(data)).encode() + b"\0" + data).hexdigest()


def fingerprint(data):
    return {"bytes": len(data), "sha256": sha(data), "git_blob_sha1": git(data)}


def unique_pairs(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate JSON key: " + key)
        result[key] = value
    return result


def parse_json(data):
    return json.loads(data.decode("utf-8"), object_pairs_hook=unique_pairs)


def json_bytes(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()


def safe_name(name):
    p = PurePosixPath(name)
    return (isinstance(name, str) and bool(name) and str(p) == name
            and not p.is_absolute() and all(x not in ("", ".", "..") for x in name.split("/"))
            and "\\" not in name and ":" not in name
            and all(ord(c) >= 32 and ord(c) != 127 for c in name)
            and all(x.upper() != "TRANSFER_PRIVATE.JSON" for x in p.parts))


def tree_identity(rows):
    root = {}
    for row in rows:
        if not safe_name(row["path"]) or row["mode"] not in ("100644", "100755"):
            raise ValueError("Unsafe current Git row")
        node = root
        parts = row["path"].split("/")
        for part in parts[:-1]:
            node = node.setdefault(part, {})
            if not isinstance(node, dict):
                raise ValueError("Git directory/blob collision")
        if parts[-1] in node:
            raise ValueError("Duplicate Git row")
        node[parts[-1]] = (row["mode"], row["git_blob_sha1"])
    def build(node):
        entries = []
        for name, value in node.items():
            directory = isinstance(value, dict)
            mode, digest = ("40000", build(value)) if directory else value
            entries.append(((name + ("/" if directory else "")).encode(), mode.encode() + b" " + name.encode() + b"\0" + bytes.fromhex(digest)))
        return git(b"".join(body for _, body in sorted(entries)), "tree")
    return build(root)


def main():
    default = Path("/workspace/scratch/f86b97150128/current-recovery")
    parser = argparse.ArgumentParser()
    parser.add_argument("--original", type=Path, default=default / "three-zero-f1-original")
    parser.add_argument("--active", type=Path, default=default / "root-three-zero-active-finalization")
    parser.add_argument("--candidate", type=Path, default=default / "root-three-zero54-native/packet")
    parser.add_argument("--rows", type=Path, default=default / "root-three-zero54-native/CURRENT_GIT_ROWS.json")
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    R, A, P, O = args.original, args.active, args.candidate, args.output
    O.mkdir(parents=True, exist_ok=True)
    checks, inputs, inventory, targets, omissions = [], [], [], [], []
    details = {}

    def ck(name, passed, detail=None):
        row = {"name": name, "pass": bool(passed)}
        if detail is not None:
            row["detail"] = detail
        checks.append(row)
        return bool(passed)

    def local_bytes(path, cap=67108864):
        if any(x.upper() == "TRANSFER_PRIVATE.JSON" for x in path.parts):
            raise ValueError("Private transfer file excluded")
        if path.is_symlink() or not path.is_file() or path.stat().st_size > cap:
            raise ValueError("Expected bounded regular input: " + str(path))
        body = path.read_bytes()
        inputs.append({"path": str(path), **fingerprint(body)})
        return body

    def pin_ok(body, pair):
        return [len(body), sha(body)] == pair

    def runtime_check(label, rec):
        ck(label + ".passed", rec["status"] == "passed")
        ck(label + ".exact5151", (rec["manifest_sha256"], rec["declared_records"], rec["actual_entries"], rec["declared_regular_files"]) == (RUNTIME_HASH, 5145, 5151, 4672))
        parents = ["runtime/checker", "runtime/system-libraries", "runtime/system-libraries/usr", "runtime/system-libraries/usr/lib", "runtime/system-libraries/usr/lib/x86_64-linux-gnu", "runtime/toolchain"]
        ck(label + ".six_parent_modes", rec["hydrator_parent_directories"] == {p: {"path": p, "type": "directory", "mode": 493} for p in parents})
        ck(label + ".whole_records_unchanged", rec["expected_records_sha256"] == rec["actual_records_sha256"] == RECORDS_HASH and rec["missing"] == rec["extra"] == rec["changed"] == [])

    try:
        outer = local_bytes(R / "ORIGINAL_ARTIFACT.zip")
        inner = local_bytes(R / "ORIGINAL_INNER.zip")
        ck("outer.exact_provider_bound_bytes", pin_ok(outer, [38385050, "5bf72e87f76272d7add2f3e736b4df8d53a642b74ff3696a8b51fca8767f2f30"]))
        ck("inner.exact_saved_bytes", pin_ok(inner, [39265868, "803c4cdaac14feae6dd412a09eb220a661e9c0362ade6e1e336240d7125df9ba"]))
        with zipfile.ZipFile(io.BytesIO(outer)) as z:
            ck("outer.sole_exact_carrier", z.namelist() == [W + "-evidence.zip"])
            info = z.getinfo(W + "-evidence.zip")
            ck("outer.regular_bounded_carrier", info.orig_filename == info.filename and info.external_attr >> 16 == 33188 and not info.flag_bits & 1 and info.compress_type in (0, 8) and info.file_size == len(inner))
            carrier = z.read(info)
            ck("outer.full_decompression_crc_inner_equality", carrier == inner and (binascii.crc32(carrier) & 0xffffffff) == info.CRC)
        slots = parse_json(local_bytes(R / "CLOSED_ORIGINAL_SLOTS.json"))
        rm = parse_json(local_bytes(R / "ACTUAL_RUN_METADATA.json"))
        jm = parse_json(local_bytes(R / "ACTUAL_JOB_METADATA.json"))
        am = parse_json(local_bytes(R / "ACTUAL_ARTIFACT_METADATA.json"))
        ck("original.closed_slots_exact", slots["run_id"] == 52024986989 and slots["job_id"] == 160857813308 and slots["head"] == HEAD and slots["attempt"] == slots["fence"] == 1 and slots["LOG"] == {"count": 0, "status": "NOT_REQUESTED"} and slots["ART"]["count"] == 1 and slots["ART"]["status"] == "COMPLETE_CLOSED" and slots["ART"]["artifact_id"] == 17941874139)
        ck("original.provider_run_exact_success", rm["id"] == 52024986989 and rm["run_attempt"] == 1 and rm["head_sha"] == HEAD and rm["status"] == "completed" and rm["conclusion"] == "success" and rm["event"] == "push" and rm["head_branch"] == "research/f86-fourteen-three-zero-cut-native-20261225" and rm["workflow_id"] == 469705660)
        ck("original.singular_job", set(jm) == {"jobs"} and len(jm["jobs"]) == 1)
        job = jm["jobs"][0]
        ck("original.job_identity", job["id"] == 160857813308 and job["run_id"] == 52024986989 and job["name"] == "verify" and job["status"] == "completed" and job["conclusion"] == "success" and job["logs_url"] is None)
        ck("original.nine_successful_steps", [x["number"] for x in job["steps"]] == [1, 2, 3, 4, 5, 6, 7, 14, 15] and all(x["status"] == "completed" and x["conclusion"] == "success" for x in job["steps"]))
        for step in ["Preserve and verify exact fifty-four-input bootstrap", "Restore the exact previously exported runtime", "Verify generic then ThreeZeroCut: two new modules and two complete full16/full17 endpoints", "Preserve every actual input and diagnostic"]:
            ck("original.expected_step." + step, sum(x["name"] == step for x in job["steps"]) == 1)
        artifact = am["artifacts"][0]
        ck("original.artifact_exact_provider_digest", len(am["artifacts"]) == 1 and artifact["id"] == 17941874139 and artifact["name"] == "f86-fourteen-three-zero-cut-52024986989-1" and artifact["size_in_bytes"] == len(outer) and artifact["digest"] == "sha256:" + sha(outer) and artifact["expired"] is False and artifact["workflow_run"]["id"] == 52024986989 and artifact["workflow_run"]["head_sha"] == HEAD)

        with zipfile.ZipFile(io.BytesIO(inner)) as z:
            infos = z.infolist()
            names = [i.filename for i in infos]
            ns = set(names)
            ck("inner.exact2644_unique_members", len(names) == len(ns) == 2644)
            if not ck("inner.safe_names_no_private_members", all(safe_name(n) for n in names)):
                raise ValueError("Unsafe archive name; no member content inspected")
            expanded = sum(i.file_size for i in infos)
            ck("inner.expansion_exact_and_bounded", expanded == 205023738 and expanded <= 268435456 and max(i.file_size for i in infos) == 6331079)
            for info in infos:
                if not (info.orig_filename == info.filename and not info.is_dir() and not info.flag_bits & 1 and info.compress_type in (0, 8) and stat.S_ISREG(info.external_attr >> 16) and 0 <= info.file_size <= 67108864):
                    raise ValueError("Unsafe original ZIP member: " + info.filename)

            def member(name):
                if not safe_name(name):
                    raise ValueError("Unsafe requested member")
                info = z.getinfo(name)
                pieces, total = [], 0
                with z.open(info) as stream:
                    while True:
                        piece = stream.read(min(1048576, info.file_size - total + 1))
                        if not piece:
                            break
                        pieces.append(piece)
                        total += len(piece)
                        if total > info.file_size:
                            raise ValueError("Declared original member bound exceeded")
                body = b"".join(pieces)
                if total != info.file_size or (binascii.crc32(body) & 0xffffffff) != info.CRC:
                    raise ValueError("Incomplete original member or CRC mismatch")
                return body

            export_name = W + "-export-manifest.json"
            export_body = member(export_name)
            export = parse_json(export_body)
            ck("export.exact2643_payload_census", len(export["members"]) == 2643 and ns == set(export["members"]) | {export_name})
            ck("export.original_success_boundaries", export["schema"] == "p196-r64-fourteen-three-zero-cut-evidence-export-v1" and export["job_status"] == "success" and export["old_import_roots_exported"] is False and export["provider_cache_exported"] is False and export["runtime_binary_archive_exported"] is False)
            indexed, mode_counts = {}, {}
            for info in infos:
                name = info.filename
                body = member(name)
                mode = info.external_attr >> 16
                row = {"path": name, **fingerprint(body), "crc32": info.CRC, "full_posix_mode": mode, "permission_mode": stat.S_IMODE(mode)}
                indexed[name] = row
                inventory.append(row)
                mode_counts[str(mode)] = mode_counts.get(str(mode), 0) + 1
                ck("zip.complete_crc_regular_mode." + name, len(body) == info.file_size and (binascii.crc32(body) & 0xffffffff) == info.CRC and stat.S_IMODE(mode) in (0o444, 0o600, 0o644))
                if name != export_name:
                    desc = export["members"][name]
                    ck("export.exact_whole_body." + name, row["bytes"] == desc["bytes"] and row["sha256"] == desc["sha256"])
            ck("zip.actual_mode_census", mode_counts == {"33188": 2542, "33060": 101, "33152": 1})
            selected = parse_json(local_bytes(R / "SELECTED_ORIGINAL_ROWS.json"))
            ck("selected.exact18_originals", len(selected) == len({r["original_path"] for r in selected}) == 18)
            for row in selected:
                name = row["original_path"]
                body = local_bytes(R / "selected_originals" / name)
                ck("selected.whole_original_equality." + name, body == member(name) and all(indexed[name][k] == row[k] for k in ("bytes", "sha256", "git_blob_sha1", "crc32", "full_posix_mode")))

            pb = member(B + "/gate_pins.json")
            cb = member(B + "/INDEPENDENT_CONTROL_REVIEW.json")
            pins, control = parse_json(pb), parse_json(cb)
            oldpins = parse_json(local_bytes(P / "gate_pins.json"))
            req = parse_json(member(B + "/CONTROL_REVIEW_REQUIREMENTS.json"))
            finalization = parse_json(local_bytes(A / "FINALIZATION.json"))
            ck("active.exact_pins", pb == local_bytes(A / "gate_pins.json") and pin_ok(pb, [477023, "e93d805446c5a90cb52b06dc88c8fc58102cadb506d991e7dcce7f0eb68c5b34"]))
            ck("active.genuine_control_body", cb == local_bytes(A / "INDEPENDENT_CONTROL_REVIEW.json") and pin_ok(cb, [476600, "af0b43bb76ce5001febf94e919c56d7a0761f601b5015d2abc6b211e2f76aad6"]))
            ck("active.exact_finalization", finalization["commit"] == HEAD and finalization["tree"] == "291187a972951c37b699513972c42d80af71778c" and finalization["packet"] == "a9d3b0db21c7b1607c14842ee01d6695595726ad" and finalization["old_packet"] == "023e125ef4d4ceb04730c42b0126d99236a3ee32" and finalization["packet_changes"] == ["INDEPENDENT_CONTROL_REVIEW.json", "gate_pins.json"])
            ck("active.only_approved_finalization_fields", {k:v for k,v in pins.items() if k not in ("enabled", "activation_blockers", "control_review", "files")} == {k:v for k,v in oldpins.items() if k not in ("enabled", "activation_blockers", "control_review", "files")} and {k:v for k,v in pins["files"].items() if k != "INDEPENDENT_CONTROL_REVIEW.json"} == {k:v for k,v in oldpins["files"].items() if k != "INDEPENDENT_CONTROL_REVIEW.json"})
            ck("active.exact_scope_limits_fence", pins["enabled"] is True and pins["native_task_fence"] == 1 and pins["activation_blockers"] == [] and pins["new_scope"] == SCOPE and pins["limits"] == LIMITS and pins["toolchain"] == "leanprover/lean4:v4.19.0")
            ck("active.exact_descriptor_and_pin", pins["control_review"] == {"file":"INDEPENDENT_CONTROL_REVIEW.json", "sha256":sha(cb)} and pins["files"]["INDEPENDENT_CONTROL_REVIEW.json"] == sha(cb))
            ck("review.exact_genuine_candidate_status", control["schema"] == 1 and control["status"] == req["required_status"] == "PASS_FOURTEEN_THREE_ZERO_CUT54_SOURCE_CONTROL_REVIEW_INACTIVE" and control["candidate"]["commit"] == CANDIDATE and control["candidate"]["packet_tree"] == "023e125ef4d4ceb04730c42b0126d99236a3ee32")
            ck("review.exact_current_approvals", control["approved_scope"] == SCOPE and control["approved_limits"] == LIMITS and control["approved_code_sha256"] == req["approved_code_sha256"] and len(control["approved_code_sha256"]) == 6 and control["approved_immutable_input_sha256"] == {k:v for k,v in pins["files"].items() if k != "INDEPENDENT_CONTROL_REVIEW.json"} and len(control["approved_immutable_input_sha256"]) == 2520)
            ck("review.exact_workflow_handoff", sha(member(B + "/WORKFLOW.yml")) == control["approved_workflow_sha256"] == "06de5296e780dee6a1a87cfea96bf7781805ff9a0c174943b875ba07728246e6" and sha(member(B + "/ACCEPTED54_HANDOFF.json")) == control["approved_input_handoff_sha256"])
            for name, wanted in control["approved_code_sha256"].items():
                ck("review.current_code." + name, indexed[B + "/" + name]["sha256"] == wanted)
            controller = member(B + "/run_gate.py").decode()
            start = controller.index("        def stage(")
            end = controller.index('        need(len(record["targets"])', start)
            native = controller[start:end].encode()
            ck("native.exact3921_reviewed_unit", len(native) == req["whole_native_body_bytes"] == 3921 and sha(native) == req["whole_native_body_sha256"] == NATIVE_HASH)
            claim = parse_json(member(B + "/ACTUAL_NATIVE_CLAIM.json"))["task"]
            ck("native.frozen_issuance_preserved", claim == {"taskId":"p196-r64-fourteen-three-zero-cut-native-54-2-2", "agentNumber":64, "owner":"bowen", "fence":1, "expiresAt":1798325465606, "status":"active", "resultEventId":None, "updatedAt":1798324565606} and control["approved_frozen_task"] == claim)

            gitrows_body = local_bytes(args.rows)
            gitrows = parse_json(gitrows_body)
            ck("git.exact2522_actual_frozen_rows", len(gitrows) == 2522 and sha(gitrows_body) == "876b997dba8a0fa2b0eef2ea4e45b9077b30ca996370530c3c7ad8a1a686e195" and tree_identity(gitrows) == "023e125ef4d4ceb04730c42b0126d99236a3ee32")
            active_rows = [{**row, **fingerprint(pb if row["path"] == "gate_pins.json" else cb)} if row["path"] in ("gate_pins.json", "INDEPENDENT_CONTROL_REVIEW.json") else dict(row) for row in gitrows]
            ck("git.exact_active_packet_tree", tree_identity(active_rows) == finalization["packet"])
            rowmap = {r["path"]:r for r in active_rows}
            omitted_paths = {n for n in pins["files"] if n.endswith(".olean")}
            omissions = export["omitted_regular_files"]
            ck("bootstrap.four_explicit_historical_omissions", len(omitted_paths) == len(omissions) == 4 and {r["path"] for r in omissions} == {B + "/" + n for n in omitted_paths} and all(r["reason"] == "not_the_new_object" for r in omissions))
            ck("bootstrap.exact2521_pin_map", len(pins["files"]) == 2521 and set(pins["files"]) == set(rowmap) - {"gate_pins.json"})
            for name, wanted in pins["files"].items():
                ck("pins.current_row_binding." + name, rowmap[name]["sha256"] == wanted)
                path = B + "/" + name
                if name in omitted_paths:
                    ck("pins.exact_historical_omission." + name, path not in ns and rowmap[name]["mode"] == "100644")
                else:
                    ck("pins.complete_original_body." + name, path in indexed and all(indexed[path][k] == rowmap[name][k] for k in ("bytes", "sha256", "git_blob_sha1")) and indexed[path]["permission_mode"] == int(rowmap[name]["mode"][-3:], 8))
            bootstrap_names = {n for n in names if n.startswith(B + "/")}
            ck("bootstrap.exact2518_exported_set", bootstrap_names == {B + "/" + n for n in rowmap if n not in omitted_paths} and len(bootstrap_names) == 2518)
            baseline = parse_json(member(B + "/BASELINE51_PRESERVATION.json"))
            ck("baseline.exact2392_authority", baseline["baseline_commit"] == "cfda06fa3779c6067bacbcefa00816abbfbdb824" and baseline["baseline_packet_tree"] == "08972354fc6233d505e7478869e0ecee3512d046" and len(baseline["files"]) == 2392)
            for row in baseline["files"]:
                current = rowmap[row["current_path"]]
                ck("baseline.whole_preserved_row." + row["original_path"], all(current[k] == row[k] for k in ("mode", "bytes", "sha256", "git_blob_sha1")))
            ck("baseline.omissions_explicitly_retained", omitted_paths <= {r["current_path"] for r in baseline["files"]} and baseline["historical_export_omissions_retained"] is True)

            manifest_body = member(B + "/accepted_imports.json")
            manifest = parse_json(manifest_body)
            old_manifest_body = member(B + "/original51/accepted_imports.json")
            old_manifest = parse_json(old_manifest_body)
            run_body = member(W + "/evidence/run.json")
            run = parse_json(run_body)
            ck("run.exact_original_success", run["schema"] == "p196-r64-fourteen-three-zero-cut-native-v1-receipt" and run["source_commit"] == HEAD and run["status"] == "passed" and run["pins_sha256"] == sha(pb))
            ck("run.exact_two_targets_six_stages", run["scope"] == SCOPE and len(run["targets"]) == 2 and len(run["stages"]) == run["native_processes_started"] == run["native_launch_attempts"] == 6)
            ck("run.no_accepted_proof_or_canonical_execution", all(run[k] == 0 for k in ("old_source_compilations", "old_replays", "canonical_key_updates", "version_probes")) and run["canonical_activation"] is False)
            ck("accepted54.exact_complete_manifest", manifest_body == local_bytes(P / "accepted_imports.json") and sha(manifest_body) == pins["closure"]["sha256"] == "e09561073bf4f99845a39dac687cf22079c81e4c07b0a1616ef1fd84308c874a" and pins["closure"] == {"file":"accepted_imports.json", "sha256":sha(manifest_body), "expected_import_count":54})
            ck("accepted54.original51_unchanged", sha(old_manifest_body) == "3f8b654db62e10396109d913249bd821d59b7ec500d7bcb1b99ca012476861a3" and len(old_manifest["imports"]) == 51 and manifest["imports"][:51] == old_manifest["imports"] and len(manifest["imports"]) == 54)
            added_names = [MODULE_PREFIX + x for x in ("OuterElevenTenEightSeventeenFourteenFourthColumn", "OuterElevenTenEightSeventeenFourteenFourthColumnPruning", "OuterElevenTenEightSeventeenFourteenFifthColumnSupport")]
            ck("accepted54.only_genuine_three_added", [r["module"] for r in manifest["imports"][51:]] == added_names)
            admitted = member(B + "/admitted_three/ROOT_NATIVE_ACCEPTANCE.json")
            ck("accepted54.genuine_admission_body", pin_ok(admitted, [94096, "a76e9fd4eae66995badc2e44fc30368d69cac6b597141600fa6ecf9188e020d8"]) and pins["accepted54_root_acceptance_commit"] == "f2127f41d18ac88a128ac2e1d67f8c4a5ad375d3")
            snapshot = {r["module"].replace(".", "/") + ".olean":r["object"]["sha256"] for r in manifest["imports"]}
            ck("accepted54.exact_original_snapshot", len(snapshot) == run["accepted_import_count"] == 54 and run["accepted_import_snapshot"] == snapshot)
            ck("accepted54.exact_original_links", len(run["accepted_import_links"]) == 54 and {k:v["object_sha256"] for k,v in run["accepted_import_links"].items()} == snapshot and all(v["target"] == PREFIX + W + "-imports/" + k for k,v in run["accepted_import_links"].items()))
            ck("accepted54.historical_authority_exact", run["original_acceptance_authority"] == manifest["authority"])
            count_fields = {"original35_count":35, "accepted91_count":3, "accepted_prior_ten_count":2, "accepted_boundary_count":1, "accepted_eight_count":1, "accepted_eight17_count":1, "accepted_eleventh33_count":1, "accepted_twenty_count":1, "accepted_nineteen_count":1, "accepted_qfour_count":1, "accepted_qonetwo_count":1, "accepted_twelve_count":1, "accepted_fourteen_count":1, "accepted_third_column_count":1, "accepted_fourth_column_count":1, "accepted_fourth_pruning_count":1, "accepted_fifth_column_count":1}
            ck("accepted54.all_original_cohort_counts", sum(count_fields.values()) == 54 and all(run[k] == v for k,v in count_fields.items()))
            omission_joins = []
            for path in sorted(omitted_paths):
                row = rowmap[path]
                matched = [r for r in manifest["imports"] if r["object"]["bytes"] == row["bytes"] and r["object"]["sha256"] == row["sha256"]]
                ck("omission.exact_accepted_provider." + path, len(matched) == 1 and B + "/" + path not in ns)
                omission_joins.append({"current_historical_path":path, "immutable_row":row, "matching_current_accepted_records":matched, "archived_body_absent_as_declared":B + "/" + path not in ns})
            graph = parse_json(member(B + "/EXACT_SOURCE_CLOSURE.json"))
            expected_graph = {r["module"]:r["imports"] for r in manifest["imports"]}
            expected_graph.update({r["module"]:r["source_imports"] for r in pins["targets"]})
            ck("closure.exact56_93_5", graph["graph"] == run["source_graph"] == expected_graph and len(expected_graph) == graph["total_nodes"] == 56 and graph["project_edges"] == 93 and graph["standard_edges"] == 5 and graph["accepted_inputs"] == 54 and graph["new_modules"] == 2)
            ck("closure.foundation_only_generic", expected_graph[TARGETS[0]["module"]] == ["P196.Foundations.LychrelDigitSums"] and expected_graph[TARGETS[1]["module"]] == [added_names[-1], TARGETS[0]["module"]])
            ck("closure.original_graph_edge_counts", sum(d in expected_graph for ds in expected_graph.values() for d in ds) == 93 and sum(d not in expected_graph for ds in expected_graph.values() for d in ds) == 5)

            intake_body = member(W + "/evidence/imports/intake.json")
            intake = parse_json(intake_body)
            ck("intake.whole_original_scope", sha(intake_body) == run["intake_sha256"] and intake["status"] == "passed" and intake["manifest_sha256"] == sha(manifest_body) and len(intake["modules"]) == 54 and intake["records"] == intake["context_conflicts"] == [] and intake["native_commands_run"] == 0 and intake["object_snapshot"] == snapshot)
            ck("intake.full54_saved_receipts_60_download_records", len(intake["receipts"]) == 54 and len(intake["downloads"]) == 60)
            for row, observed in zip(manifest["imports"], intake["modules"]):
                mod = row["module"]
                path = mod.replace(".", "/")
                src_member = W + "/evidence/imports/" + path + ".lean"
                ck("intake.original_source." + mod, observed["module"] == mod and observed["imports"] == row["imports"] and observed["source_path"] == PREFIX + src_member and observed["source_bytes"] == indexed[src_member]["bytes"] == row["source"]["bytes"] and observed["source_sha256"] == indexed[src_member]["sha256"] == row["source"]["sha256"])
                ck("intake.exact_provider_acceptance_record." + mod, observed["object_path"] == PREFIX + W + "-imports/" + path + ".olean" and observed["object_bytes"] == row["object"]["bytes"] and observed["object_sha256"] == row["object"]["sha256"] and observed["source_provider"] == row["source"] and observed["object_provider"] == row["object"] and observed["original_acceptance"] == row["original_acceptance"])
            for i, receipt in enumerate(intake["receipts"]):
                provider = manifest
                for key in receipt["manifest_pointer"].strip("/").split("/"):
                    key = key.replace("~1", "/").replace("~0", "~")
                    provider = provider[int(key)] if isinstance(provider, list) else provider[key]
                path = receipt["path"].removeprefix(PREFIX)
                ck("intake.saved_original_receipt." + str(i), provider == receipt["provider"] and indexed[path]["bytes"] == receipt["bytes"] == provider["bytes"] and indexed[path]["sha256"] == receipt["sha256"] == provider["sha256"])
            for i, download in enumerate(intake["downloads"]):
                ck("intake.original_transport_record." + str(i), download["bytes"] == download["provider"]["bytes"] and download["sha256"] == download["provider"]["sha256"])

            ck("runtime.exact_frozen_runtime_provider", run["runtime"] == pins["runtime"] and run["runtime"]["compiler_sha256"] == "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023" and run["runtime"]["checker_binary_sha256"] == "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9" and indexed[B + "/runtime_manifest.json"]["sha256"] == RUNTIME_HASH)
            ck("runtime.full_export_manifest_equality", member(B + "/runtime_manifest.json") == member("runtime-evidence/runtime_manifest.json"))
            ck("runtime.historical_unknowns_unchanged", run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None and run["original_unknown_runtime_fields_preserved"] is True)
            ck("runtime.only_current_project_lean_root", run["lean_path"] == PREFIX + W + "/objects" and run["project_lean_roots"] == [run["lean_path"]])
            runtime_check("runtime.before_native", run["runtime_inventory_before_native"])
            runtime_prefix = "r64-fourteen-three-zero-cut-runtime"
            hydration = parse_json(member(runtime_prefix + "-hydration.log"))
            hydration_json = parse_json(member(runtime_prefix + "-hydration.json"))
            ck("runtime.complete_hydration_receipts_equal", hydration == hydration_json)
            ck("runtime.original_restore_no_native", hydration["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH" and hydration["records_verified"] == 5145 and hydration["regular_files_verified"] == 4672 and hydration["manifest_sha256"] == RUNTIME_HASH and all(hydration[k] == 0 for k in ("native_processes_launched", "p196_compilations", "p196_replays", "proof_acceptance_credit", "runtime_builds")))
            outcomes = parse_json(member("runtime-evidence/job_outcomes.json"))
            ck("runtime.historical_catalogue_failure_preserved", outcomes == hydration["source_workflow_outcomes"] and outcomes["outcomes"]["CATALOG_OUTCOME"] == "failure" and hydration["source_workflow_catalogue_failure_preserved"] is True)
            receipt_raw = member("runtime-evidence/export_receipt.json")
            receipt = parse_json(receipt_raw)
            ck("runtime.original_export_identity", sha(receipt_raw) == hydration["export_receipt_sha256"] and receipt["status"] == "PASS_TOOL_EXPORT" and receipt["manifest_sha256"] == RUNTIME_HASH and receipt["file_records"] == 5145 and receipt["regular_files"] == 4672 and receipt["lean_sha256"] == run["runtime"]["compiler_sha256"] and receipt["checker_sha256"] == run["runtime"]["checker_binary_sha256"] and receipt["bundle_sha256"] == hydration["bundle_sha256"] and receipt["p196_compilations"] == receipt["p196_replays"] == receipt["proof_acceptance_credit"] == 0)
            status = parse_json(member(runtime_prefix + "-bootstrap-status.json"))
            ck("runtime.original_bootstrap_success", status["status"] == "passed" and status["parent_exit"] == status["download_exit"] == status["hydration_exit"] == status["native_processes_started"] == 0)
            for name, desc in status["files"].items():
                if name.endswith("-original.zip"):
                    ck("runtime.archive_provider_identity", name == runtime_prefix + "-original.zip" and desc == {"bytes":563141676, "sha256":run["runtime"]["provider"]["archive_sha256"]} and name not in ns)
                else:
                    ck("runtime.original_bootstrap_log." + name, indexed[name]["bytes"] == desc["bytes"] and indexed[name]["sha256"] == desc["sha256"])
            bootstrap_log = parse_json(member(B + ".log"))
            ck("bootstrap.original_preflight_zero_native", bootstrap_log == {"status":"preflight_passed", "scope":SCOPE, "native_processes_started":0})
            controller_rows = [parse_json(line.encode()) for line in member(W + "-controller.log").decode().splitlines() if line.strip()]
            ck("controller.original_six_log_records_exact", controller_rows == run["stages"])

            endpoints = parse_json(member(B + "/ENDPOINTS.json"))["endpoints"]
            ck("targets.exact_dependency_order", len(endpoints) == len(pins["targets"]) == 2 and [x["module"] for x in pins["targets"]] == [x["module"] for x in run["targets"]] == [x["module"] for x in TARGETS])
            cumulative = {}
            for target_index, wanted in enumerate(TARGETS):
                target = pins["targets"][target_index]
                actual = run["targets"][target_index]
                endpoint = endpoints[target_index]
                module, theorem = wanted["module"], wanted["endpoint"]
                label = target["label"]
                stem, module_path = module.split(".")[-1], module.replace(".", "/")
                source_name = W + "/lean/" + module_path + ".lean"
                audit_name = W + "/lean/Audits/" + stem + ".lean"
                object_name = W + "/objects/" + module_path + ".olean"
                src, aud, obj = (member(n) for n in (source_name, audit_name, object_name))
                ck(label + ".exact_module_endpoint", target["module"] == actual["module"] == endpoint["module"] == module and target["endpoints"] == [theorem] and endpoint["endpoint"] == theorem and actual["status"] == "passed")
                ck(label + ".exact_source", pin_ok(src, wanted["source"]) and src == member(B + "/" + target["source_file"]) and len(src) == target["source_bytes"] and sha(src) == target["source_sha256"] == actual["source_sha256"] == endpoint["source_sha256"])
                ck(label + ".exact_full_audit", pin_ok(aud, wanted["audit"]) and aud == member(B + "/" + target["audit_file"]) and len(aud) == target["audit_bytes"] and sha(aud) == target["audit_sha256"] == actual["audit_sha256"] == endpoint["audit_sha256"])
                ck(label + ".exact_original_object_mode", pin_ok(obj, wanted["object"]) and sha(obj) == actual["object_sha256"] and indexed[object_name]["full_posix_mode"] == 33188 and indexed[object_name]["permission_mode"] == 420)
                source_text, audit_text = src.decode(), aud.decode()
                declaration = "theorem " + theorem.split(".")[-1]
                type_start = source_text.index(declaration) + len(declaration)
                source_type = source_text[type_start:source_text.index(" :=", type_start)]
                audit_start = re.search(r"^example\b", audit_text, re.M).end()
                audit_type = audit_text[audit_start:audit_text.index(" :=", audit_start)]
                ck(label + ".complete_unmodified_public_types", source_type == endpoint["literal_type"] and audit_type == endpoint["audit_literal_type"] and sha(source_type.encode()) == endpoint["literal_type_sha256"] and sha(audit_type.encode()) == endpoint["audit_literal_type_sha256"] and endpoint["full_declaration"] == declaration + source_type and source_type.startswith(endpoint["public_telescope"]) and source_type.startswith("\n") and audit_type.startswith("\n"))
                binder_groups = re.findall(r"\(([A-Za-z][A-Za-z0-9_]*(?:\s+[A-Za-z][A-Za-z0-9_]*)*)\s*:", endpoint["public_telescope"])
                binder_names = [name for group in binder_groups for name in group.split()]
                ck(label + ".distinct_full_original_telescope", binder_names == endpoint["explicit_argument_names"] == wanted["argument_names"] and [endpoint["explicit_arguments"], endpoint["proof_premises"], endpoint["conclusion_implications"]] == wanted["telescope"])
                authority = pins["source_authorities"][module]
                review_raw = member(B + "/" + authority["file"])
                source_review = parse_json(review_raw)
                ck(label + ".genuine_current_source_receipt", pin_ok(review_raw, wanted["source_review"]) and len(review_raw) == authority["bytes"] and sha(review_raw) == authority["sha256"] and git(review_raw) == authority["git_blob_sha1"] and authority["review_commit"] == SOURCE_REVIEW)
                ck(label + ".actual_source_review_schema", source_review["schema"] == 1 and source_review["status"] == "PASS_UNCOMPILED" and source_review["candidate"]["commit"] == authority["candidate_commit"] == "71e55aad60f3b8c26dd03ad7d1184a0469f1d754" and source_review["candidate"]["selected_source_commit"] == authority["selected_source_commit"] == "82c2649cc94a021cc34a76c3a9a6e56c414fdda9" and source_review["module"] == module and source_review["endpoint"] == theorem and source_review["exact_source_scope"] == {"new_modules":1, "endpoints":1})
                ck(label + ".review_complete_types_and_delimiter", source_review["complete_source_type"] == source_review["full_type"] == source_type and source_review["complete_literal_audit_type"] == source_review["full_literal_type"] == audit_type and source_review["public_telescope"]["text"] == endpoint["public_telescope"] + " " and [source_review["original_binders"], source_review["original_premises"], source_review["original_conclusion_implications"]] == wanted["telescope"])
                ck(label + ".review_source_audit_full_identity", all(source_review["source"][k] == fingerprint(src)[k] for k in ("bytes", "sha256", "git_blob_sha1")) and all(source_review["audit"][k] == fingerprint(aud)[k] for k in ("bytes", "sha256", "git_blob_sha1")))
                ck(label + ".original_axioms_null_trace_key", actual["endpoint_axioms"] == {theorem:wanted["axioms"]} and actual["trace_sha256"] is None and actual["canonical_replay_key"] is None)
                ck(label + ".all_three_new_members_original0644", all(indexed[n]["full_posix_mode"] == 33188 for n in (source_name, audit_name, object_name)))
                cumulative[module_path + ".olean"] = sha(obj)
                compiler = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
                checker = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
                flags = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]
                commands = [[compiler, *flags, "-o", run["lean_path"] + "/" + module_path + ".olean", module_path + ".lean"], [checker, module], [compiler, *flags, "Audits/" + stem + ".lean"]]
                stages = run["stages"][3 * target_index:3 * target_index + 3]
                for i, stage in enumerate(stages):
                    stage_name = ["compile", "official_replay", "imported_audit"][i]
                    key = label + "." + stage_name
                    log_name = W + "/evidence/" + stem + "." + stage_name + ".log"
                    log = member(log_name)
                    ck(key + ".exact_recorded_success_command", stage["module"] == module and stage["stage"] == stage_name and stage["status"] == "passed" and stage["returncode"] == 0 and stage["command"] == commands[i] and stage["cwd"] == PREFIX + W + "/lean" and stage["log"] == stem + "." + stage_name + ".log" and stage["seconds"] == wanted["times"][i] and 0 < stage["seconds"] < LIMITS["wall_seconds"])
                    expected_log = ("'" + theorem + "' depends on axioms: [" + ", ".join(wanted["axioms"]) + "]").encode()
                    ck(key + ".complete_original_log", sha(log) == stage["log_sha256"] and indexed[log_name]["full_posix_mode"] == 33188 and (log == b"" if i == 1 else pin_ok(log, wanted["log"]) and b" ".join(log.split()) == expected_log) and b"sorryAx" not in log and b"error:" not in log)
                    post = stage["postcheck"]
                    ck(key + ".all54_unchanged_modes_links", post["status"] == "passed" and post["accepted_import_count"] == post["actual_link_count"] == 54 and post["restored_objects"] == {"status":"passed", "count":54} and post["failures"] == post["mode_failures"] == [])
                    ck(key + ".exact_cumulative_same_objects", post["new_object_hashes"] == cumulative)
                    runtime_check(key + ".runtime", post["runtime"])
                targets.append({"module":module, "endpoint":theorem, "status":"ORIGINAL_COMPILE_REPLAY_FULL_AUDIT_VERIFIED_PENDING_ROOT_ADMISSION", "source":{"member":source_name, **fingerprint(src)}, "audit":{"member":audit_name, **fingerprint(aud)}, "object":{"member":object_name, **fingerprint(obj), "crc32":indexed[object_name]["crc32"], "original_full_posix_mode":33188, "original_permission_mode":420}, "trace_sha256":None, "canonical_replay_key":None, "original_binders":wanted["telescope"][0], "original_premises":wanted["telescope"][1], "conclusion_implications":wanted["telescope"][2], "additional_public_premises":0, "complete_source_type":source_type, "complete_literal_audit_type":audit_type, "public_telescope":endpoint["public_telescope"], "genuine_source_review":authority, "actual_stage_records":stages, "endpoint_axioms":actual["endpoint_axioms"]})
            ck("run.final_postcheck_preserved", run["latest_postcheck"] == run["stages"][-1]["postcheck"])
            object_names = sorted(W + "/objects/" + t["module"].replace(".", "/") + ".olean" for t in TARGETS)
            ck("export.only_two_new_original_objects", sorted(n for n in names if n.endswith(".olean")) == export["allowed_new_objects"] == object_names)
            ck("run.target_identity_and_order_complete", [t["module"] for t in targets] == [t["module"] for t in TARGETS])
            details.update({"complete_member_count":len(names), "expanded_member_bytes":expanded, "export_payload_count":len(export["members"]), "mode_counts":mode_counts, "bootstrap_original_file_count":len(rowmap), "bootstrap_exported_file_count":len(bootstrap_names), "historical_old_binary_omissions":omissions, "omitted_historical_provider_joins":omission_joins, "original51_bootstrap_rows":len(baseline["files"]), "accepted_source_bodies_checked":len(intake["modules"]), "original_receipt_bodies_checked":len(intake["receipts"]), "original_download_metadata_records":len(intake["downloads"]), "export_manifest":{"member":export_name, **fingerprint(export_body)}, "run_receipt":{"member":W + "/evidence/run.json", **fingerprint(run_body)}, "intake_receipt":fingerprint(intake_body), "original_active_pins":fingerprint(pb), "current_genuine_control_review":fingerprint(cb), "current_genuine_control_review_commit":CONTROL_COMMIT, "current_genuine_source_review_commit":SOURCE_REVIEW, "native_unit":{"bytes":len(native), "sha256":sha(native)}, "resource_limits":LIMITS, "frozen_issuance_snapshot":claim, "frozen_candidate_packet_tree":tree_identity(gitrows), "actual_active_packet_tree":tree_identity(active_rows)})
    except Exception as exc:
        ck("verifier.completed_all_required_sections", False, {"exception_type":type(exc).__name__, "message":str(exc), "classification":"DATA verifier/input inspection exception; no native failure inferred"})

    ck("verification.exact_two_complete_targets", len(targets) == 2)
    bad = [r for r in checks if not r["pass"]]
    report = {
        "schema":1,
        "status":"PASS_HELD_ORIGINAL_THREE_ZERO54_DATA_VERIFICATION" if not bad else "FAIL_HELD_ORIGINAL_THREE_ZERO54_DATA_VERIFICATION",
        "P196":"UNDECIDED",
        "original":{"run":52024986989, "job":160857813308, "attempt":1, "head":HEAD, "artifact_id":17941874139, "outer_bytes":38385050, "outer_sha256":"5bf72e87f76272d7add2f3e736b4df8d53a642b74ff3696a8b51fca8767f2f30", "inner_bytes":39265868, "inner_sha256":"803c4cdaac14feae6dd412a09eb220a661e9c0362ade6e1e336240d7125df9ba"},
        "scope":SCOPE, "checks":checks, "check_count":len(checks), "failed_checks":bad, "targets":targets, "details":details,
        "original_acquisition_counters":{"LOG":0, "ART":1, "ART_closed":True, "collector":"Root64", "new_original_calls_by_this_verifier":0},
        "role_disclosure":{"data_verifier":"cap_continuation", "prior_current_control_author":False, "prior_current_control_reviewer":True, "prior_current_pair_source_reviewer":True, "current_control_author":"uniform_gluing", "original_provider_collector":"root", "new_native_admission_by_verifier":False},
        "qualifications":{"complete_saved_outer_and_inner_archives_read":len(inventory)==2644, "old_import_object_roots_not_exported":True, "old_objects_not_rehashed_by_this_verifier":True, "unchanged54_evidence":"Exact original source bytes, complete unchanged provider/acceptance descriptors, restored snapshots/links, full initial and six stage postchecks. The intentionally unexported old object roots are not fresh body reads.", "runtime_evidence":"Whole exact runtime manifest, saved hydration/export records, initial and six stage guards. Runtime binaries are neither reread from CI nor executed by this verifier.", "historical_trace_keys_modes_unknowns_preserved":True, "no_raw_job_log_acquisition":True, "generic_old_combined_review_not_used_as_current_approval":True, "native_acceptance_requires_root_custody_publication":True},
        "execution":{"project_code_loaded":0, "controller":0, "project_helper":0, "AST":0, "Lean":0, "compiler":0, "official_replay":0, "native":0, "model":0, "provider":0, "original_endpoint":0, "ref_mutation":0}}
    report_path = O / "THREE_ZERO54_ORIGINAL_DATA_CHECKS.json"
    report_body = json_bytes(report)
    report_path.write_bytes(report_body)
    bindings = {"schema":1, "original_local_inputs":inputs, "complete_original_zip_member_identities":inventory, "private_transfer_files_read":0}
    binding_body = json_bytes(bindings)
    (O / "ORIGINAL_DATA_BINDINGS.json").write_bytes(binding_body)
    reproduction = {"schema":1, "kind":"standalone_saved_original_DATA_only", "script":{"file":"VERIFY_ORIGINAL_NATIVE.py", **fingerprint(Path(__file__).read_bytes())}, "input_directories":{"original":str(R), "active":str(A), "candidate":str(P)}, "actual_current_git_rows":str(args.rows), "command":["python3", str(Path(__file__).resolve()), "--original", str(R), "--active", str(A), "--candidate", str(P), "--rows", str(args.rows), "--output", str(O)], "report":{"file":report_path.name, **fingerprint(report_body)}, "bindings":{"file":"ORIGINAL_DATA_BINDINGS.json", **fingerprint(binding_body)}, "no_project_or_native_execution":True, "root_retains_custody_and_admission":True}
    (O / "REPRODUCTION.json").write_bytes(json_bytes(reproduction))
    print(json.dumps({"status":report["status"], "checks":len(checks), "failed":bad, "report":fingerprint(report_body), "bindings":fingerprint(binding_body), "targets":[{"module":t["module"], "object":t["object"]} for t in targets]}, ensure_ascii=False))
    return bool(bad)


if __name__ == "__main__":
    raise SystemExit(main())
