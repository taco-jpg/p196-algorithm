#!/usr/bin/env python3
"""Restore only exact externally accepted bytes. No target or import proof is executed."""
import argparse
import hashlib
import importlib.util
import os
from pathlib import Path, PurePosixPath
import stat
import subprocess
import sys
import time
import zipfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
HELPERS = {
    "cohort_common.py": "6f9464dfed9793cdc98772ba259a7de023c6c1ffca90b8a104c1100be5461e1c",
    "process_once.py": "bb3d1755446fa6746c7cc2cb77d74dd8eba68e46b09abf19880face5797145fc",
    "cohort_preflight.py": "b6e68b2a037db1934be772a22e5cd3ddf578d00262a7df13457f2b3ea0dd5f34"
}
for name, expected in HELPERS.items():
    path = HERE / name
    if path.is_symlink() or not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise SystemExit("MATERIALIZER_HELPER_IDENTITY")
sys.path.insert(0, str(HERE))
from cohort_common import (CohortError, need, read, parse, encode, pin, file_pin, compare, at,
                           pointer, imports, save, write_new, copy_new, inventory,
                           MODULE, HEX40, HEX64)
from cohort_preflight import current_context, source_authority_gate, TARGETS
from process_once import ROOT, BASE, TOOLCHAIN, LEAN, CHECKER, WORK

STATE = ROOT / "original196_finite_data_resource_options_external_restore_0003"
EVIDENCE = STATE / "evidence"
REPOSITORY = "taco-jpg/p196-algorithm"
MAX_PAYLOAD = 67108864
MAX_CHECKOUT = 536870912
ARCHIVE_IDS = [17786433755, 17789011542]

def payload_pin(row):
    need(row["kind"] == "git_blob" and row["repository"] == REPOSITORY,
         "CHECKOUT_PAYLOAD_KIND")
    return {"bytes": row["bytes"], "sha256": row["sha256"], "git_blob": row["blob"]}

def needed_checkout(external):
    result = {}
    def add(value):
        need(type(value) is dict and type(value["bytes"]) is int and
             0 <= value["bytes"] <= MAX_PAYLOAD and HEX64.fullmatch(value["sha256"]) and
             HEX40.fullmatch(value["git_blob"]), "BOUNDED_CHECKOUT_DESCRIPTOR")
        p = {k: value[k] for k in ("bytes", "sha256", "git_blob")}
        old = result.get(p["sha256"])
        need(old is None or old == p, "CONFLICTING_CHECKOUT_IDENTITY")
        result[p["sha256"]] = p
    for row in external["modules"]:
        source_pin = payload_pin(row["source_payload"])
        need(source_pin == row["source"], "SOURCE_PAYLOAD_EQUALS_ACCEPTED_SOURCE")
        add(source_pin)
        obj = row["object_payload"]
        need(type(row["object"]) is dict and type(obj) is dict, "MISSING_FULL_OBJECT")
        if obj["kind"] == "git_blob":
            object_pin = payload_pin(obj)
            need(object_pin == row["object"], "OBJECT_PAYLOAD_EQUALS_ACCEPTED_OBJECT")
            add(object_pin)
        elif obj["kind"] == "ordered_git_parts":
            need(obj["whole"] == row["object"] and obj["whole_blob_separately_uploaded"] is False,
                 "ORDERED_OBJECT_WHOLE")
            offset = 0
            for i, part in enumerate(obj["parts"], 1):
                need(part["index"] == i and part["offset"] == offset and
                     0 < part["bytes"] <= 1048576, "ORDERED_INPUT_PART_LAYOUT")
                add(part)
                offset += part["bytes"]
            need(offset == row["object"]["bytes"], "ORDERED_INPUT_TOTAL")
        else:
            need(obj["kind"] == "artifact_member" and obj["artifact_id"] == 17789011542,
                 "ONLY_ACCEPTED_CORE_ARTIFACT_MEMBERS")
    need(0 < len(result) <= 1024 and sum(p["bytes"] for p in result.values()) <= MAX_CHECKOUT,
         "CHECKOUT_TOTAL_BOUND")
    return result

def accepted_rows(package, external):
    need(external["status"] == "BOUND_EXACT_EXTERNAL_ROOT_ACCEPTED_INPUTS" and
         external["pending"] == [] and external["external_count"] == 27 and
         len(external["modules"]) == 27, "EXTERNAL_FULL_GATE")
    seen = set()
    full_rows = 0
    for row in external["modules"]:
        need(MODULE.fullmatch(row["module"]) and row["module"] not in seen and
             row["module"] not in TARGETS, "EXACT_EXTERNAL_MODULE")
        seen.add(row["module"])
        record = parse(read(at(package, row["acceptance_record"]["path"]),
                            row["acceptance_record"]))
        need(row["authority_kind"] == "ROOT_FULL" and
             row["acceptance_selectors"], "ACCEPTANCE_KIND")
        for selector in row["acceptance_selectors"]:
            need(pointer(record, selector["pointer"]) == selector["equals"], "ACCEPTANCE_SELECTOR")
        if row["authority_kind"] == "ROOT_FULL":
            full = row["FULL_acceptance_assertion"]
            need(type(full) is dict and set(full) == {"pointer", "equals"} and
                 ((full["equals"] is True and full["pointer"] in
                   ("/full_kernel_acceptance", "/FULL_evidence_accepted")) or
                  (full["pointer"] == "/status" and full["equals"] ==
                   "FULL_ACCEPTED_CURRENT_SOURCE_OBJECT_COMPILER_KERNEL_AXIOMS") or
                  (full["pointer"] == "/FULL_accepted" and full["equals"] is True and
                   row["module"] == "P196.FoldedDFAMonitor.Original196DepthFourTailObstruction0001" and
                   record.get("schema") ==
                   "p196.root.original196_depth_four_tail_obstruction0001.first_compile0002.actual_FULL_adoption.v1" and
                   record.get("status") == "ROOT_FULL_ACCEPTED" and
                   record.get("Root_FULL_accepted") is True and
                   record.get("source") == row["source"] and
                   record.get("object") == row["object"])),
                 "GENUINE_ROOT_FULL_DISCRIMINANT")
            need(pointer(record, full["pointer"]) == full["equals"], "GENUINE_ROOT_FULL_REQUIRED")
        full_rows += 1
        for role in ("source", "object"):
            expected, selectors = row[role], row[role + "_binding"]
            need(type(expected) is dict and type(selectors) is dict and
                 pointer(record, selectors["bytes_pointer"]) == expected["bytes"] and
                 pointer(record, selectors["sha256_pointer"]) == expected["sha256"],
                 "ACCEPTED_SOURCE_OBJECT_PAIR")
    need(full_rows == 27, "EXACT_27_FULL_AUTHORITIES")

class Materializer:
    def __init__(self, package, dispatch_path, dispatch_sha):
        self.started = time.monotonic()
        self.deadline = self.started + 480
        self.owned = False
        self.sequence = 0
        self.archive_attempts = []
        self.runtime_attempts = 0
        self.package = Path(package).resolve(strict=True)
        path = Path(dispatch_path).absolute()
        need(path == self.package / "activation/dispatch.json" and HEX64.fullmatch(dispatch_sha),
             "MATERIALIZER_DISPATCH_PATH")
        observed = file_pin(path)
        need(observed["sha256"] == dispatch_sha, "MATERIALIZER_DISPATCH_HASH")
        raw = read(path, observed)
        self.d, peer, root, reservation = current_context(
            self.package, raw, {"admission_only": True})
        index = parse(read(self.package / "control_index.json", self.d["control_index"]))
        need(index["schema"] == "p196.original196_finite_data_resource_options_compile0003.control_index.v1" and
             index["status"] == "BOUND_EXACT_CURRENT_OPERATIONS", "CURRENT_CONTROL_INDEX")
        entries = {x["path"]: x for x in index["files"]}
        need(len(entries) == len(index["files"]), "UNIQUE_CONTROL_INDEX")
        for name, expected in entries.items():
            read(at(self.package, name), expected)
        def get(name):
            return parse(read(at(self.package, name), entries[name]))
        source_authority_gate(self.package, entries)
        fields = get("review_fields.json")["required_fields"]
        for authority in (peer, root):
            need(authority["all_current_fields_pass"] is True and
                 authority["reviewed_control_index_sha256"] == self.d["control_index"]["sha256"],
                 "REVIEWED_CURRENT_CONTROL_INDEX")
            for key, expected in fields.items():
                need(key in authority and authority[key] == expected, "CURRENT_REVIEW_FIELD")
        need(reservation["control_index"] == self.d["control_index"] and
             reservation["pending_full_dependencies"] == [] and
             reservation["external_restoration"] == {
                "restoration_calls": 1, "artifact_api_allowance": 2,
                "signed_body_allowance": 2, "runtime_restorer_calls": 1,
                "source_compilations": 0, "accepted_import_replays": 0,
                "retry_budget": 0, "maximum_seconds": 480}, "EXACT_RESTORATION_RESERVATION")
        plan = get("cohort_plan.json")
        need(plan["status"] == "BOUND_CURRENT_COHORT_PLAN" and plan["source_only"] is False and
             plan["pending"] == [] and plan["target_count"] == 1 and
             plan["external_count"] == 27, "MATERIALIZER_PLAN")
        self.external, self.runtime = get("external_inputs.json"), get("runtime_binding.json")
        accepted_rows(self.package, self.external)
        self.contract = get("external_restoration_contract.json")
        need(self.contract["status"] == "BOUND_EXACT_RESTORATION_CONTRACT" and
             self.contract["requirements_sha256"] == entries["external_inputs.json"]["sha256"] and
             self.contract["runtime_binding_sha256"] == entries["runtime_binding.json"]["sha256"] and
             self.contract["subject_calls"] == 0 and self.contract["retry_budget"] == 0 and
             self.contract["receipt_path"] == str(STATE / "restored_inputs.json") and
             self.contract["maximum_seconds"] == 480, "EXACT_RESTORATION_CONTRACT")
        self.entries = entries
        self.checkout = needed_checkout(self.external)
        bundle = get("checkout_payload_index.json")
        actual = {x["sha256"]: {k: x[k] for k in ("bytes", "sha256", "git_blob")}
                  for x in bundle["entries"]}
        need(bundle["schema"] == "p196.original196_finite_data_resource_options_compile0003.checkout_payload_index.v1" and
             bundle["pending"] == [] and len(actual) == len(bundle["entries"]) and
             actual == self.checkout and bundle["entry_count"] == len(actual) and
             bundle["total_payload_bytes"] == sum(x["bytes"] for x in actual.values()),
             "EXACT_CHECKOUT_BUNDLE")
        for sha, expected in self.checkout.items():
            compare(file_pin(at(self.package, "checkout_payloads/" + sha)), expected)
        need(self.runtime["status"] == "BOUND_EXACT_ACCEPTED_RUNTIME_INPUTS" and
             self.runtime["accepted_runtime"]["restorer_sha256"] ==
             entries["helpers/restore_runtime_portable.py"]["sha256"] and
             self.runtime["compiler"]["path"] == str(LEAN) and
             self.runtime["checker"]["path"] == str(CHECKER), "RUNTIME_INPUTS")
        need([x["artifact_id"] for x in self.external["artifacts"]] == ARCHIVE_IDS and
             self.external["artifacts"][0] == self.runtime["runtime_archive"] and
             self.contract["artifact_pins"] == self.external["artifacts"],
             "EXACT_TWO_INPUT_ARCHIVES")
        for p in (STATE, BASE, TOOLCHAIN, CHECKER.parent, WORK):
            need(not p.exists() and not p.is_symlink(), "FRESH_MATERIALIZATION_NO_RESUME")
            for parent in p.parents:
                need(not parent.is_symlink(), "MATERIALIZATION_PARENT_SYMLINK")
        STATE.mkdir(parents=True, exist_ok=False)
        self.owned = True
        EVIDENCE.mkdir()
        (STATE / "artifacts").mkdir()
        (STATE / "content").mkdir()
        write_new(EVIDENCE / "activation_dispatch.json", raw)
        save(EVIDENCE / "restoration_claim.json", {
            "status": "RESTORATION_SCOPE_CLOSED_BEFORE_NETWORK_OR_TOOL_PROBE",
            "candidate": os.environ["GITHUB_SHA"], "run_id": int(os.environ["GITHUB_RUN_ID"]),
            "attempt": 1, "source_parent": self.d["expected_source_parent"],
            "control_index": self.d["control_index"], "restoration_calls": 1,
            "retry_budget": 0, "subject_calls": 0, "accepted_import_compiles": 0,
            "accepted_import_replays": 0, "archive_api_allowance": 2,
            "signed_body_allowance": 2, "runtime_restorer_allowance": 1})
        metadata = subprocess.run(["git", "rev-parse", "HEAD", "HEAD^"],
            cwd=Path(os.environ["GITHUB_WORKSPACE"]),
            env={"PATH": "/usr/bin:/bin", "LANG": "C.UTF-8"},
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=10, check=False)
        write_new(EVIDENCE / "checkout_metadata.stdout", metadata.stdout)
        write_new(EVIDENCE / "checkout_metadata.stderr", metadata.stderr)
        need(metadata.returncode == 0 and metadata.stdout.decode("ascii").splitlines() ==
             [os.environ["GITHUB_SHA"], self.d["expected_source_parent"]], "EXACT_CANDIDATE_PARENT")

    def event(self, name, data):
        self.sequence += 1
        save(EVIDENCE / "events" / ("%03d.json" % self.sequence),
             {"event": name, "elapsed_seconds": time.monotonic() - self.started, **data})

    def remaining(self):
        value = self.deadline - time.monotonic()
        need(value > 0, "RESTORATION_TIME_LIMIT")
        return value

    def checkout_file(self, desc):
        p = payload_pin(desc)
        need(self.checkout.get(p["sha256"]) == p, "FROZEN_CHECKOUT_MEMBERSHIP")
        path = at(self.package, "checkout_payloads/" + p["sha256"])
        compare(file_pin(path), p)
        return path

    def download(self):
        helper = at(self.package, "helpers/download_bootstrap_artifacts.py")
        read(helper, self.entries["helpers/download_bootstrap_artifacts.py"])
        spec = importlib.util.spec_from_file_location("original196_finite_data_resource_options_compile0003_pinned_download", helper)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        token = os.environ.get("GH_TOKEN", "")
        need(token and os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "ARTIFACT_TOKEN")
        for row in self.external["artifacts"]:
            self.remaining()
            need(row["artifact_id"] not in self.archive_attempts, "NO_ARCHIVE_RETRY")
            self.archive_attempts.append(row["artifact_id"])
            self.event("ARCHIVE_ALLOWANCE_CLOSED_BEFORE_REQUEST", {"artifact": row, "attempt": 1})
            result = mod.download(row, STATE / "artifacts", token)
            compare(file_pin(STATE / "artifacts" / row["file_name"]), row)
            self.event("EXACT_ARCHIVE_SAVED", {"artifact": row, "action": result["action"]})

    def restore_runtime(self):
        self.remaining()
        need(self.runtime_attempts == 0, "NO_RUNTIME_RETRY")
        self.runtime_attempts = 1
        artifact = self.external["artifacts"][0]
        helper = at(self.package, "helpers/restore_runtime_portable.py")
        read(helper, self.entries["helpers/restore_runtime_portable.py"])
        destination = STATE / "runtime"
        argv = [sys.executable, "-B", "-E", str(helper), "--artifact",
                str(STATE / "artifacts" / artifact["file_name"]),
                "--artifact-sha256", artifact["sha256"], "--destination", str(destination)]
        self.event("RUNTIME_RESTORER_CLOSED_BEFORE_INVOCATION",
                   {"command": argv, "calls": 1, "project_compiles": 0, "project_replays": 0})
        log = EVIDENCE / "runtime_restoration.log"
        code = None
        with log.open("xb") as stream:
            try:
                result = subprocess.run(argv, stdout=stream, stderr=subprocess.STDOUT,
                    env={"PATH": "/usr/bin:/bin", "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8"},
                    timeout=self.remaining(), check=False)
                code = result.returncode
            finally:
                stream.flush()
                os.fsync(stream.fileno())
                save(EVIDENCE / "runtime_process_receipt.json", {
                    "returncode": code, "unknown_or_interrupted": code is None,
                    "raw_output": file_pin(log), "calls": 1, "retry_budget": 0})
        need(code == 0, "RUNTIME_RESTORATION_FAILED")
        ready_path = destination / "NATIVE_RUNTIME_READY.json"
        ready_raw = read(ready_path, file_pin(ready_path))
        write_new(EVIDENCE / "NATIVE_RUNTIME_READY.json", ready_raw)
        ready = parse(ready_raw)
        expected = self.runtime["accepted_runtime"]
        need(ready["status"] == "READY_PINNED_TOOLS_ONLY" and
             ready["manifest_sha256"] == expected["manifest_sha256"] and
             ready["bundle_sha256"] == expected["bundle_sha256"] and
             ready["lean_sha256"] == expected["compiler_sha256"] and
             ready["checker_sha256"] == expected["checker_sha256"] and
             ready["p196_compilations"] == ready["p196_replays"] == 0,
             "EXACT_ACCEPTED_RUNTIME_RECEIPT")
        manifest_path = destination / "export_evidence/runtime_manifest.json"
        manifest_pin = file_pin(manifest_path)
        need(manifest_pin["sha256"] == expected["manifest_sha256"], "RUNTIME_MANIFEST_SHA")
        manifest_raw = read(manifest_path, manifest_pin)
        write_new(EVIDENCE / "runtime_manifest.json", manifest_raw)
        manifest = parse(manifest_raw)
        TOOLCHAIN.mkdir(parents=True, exist_ok=False)
        links = []
        for row in manifest["files"]:
            parts = PurePosixPath(row["path"]).parts
            if parts[:2] != ("runtime", "toolchain"):
                continue
            need(".." not in parts and len(parts) >= 2, "RUNTIME_RELATIVE_PATH")
            target = TOOLCHAIN.joinpath(*parts[2:])
            source = destination / row["path"]
            if row["type"] == "directory":
                target.mkdir(parents=True, exist_ok=True)
            elif row["type"] == "file":
                compare(file_pin(source), row)
                target.parent.mkdir(parents=True, exist_ok=True)
                os.link(source, target, follow_symlinks=False)
                compare(file_pin(target), row)
            else:
                need(row["type"] == "symlink" and not Path(row["target"]).is_absolute(),
                     "RUNTIME_LINK_KIND")
                links.append((target, row["target"]))
        for target, link in links:
            target.parent.mkdir(parents=True, exist_ok=True)
            target.symlink_to(link)
        for target, link in links:
            need(target.resolve(strict=True).is_relative_to(TOOLCHAIN), "RUNTIME_LINK_SCOPE")
        CHECKER.parent.mkdir(parents=True, exist_ok=False)
        checker_source = Path(ready["checker"])
        need(checker_source.is_relative_to(destination), "RUNTIME_CHECKER_SOURCE_SCOPE")
        compare(file_pin(checker_source), self.runtime["checker"])
        os.link(checker_source, CHECKER, follow_symlinks=False)
        compare(file_pin(LEAN), self.runtime["compiler"])
        compare(file_pin(CHECKER), self.runtime["checker"])
        save(EVIDENCE / "runtime_layout_receipt.json", {
            "status": "EXACT_ACCEPTED_RUNTIME_CANONICAL_HARDLINKS",
            "manifest": manifest_pin, "compiler": file_pin(LEAN),
            "checker": file_pin(CHECKER), "runtime_calls": 1,
            "accepted_import_compiles": 0, "accepted_import_replays": 0})

    def archive_members(self):
        row = self.external["artifacts"][1]
        archive = STATE / "artifacts" / row["file_name"]
        compare(file_pin(archive), row)
        z = zipfile.ZipFile(archive)
        names = set()
        for info in z.infolist():
            rel = PurePosixPath(info.filename)
            need(not rel.is_absolute() and ".." not in rel.parts and
                 "\\" not in info.filename and "\0" not in info.filename and
                 rel.as_posix() == info.filename.rstrip("/") and info.filename not in names and
                 not stat.S_ISLNK(info.external_attr >> 16), "EXACT_ARCHIVE_MEMBER_NAMES")
            names.add(info.filename)
        requested = [r["object_payload"] for r in self.external["modules"]
                     if r["object_payload"]["kind"] == "artifact_member"]
        need(len(requested) == 21, "EXACT_21_ACCEPTED_OBJECT_EXTRACTIONS")
        for spec in requested:
            need(spec["artifact_id"] == row["artifact_id"] and
                 spec["artifact_sha256"] == row["sha256"], "CORE_OBJECT_ARCHIVE_BINDING")
            candidates = [x for x in z.infolist()
                          if not x.is_dir() and PurePosixPath(x.filename).name == spec["manifest_name"]]
            matches = []
            for info in candidates:
                need(info.file_size <= 33554432, "IMPORT_MANIFEST_BYTE_CAP")
                raw = z.read(info)
                if hashlib.sha256(raw).hexdigest() == spec["manifest_sha256"]:
                    matches.append(info.filename)
            need(len(matches) == 1, "UNIQUE_EXACT_IMPORT_MANIFEST")
            relative = PurePosixPath(spec["member_relative_to_manifest"])
            need(not relative.is_absolute() and ".." not in relative.parts and
                 "\\" not in spec["member_relative_to_manifest"] and
                 relative.as_posix() == spec["member_relative_to_manifest"], "CORE_MEMBER_RELATIVE")
            member = str(PurePosixPath(matches[0]).parent / relative)
            info = z.getinfo(member)
            need(not info.is_dir() and info.file_size == spec["bytes"], "CORE_MEMBER_SIZE")
            path = STATE / "content" / (spec["sha256"] + ".raw")
            if path.exists():
                compare(file_pin(path), spec)
                continue
            with z.open(info) as src, path.open("xb") as dst:
                count = 0
                while True:
                    block = src.read(1048576)
                    if not block:
                        break
                    count += len(block)
                    need(count <= spec["bytes"], "CORE_MEMBER_SIZE_OVERFLOW")
                    dst.write(block)
                dst.flush()
                os.fsync(dst.fileno())
            compare(file_pin(path), spec)
        z.close()

    def object_file(self, row):
        desc = row["object_payload"]
        expected = row["object"]
        if desc["kind"] == "git_blob":
            return self.checkout_file(desc)
        if desc["kind"] == "artifact_member":
            path = STATE / "content" / (expected["sha256"] + ".raw")
            compare(file_pin(path), expected)
            return path
        need(desc["kind"] == "ordered_git_parts", "OBJECT_PAYLOAD_KIND")
        path = STATE / "content" / (expected["sha256"] + ".raw")
        need(not path.exists() and not path.is_symlink(), "FRESH_ORDERED_OBJECT_JOIN")
        with path.open("xb") as out:
            total = 0
            for part in desc["parts"]:
                current = {k: part[k] for k in ("bytes", "sha256", "git_blob")}
                source = at(self.package, "checkout_payloads/" + part["sha256"])
                compare(file_pin(source), current)
                with source.open("rb") as stream:
                    count = 0
                    while True:
                        block = stream.read(1048576)
                        if not block:
                            break
                        count += len(block)
                        need(count <= part["bytes"], "JOIN_PART_BYTE_OVERFLOW")
                        out.write(block)
                need(count == part["bytes"], "JOIN_PART_BYTE_UNDERFLOW")
                compare(file_pin(source), current)
                total += count
            out.flush()
            os.fsync(out.fileno())
        need(total == expected["bytes"] <= MAX_PAYLOAD, "JOIN_WHOLE_BYTE_BOUND")
        compare(file_pin(path), expected)
        self.event("ORDERED_OBJECT_LOCAL_BYTES_VERIFIED",
                   {"module": row["module"], "whole": expected, "parts": desc["parts"],
                    "whole_git_blob_created": False, "proof_replayed": False})
        return path

    def run(self):
        self.download()
        self.restore_runtime()
        self.archive_members()
        BASE.mkdir(parents=True, exist_ok=False)
        pairs = []
        for row in self.external["modules"]:
            self.remaining()
            module = row["module"]
            source = self.checkout_file(row["source_payload"])
            raw = read(source, row["source"])
            need([x for x in imports(raw) if x.startswith("P196.")] ==
                 row["declared_direct_imports"], "EXTERNAL_IMPORT_HEADER")
            src = at(BASE, module.replace(".", "/") + ".lean")
            obj = at(BASE, module.replace(".", "/") + ".olean")
            copy_new(source, src, row["source"], MAX_PAYLOAD)
            copy_new(self.object_file(row), obj, row["object"], MAX_PAYLOAD)
            pairs.append({"module": module, "source": row["source"], "object": row["object"]})
        receipt = {
            "schema": "p196.original196_finite_data_resource_options_compile0003.external_restoration_receipt.v1",
            "status": "EXACT_EXTERNAL_INPUTS_AND_RUNTIME_RESTORED",
            "candidate": os.environ["GITHUB_SHA"], "run_id": int(os.environ["GITHUB_RUN_ID"]),
            "attempt": 1, "source_parent": self.d["expected_source_parent"],
            "requirements_sha256": self.entries["external_inputs.json"]["sha256"],
            "runtime_binding_sha256": self.entries["runtime_binding.json"]["sha256"],
            "contract_sha256": self.entries["external_restoration_contract.json"]["sha256"],
            "checkout_payload_index_sha256": self.entries["checkout_payload_index.json"]["sha256"],
            "external_modules": 27, "modules": pairs, "restoration_calls": 1,
            "runtime_restorer_calls": self.runtime_attempts,
            "artifact_api_attempts": len(self.archive_attempts),
            "signed_body_calls_observed": None, "signed_body_allowance": 2,
            "subject_calls": 0, "accepted_import_compiles": 0, "accepted_import_replays": 0,
            "retry_budget": 0, "whole_git_object_custody_not_created_by_local_join": True,
            "elapsed_seconds": time.monotonic() - self.started}
        self.remaining()
        save(STATE / "restored_inputs.json", receipt)
        save(EVIDENCE / "restored_inputs.json", receipt)
        save(EVIDENCE / "complete_restoration_evidence.json", {
            "status": "RESTORATION_EVIDENCE_CAPTURED", "files": inventory(EVIDENCE),
            "proof_acceptance_inferred": False, "subject_calls": 0})
        return 0

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--package", required=True)
    parser.add_argument("--dispatch", required=True)
    parser.add_argument("--dispatch-sha256", required=True)
    args = parser.parse_args()
    obj = None
    try:
        obj = Materializer.__new__(Materializer)
        obj.__init__(args.package, args.dispatch, args.dispatch_sha256)
        code = obj.run()
    except BaseException as error:
        code = 1
        print(encode({"phase": "external_restoration", "error_class": type(error).__name__,
                      "code": str(error) if isinstance(error, CohortError) else "UNEXPECTED_EXCEPTION"}).decode(), flush=True)
        if obj is not None and getattr(obj, "owned", False):
            try:
                save(EVIDENCE / "restoration_failure.json", {
                    "status": "RESTORATION_FAILED_OR_UNKNOWN_CLOSED_NO_RETRY",
                    "error_class": type(error).__name__,
                    "code": str(error) if isinstance(error, CohortError) else "UNEXPECTED_EXCEPTION",
                    "subject_calls": 0,
                    "accepted_import_compiles": 0, "accepted_import_replays": 0,
                    "artifact_api_attempts": len(obj.archive_attempts),
                    "runtime_restorer_calls": obj.runtime_attempts, "retry_budget": 0})
            except BaseException:
                pass
    print('{"scope":"original196_finite_data_resource_options_compile0003","phase":"external_restoration","exit":' + str(code) + '}')
    raise SystemExit(code)

if __name__ == "__main__":
    main()
