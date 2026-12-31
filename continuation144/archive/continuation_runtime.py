#!/usr/bin/env python3
"""Finite typed continuation adapter for the preserved production wrapper.

Only one pinned stage runs per genuine Root-bound execution. Literal helpers
validate their own predecessor DATA, complete inverses, established owners and
physical trees. This module grants no authority and performs no native proof.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import sys

SCHEMA = "p196.fixed-ledger-continuation.runtime.v1"
FILE_CAP = 201326592
TOTAL_CAP = 805306368
BLOB_CAP = 100663296
STATIC_FILES = 256
STATIC_PARTS = 256
KINDS = {"batch", "suffix", "normalized", "archive"}

def need(ok, code):
    if not ok:
        raise ValueError(code)

def encoded(value):
    return (json.dumps(value, ensure_ascii=True, sort_keys=True,
                       separators=(",", ":"), allow_nan=False) + "\n").encode("ascii")

def equal(a, b):
    return encoded(a) == encoded(b)

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def pin(value, cap=FILE_CAP):
    need(isinstance(value, dict) and set(value) == {"bytes", "sha256", "git_blob"}
         and type(value["bytes"]) is int and 0 <= value["bytes"] <= cap
         and isinstance(value["sha256"], str) and re.fullmatch("[0-9a-f]{64}", value["sha256"])
         and isinstance(value["git_blob"], str) and re.fullmatch("[0-9a-f]{40}", value["git_blob"]),
         "COMPLETE_TYPED_PIN")
    return value

def relative(name):
    need(isinstance(name, str) and 0 < len(name.encode("utf-8")) <= 512
         and all(re.fullmatch("[A-Za-z0-9_.-]+", p) and p not in (".", "..")
                 and p.lower() != ".git" for p in name.split("/")), "SAFE_STAGE_PATH")
    return name

def whole_file(path, expected):
    pin(expected)
    need(path.is_file() and not path.is_symlink() and path.stat().st_size == expected["bytes"],
         "REGULAR_COMPLETE_STAGE_FILE")
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(expected["bytes"]).encode("ascii") + b"\0")
    count = 0
    with path.open("rb") as stream:
        while True:
            block = stream.read(65536)
            if not block:
                break
            count += len(block)
            need(count <= expected["bytes"], "WHOLE_STAGE_FILE_BOUND")
            sha.update(block); git.update(block)
    need({"bytes": count, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()} == expected,
         "WHOLE_STAGE_FILE_IDENTITY")
    return expected

def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module

def stage_schema(stage):
    need(isinstance(stage, dict) and stage.get("name") in KINDS, "FIXED_STAGE_KIND")
    for key in ("program", "selection"):
        row = stage[key]
        need(isinstance(row, dict) and set(row) == {"file", "identity"}, "SELECTED_STAGE_FILE")
        relative(row["file"]); pin(row["identity"], 16777216)
    pin(stage["mechanism_SOURCE"])
    need(stage["output_files"] == sorted(set(stage["output_files"]))
         and len(stage["output_files"]) == 9
         and stage["manifest_output"] in stage["output_files"]
         and stage["report_output"] in stage["output_files"]
         and "terminal.json" in stage["output_files"], "NINE_EXACT_OUTPUTS")
    for name in stage["output_files"]:
        relative(name)
    need(stage["publication_blob_bytes"] == BLOB_CAP
         and stage["registration_rerun"] is False and stage["original_four_M_rerun"] is False
         and stage["native_acceptance"] is None and stage["execution_authority"] is None,
         "UNCHANGED_SCOPE_AND_CAP")
    return stage

def input_control(control, spec):
    stage = stage_schema(spec["stage"])
    need(control.get("stage") == stage["name"]
         and control.get("stage_selection") == stage["selection"]["identity"]
         and control.get("stage_program") == stage["program"]["identity"]
         and control.get("mechanism_SOURCE") == stage["mechanism_SOURCE"],
         "EXACT_FIXED_STAGE_CONTROL")
    for key in ("input_binding", "input_DATA_adoption", "input_producer_SOURCE",
                "input_producer_SOURCE_adoption"):
        pin(control.get(key), 16777216)
    pin(control.get("current_successful_input"))
    contract = control.get("input_execution_contract")
    if stage["name"] == "batch":
        need(contract is None, "BATCH_USES_LITERAL_5BD1_INPUT_CONTRACT")
        need(control["input_producer_SOURCE"] == stage["predecessor_SOURCE"]
             and control["input_producer_SOURCE_adoption"] == stage["predecessor_ROOT_SOURCE"],
             "EXACT_REPAIRED1281_PRODUCER")
    else:
        pin(contract, 16777216)
    need(all(control.get(k) is None for k in
             ("metadata_owner_binding", "metadata_owner_report", "metadata_owner_admission")),
         "NO_REGISTRATION_SUBSTITUTION")
    need(control["authority"].get("input_ledger_DATA") == control["input_DATA_adoption"]
         and control["authority"].get("input_ledger_producer_SOURCE") == control["input_producer_SOURCE"],
         "AUTHORITY_EXACT_TYPED_PREDECESSOR")
    transport = control.get("input_transport")
    need(isinstance(transport, dict) and set(transport) == {"kind", "commit", "tree", "ref", "catalog"}
         and transport["kind"] == "typed-ledger-gzip-Git-custody"
         and all(isinstance(transport[k], str) and re.fullmatch("[0-9a-f]{40}", transport[k])
                 for k in ("commit", "tree"))
         and isinstance(transport["ref"], str)
         and re.fullmatch(r"refs/heads/organization/physical-ledger-data-[0-9a-f]{32,64}", transport["ref"]),
         "TYPED_EXISTING_CUSTODY_TRANSPORT")
    pin(transport["catalog"], 16777216)
    return stage

def delivery_domain(spec):
    rows = spec.get("stage_files")
    need(isinstance(rows, dict) and 0 < len(rows) <= STATIC_FILES, "FINITE_STAGE_FILE_DOMAIN")
    total, parts, calls, wire_bound = 0, 0, 0, 0
    for name, row in rows.items():
        relative(name)
        need(isinstance(row, dict) and set(row) in
             ({"identity", "delivery"}, {"identity", "delivery", "parts"}), "STAGE_FILE_DESCRIPTOR")
        expected = pin(row["identity"], 16777216); total += expected["bytes"]
        need(row["delivery"] in ("bundle", "blob", "parts"), "EXPLICIT_STAGE_DELIVERY")
        if row["delivery"] == "bundle":
            need(row["identity"] == spec["bundle_files"].get(name), "WHOLE_CORE_FILE_ALIAS")
        elif row["delivery"] == "blob":
            calls += 1
            wire_bound += 4 * ((expected["bytes"] + 2) // 3) + 65536
        else:
            selected = row.get("parts")
            need(isinstance(selected, list) and selected, "COMPLETE_ORDERED_PARTS")
            offset = 0
            for number, part in enumerate(selected):
                need(isinstance(part, dict) and set(part) == {"index", "offset", "identity"}
                     and type(part["index"]) is int and part["index"] == number
                     and type(part["offset"]) is int and part["offset"] == offset,
                     "EXACT_PART_ORDER_AND_OFFSET")
                p = pin(part["identity"], 16777216)
                need(p["bytes"] > 0, "NONEMPTY_PART")
                offset += p["bytes"]; parts += 1; calls += 1
                wire_bound += 4 * ((p["bytes"] + 2) // 3) + 65536
            need(offset == expected["bytes"], "WHOLE_PART_LENGTH")
    need(total <= TOTAL_CAP and parts <= STATIC_PARTS
         and calls + 5 <= spec["limits"]["read_requests"]
         and wire_bound + 5 * spec["limits"]["response_bytes"] <= spec["limits"]["total_response_bytes"],
         "STATIC_DELIVERY_WITHIN_EXISTING_BUDGET")
    need(spec["limits"]["publication_blob_bytes"] == BLOB_CAP, "UNCHANGED_PUBLICATION_CAP")
    return {"files": len(rows), "bytes": total, "part_rows": parts,
            "ordinary_Git_calls": calls, "response_upper_bound": wire_bound}

def materialize(root, bundle, spec, fetch_blob):
    need(not root.exists() and not root.is_symlink() and root.parent.is_dir(),
         "FRESH_PRIVATE_STAGE_DIRECTORY")
    summary = delivery_domain(spec)
    root.mkdir(mode=0o700)
    cache = root.parent / (root.name + "-parts")
    need(not cache.exists(), "FRESH_PRIVATE_PART_DIRECTORY")
    cache.mkdir(mode=0o700)
    for number, (name, row) in enumerate(sorted(spec["stage_files"].items())):
        destination = root / relative(name); destination.parent.mkdir(parents=True, exist_ok=True)
        expected = row["identity"]
        if row["delivery"] == "blob":
            fetch_blob(expected, destination)
        elif row["delivery"] == "bundle":
            source = bundle / name; whole_file(source, expected)
            with source.open("rb") as src, destination.open("xb") as dst:
                shutil.copyfileobj(src, dst, 65536); dst.flush(); os.fsync(dst.fileno())
        else:
            with destination.open("xb") as dst:
                count = 0
                for part in row["parts"]:
                    temporary = cache / ("%04d-%04d.part" % (number, part["index"]))
                    fetch_blob(part["identity"], temporary)
                    whole_file(temporary, part["identity"])
                    with temporary.open("rb") as src:
                        while True:
                            block = src.read(65536)
                            if not block:
                                break
                            count += len(block)
                            need(count <= expected["bytes"], "RECONSTRUCTION_BOUND")
                            dst.write(block)
                    temporary.unlink()
                dst.flush(); os.fsync(dst.fileno())
            need(count == expected["bytes"], "COMPLETE_RECONSTRUCTED_LENGTH")
        destination.chmod(0o644)
        whole_file(destination, expected)
    check_files(root, spec)
    return summary

def check_files(root, spec):
    rows = spec["stage_files"]
    observed = {}
    for path in root.rglob("*"):
        need(not path.is_symlink(), "NO_STAGE_SYMLINK")
        if path.is_dir():
            continue
        name = str(path.relative_to(root)); relative(name)
        need(name in rows, "NO_UNDECLARED_STAGE_FILE")
        observed[name] = whole_file(path, rows[name]["identity"])
    need(set(observed) == set(rows), "COMPLETE_STAGE_FILES_RETAINED")
    return observed

def command(stage, mode, root, repo, inputs, out, data=None):
    need(mode in ("restore", "compose"), "EXACT_TYPED_OPERATION")
    cmd = [str(Path(sys.executable).resolve(strict=True)), "-I", "-B",
           str(root / stage["program"]["file"]), "--mode", mode,
           "--inputs", str(root), "--repo", str(repo), "--selection",
           str(root / stage["selection"]["file"]), "--binding", str(inputs / "input-binding.json"),
           "--binding-sha256", stage["bound_input_SHA256"],
           "--input-adoption", str(inputs / "Root-input-DATA.json"), "--out", str(out)]
    if stage["name"] == "batch":
        cmd += ["--selection-sha256", stage["selection"]["identity"]["sha256"]]
    else:
        cmd += ["--producer-adoption", str(inputs / "Root-producer-SOURCE.json"),
                "--execution-contract", str(inputs / "producer-execution-contract.json")]
    if mode == "compose":
        need(data is not None, "RESTORED_TYPED_EXPORT_REQUIRED")
        cmd += ["--data", str(data)]
    else:
        need(data is None, "NO_COMPOSE_INPUT_IN_RESTORE")
    return cmd

def suite_result(row, result):
    need(isinstance(result, dict) and result.get("schema") == row["report_schema"],
         "EXACT_ORIGINAL_SUITE_SCHEMA")
    if row["name"] == "wrapper":
        need(result.get("suite") == "wrapper" and result.get("complete") is True
             and result.get("successful") is True and type(result.get("count")) is int
             and result["count"] == row["count"], "ACTUAL_COMPLETE_WRAPPER_CASES")
        names = [name.rsplit(".", 1)[-1] for name in result.get("methods", [])]
        zero = ("failures", "errors", "skips")
    else:
        need(type(result.get("cases")) is int and type(result.get("ran")) is int
             and result["cases"] == result["ran"] == row["count"], "ACTUAL_COMPLETE_LITERAL_CASES")
        names = result.get("fixture_names"); zero = ("failures", "errors", "skipped")
        if row["name"] == "delivery":
            need(result.get("successful") is True and result.get("production_DATA") is None
                 and type(result.get("network_requests")) is int and result["network_requests"] == 0,
                 "DELIVERY_CASES_ARE_OWNED_ONLY")
        else:
            need(result.get("status") == "PASS" and result.get("synthetic_DATA_is_not_genuine_admission") is True
                 and type(result.get("original_requests")) is int and result["original_requests"] == 0,
                 "LITERAL_CASE_QUALIFICATIONS")
    need(isinstance(names, list) and len(names) == len(set(names)) == row["count"]
         and sorted(names) == sorted(row["methods"])
         and all(type(result.get(k)) is int and result[k] == 0 for k in zero)
         and type(result.get("native_commands")) is int and result["native_commands"] == 0,
         "ALL_EXACT_CASE_NAMES_NO_SKIP_OR_NATIVE")
    return True

def outputs(stage, root, report, terminal):
    need(terminal.get("schema") == stage["schema"] + ".terminal"
         and terminal.get("status") == "SUCCESS"
         and terminal.get("genuine_input_authenticated") is True
         and terminal.get("repository_mutated") is False
         and terminal.get("git_objects_created") is False
         and terminal.get("refs_changed") is False
         and type(terminal.get("native_commands")) is int and terminal["native_commands"] == 0,
         "COMPLETE_LITERAL_HELPER_TERMINAL")
    declared = terminal.get("outputs")
    need(isinstance(declared, dict)
         and set(declared) == set(stage["output_files"]) - {"terminal.json"}
         and {p.name for p in root.iterdir()} == set(stage["output_files"]),
         "EXACT_NINE_FILE_OUTPUT_DOMAIN")
    observed = {name: whole_file(root / name, pin(expected)) for name, expected in declared.items()}
    for name, expected in stage["report_requirements"].items():
        need(name in report and equal(report[name], expected), "EXACT_CURRENT_REPORT:" + name)
    need(report.get("helper") == stage["program"]["identity"]
         and report.get("selection") == stage["selection"]["identity"]
         and report.get("source_base") == stage["source_base"]
         and report.get("source_target") == stage["source_target"]
         and report.get("after") == observed[stage["manifest_output"]]
         and observed[stage["manifest_output"]]["bytes"] <= BLOB_CAP,
         "FIXED_STAGE_REPORT_AND_MANIFEST_BOUND")
    need(sum(p["bytes"] for p in observed.values()) <= TOTAL_CAP, "COMPLETE_OUTPUT_BYTE_BUDGET")
    terminal_path = root / "terminal.json"
    need(terminal_path.is_file() and not terminal_path.is_symlink(), "REGULAR_TERMINAL_FILE")
    with terminal_path.open("rb") as stream:
        raw = stream.read(1048577)
    need(len(raw) <= 1048576, "BOUNDED_TERMINAL_FILE")
    observed["terminal.json"] = identity(raw)
    need(sum(p["bytes"] for p in observed.values()) <= TOTAL_CAP, "INCLUDING_TERMINAL_TOTAL_CAP")
    return observed

class Continuation:
    def __init__(self, runtime, generation, spec, limits, state, bundle):
        self.r, self.G, self.spec, self.limits, self.state, self.bundle = runtime, generation, spec, limits, state, bundle
        self.stage = input_control(runtime.control, spec)
        self.root = runtime.private / "stage-inputs"
        self.module = None
        self.data_scope = None

    def materialize(self):
        summary = materialize(self.root, self.bundle, self.spec, self.r.api.blob)
        self.G.write_new(self.r.out / "stage-input-materialization.json", self.G.encoded({
            "schema": SCHEMA + ".static-inputs", "stage": self.stage["name"],
            "files": {k: v["identity"] for k, v in self.spec["stage_files"].items()},
            "complete": True, "summary": summary, "native_acceptance": None}), 16777216)
        self.module = load(self.root / self.stage["program"]["file"], "selected_literal_continuation")
        self.check()
        return summary

    def check(self):
        return check_files(self.root, self.spec)

    def owned_cases(self):
        for row in self.spec["case_suites"]:
            name = row["name"]
            result = self.r.out / (name + "-cases.json")
            if name == "wrapper":
                cmd = [sys.executable, "-I", "-B", str(self.bundle / "integration_controller.py"),
                       "--mode", "cases", "--suite", "wrapper", "--out", str(result)]
                cwd = self.bundle
            else:
                cmd = [sys.executable, "-I", "-B", str(self.root / row["file"]), "--result", str(result)]
                cwd = self.root
            self.r.proc("cases-" + name, cmd, cwd=cwd, seconds=300, memory=8589934592)
            suite_result(row, self.G.parsed(self.G.regular_read(result, 1048576)))
            self.check()
        self.state["owned_stage_cases"] = {
            row["name"]: {"source": row["source"], "count": row["count"], "methods": row["methods"]}
            for row in self.spec["case_suites"]}
        self.r.save()

    def authenticate_input(self):
        c = self.r.control
        inputs = [("input-binding.json", c["input_binding"]),
                  ("Root-input-DATA.json", c["input_DATA_adoption"]),
                  ("Root-producer-SOURCE.json", c["input_producer_SOURCE_adoption"]),
                  ("ownership.json", c["authority"]["ownership_at_issue"]["receipt"])]
        if self.stage["name"] != "batch":
            inputs.append(("producer-execution-contract.json", c["input_execution_contract"]))
        for name, expected in inputs:
            self.r.blob(name, expected)
        binding_raw = self.G.regular_read(self.r.inputs / "input-binding.json", 4194304)
        data_raw = self.G.regular_read(self.r.inputs / "Root-input-DATA.json", 4194304)
        source_raw = self.G.regular_read(self.r.inputs / "Root-producer-SOURCE.json", 4194304)
        S = self.module
        modules = tuple(S.load_libraries(self.root)); A, I = modules[:2]
        raw = self.G.regular_read(self.root / self.stage["selection"]["file"], 4194304)
        need(identity(raw) == self.stage["selection"]["identity"], "WHOLE_STAGE_SELECTION")
        if self.stage["name"] == "batch":
            selection = S.validate_selection(A, I, I.parsed(raw))
            S.selected_producer(A, I, self.root, selection)
            need(I.parsed(binding_raw).get("batch_program") == self.stage["program"]["identity"],
                 "BATCH_WHOLE_HELPER_BINDING")
            binding, data, bridge, custody, expected = S.input_scope(
                A, I, selection, identity(raw), binding_raw, data_raw)
            need(identity(source_raw) == selection["producer"]["Root_SOURCE"],
                 "EXACT_REPAIRED1281_SOURCE_BODY")
        else:
            selection = S.selected(A, I, raw)
            contract_raw = self.G.regular_read(self.r.inputs / "producer-execution-contract.json", 4194304)
            binding, data, contract, bridge, custody, expected = S.root_input(
                A, I, selection, identity(raw), self.stage["program"]["identity"],
                binding_raw, data_raw, source_raw, contract_raw)
        need(equal(binding.get("source_input_files"), data.get("source_input_files"))
             and c["current_successful_input"] == data.get("current_successful_input")
             and c["input_producer_SOURCE"] == data.get("producer_SOURCE")
             and set(binding["source_input_files"]) == set(self.stage["input_files"]),
             "WHOLE_PREDECESSOR_EXPORT_BINDING")
        transport = c["input_transport"]
        need({"commit": transport["commit"], "tree": transport["tree"]} == custody["custody"]
             and transport["catalog"] == custody["catalog"], "CONTROL_ACTUAL_CUSTODY_JOIN")
        self.data_scope = (binding, data, bridge, custody, expected)
        return self.data_scope

    def restore(self):
        self.state["current_operation"] = "restore-" + self.stage["name"] + "-typed-predecessor"
        self.r.save()
        binding, data, bridge, custody, expected = self.authenticate_input()
        t = self.r.control["input_transport"]
        remote = "https://github.com/" + self.spec["repository"] + ".git"
        _, advertised = self.r.git("input-custody-advertised",
            ["ls-remote", "--heads", remote, t["ref"]], network=True)
        need(advertised == (t["commit"] + "\t" + t["ref"] + "\n").encode("ascii"),
             "EXACT_INPUT_CUSTODY_REF")
        self.r.git("input-custody-fetch", ["fetch", "--no-tags", "--no-recurse-submodules",
            "--depth=1", "--refetch", "--no-filter", remote, t["commit"]], network=True, seconds=1200)
        stage = dict(self.stage, bound_input_SHA256=self.r.control["input_binding"]["sha256"])
        destination = self.r.out / "original-input"
        phase, _ = self.r.proc("restore-typed-" + self.stage["name"] + "-input",
            command(stage, "restore", self.root, self.r.repo, self.r.inputs, destination),
            seconds=900, memory=4294967296, output_cap=FILE_CAP)
        export = destination / "export"
        for name, value in expected.items():
            whole_file(export / relative(name), value)
        receipt = self.G.parsed(self.G.regular_read(export / "transport.json", 16777216))
        need(receipt.get("schema") == self.stage["schema"] + ".input-restoration"
             and receipt.get("status") == self.stage["restore_status"]
             and receipt.get("reader") == self.stage["program"]["identity"]
             and receipt.get("selection") == self.stage["selection"]["identity"]
             and receipt.get("binding") == self.r.control["input_binding"]
             and receipt.get("Root_DATA") == self.r.control["input_DATA_adoption"]
             and receipt.get("custody") == custody["custody"]
             and receipt.get("candidate") == custody["candidate"]
             and receipt.get("catalog") == custody["catalog"]
             and receipt.get("typed_tree") == t["tree"]
             and set(receipt.get("selected_gzip_members", {})) == set(expected)
             and receipt.get("repository_mutated") is False
             and receipt.get("git_objects_created") is False and receipt.get("refs_changed") is False
             and all(type(receipt.get(k)) is int and receipt[k] == 0 for k in ("native_commands", "original_requests")),
             "COMPLETE_LITERAL_TYPED_RESTORATION")
        self.state["input_custody"] = {
            "transport": t, "binding": self.r.control["input_binding"],
            "Root_DATA": self.r.control["input_DATA_adoption"],
            "complete_original_files": binding["source_input_files"],
            "restoration": identity(self.G.regular_read(export / "transport.json", 16777216)),
            "restoration_phase": phase, "original_requests": 0,
            "registration_rerun": False, "original_four_M_rerun": False}
        self.check(); self.r.save()
        return binding

    def integrate(self):
        self.state["current_operation"] = self.stage["phase"]
        self.r.save()
        destination = self.r.out / "append"
        stage = dict(self.stage, bound_input_SHA256=self.r.control["input_binding"]["sha256"])
        phase, _ = self.r.proc(self.stage["phase"],
            command(stage, "compose", self.root, self.r.repo, self.r.inputs, destination,
                    self.r.out / "original-input" / "export"),
            seconds=900, memory=4294967296, output_cap=FILE_CAP, require=False)
        if phase["status"] != "PASS":
            failure = None
            path = destination / "failure.json"
            if path.is_file() and not path.is_symlink():
                raw = self.G.regular_read(path, 16777216)
                failure = {"identity": identity(raw), "complete_record": self.G.parsed(raw)}
            self.state["continuation_failure"] = {
                "stage": self.stage["name"], "phase": phase, "failure": failure,
                "candidate": None, "native_acceptance": None}
            self.r.save()
            need(False, "LITERAL_CONTINUATION_PROCESS_FAILED:" + phase["label"])
        terminal = self.G.parsed(self.G.regular_read(destination / "terminal.json", 1048576))
        report = self.G.parsed(self.G.regular_read(destination / self.stage["report_output"], 16777216))
        observed = outputs(self.stage, destination, report, terminal)
        whole_file(destination / "input.manifest.json", self.r.control["current_successful_input"])
        need(report.get("unchanged_preservation_receipt") == self.spec["preservation_receipt"],
             "LITERAL227_RECEIPT_RETAINED")
        plan = self.G.parsed(self.G.regular_read(destination / "candidate-plan.json", 16777216))
        self.state[self.stage["export_field"]] = {
            "terminal": observed["terminal.json"], "report": observed[self.stage["report_output"]],
            "source_process": phase, "complete_original_outputs": observed,
            self.stage["complete_field"]: True}
        self.check(); self.r.save()
        return plan, report
