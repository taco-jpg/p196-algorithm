#!/usr/bin/env python3
"""Inactive fixed freebit55 cohorts. Local authenticated inputs only; no downloader."""
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import stat
import sys
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ENGINE = {"bytes":47799,"sha256":"bc9ebea157b0263c56fbfacca2f4853e898ee469d3cf07aa11d98a98ddc46a4e","git_blob":"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a"}
EXPORTER = {"bytes":7128,"sha256":"2554ea900f5dba20e27b8a5f60ce6cc734545da98344c0b0fb92a72c4bc757a6","git_blob":"690777b2d99c3ea6284581dbe5f4f1c423d58e91"}
COHORTS = {
    "suppliers": {"modules":2,"endpoints":4,"arguments":35,"stages":4,
                  "initial_objects":36,"initial_files":97,"final_objects":36,"final_files":97,
                  "source_compiles":0,"new_mathematical_credit":0,"prior":[]},
    "upstream31": {"modules":2,"endpoints":2,"arguments":31,"stages":6,
                   "initial_objects":36,"initial_files":101,"final_objects":38,"final_files":103,
                   "source_compiles":2,"new_mathematical_credit":2,"prior":["suppliers"]},
    "fixed55": {"modules":3,"endpoints":3,"arguments":55,"stages":9,
                "initial_objects":38,"initial_files":109,"final_objects":41,"final_files":112,
                "source_compiles":3,"new_mathematical_credit":3,"prior":["suppliers","upstream31"]},
}
STATUS = {
    "suppliers":"EXACT_EXISTING239_AND_N1_OBJECTS_R95_REPLAY_AND_FULL35_AUDIT_ACCEPTED",
    "upstream31":"EXACT_TWO_UPSTREAM_SOURCES_FULL31_ACCEPTED",
    "fixed55":"EXACT_THREE_LITERAL_FREEBIT_SOURCES_FULL55_ACCEPTED",
}


def require(value, message):
    if not value:
        raise RuntimeError(message)


def local_module(name, relative, expected):
    path = HERE / relative
    for item in reversed([path.parent, *path.parent.parents]):
        require(item.is_dir() and not item.is_symlink(), "Unsafe helper directory")
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and not path.is_symlink()
            and before.st_size == expected["bytes"], "Wrong helper size or type")
    raw = path.read_bytes()
    actual = {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
              "git_blob":hashlib.sha1(("blob "+str(len(raw))+"\0").encode()+raw).hexdigest()}
    after = path.lstat()
    require(actual == expected and
            (before.st_dev,before.st_ino,before.st_mode,before.st_size,
             before.st_mtime_ns,before.st_ctime_ns,before.st_nlink) ==
            (after.st_dev,after.st_ino,after.st_mode,after.st_size,
             after.st_mtime_ns,after.st_ctime_ns,after.st_nlink), "Helper identity changed")
    module_spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(module_spec)
    exec(compile(raw, str(path), "exec"), module.__dict__)
    return module


g = local_module("p196_freebit55_exact_engine","helpers/standalone_gate.py",ENGINE)
x = local_module("p196_freebit55_exact_exporter","helpers/export_stage_bytes.py",EXPORTER)


def pin(record):
    require(isinstance(record,dict), "Missing byte identity")
    if "bytes" in record and "size" in record:
        require(record["bytes"] == record["size"], "Conflicting bytes/size")
    count = record.get("bytes",record.get("size"))
    git = record.get("git_blob",record.get("computed_git_blob"))
    require(type(count) is int and count >= 0
            and isinstance(record.get("sha256"),str)
            and re.fullmatch("[0-9a-f]{64}",record["sha256"])
            and isinstance(git,str) and re.fullmatch("[0-9a-f]{40}",git),
            "Unbound complete byte identity")
    return {"bytes":count,"sha256":record["sha256"],"git_blob":git}


def byte_map(records):
    require(isinstance(records,dict), "Missing complete context map")
    return {name:pin(rec) for name,rec in records.items()}


def exact_files(root):
    result = set()
    for directory,dirs,names in os.walk(root,followlinks=False):
        for name in [*dirs,*names]:
            path = Path(directory)/name
            mode = path.lstat().st_mode
            require(not path.is_symlink() and (stat.S_ISDIR(mode) or stat.S_ISREG(mode)),
                    "Nonregular input/context entry")
            if stat.S_ISREG(mode):
                result.add(path.relative_to(root).as_posix())
    return result


def execution(record):
    require(isinstance(record,dict), "Missing execution identity")
    result = {}
    for name in ("source_commit","base_commit"):
        value = record.get(name)
        require(isinstance(value,str) and re.fullmatch("[0-9a-f]{40}",value),
                "Unbound execution "+name)
        result[name] = value
    for name in ("run_id","job_id"):
        require(type(record.get(name)) is int and record[name] > 0, "Unbound "+name)
        result[name] = record[name]
    require(record.get("attempt") == 1, "Only separately reviewed first cohort attempt is allowed")
    result["attempt"] = 1
    return result


def load_scope(mode,filename,expected):
    require(mode in COHORTS, "Unknown fixed cohort")
    raw = g.read_pinned(HERE,filename,expected,expected["bytes"],{})
    scope = g.load_json(raw,"fixed freebit55 cohort")
    require(scope["schema"] == "p196-freebit55-fixed-cohort-scope-v1"
            and scope["cohort"] == mode and scope["counts"] == COHORTS[mode],
            "Changed fixed cohort")
    require(scope["repository"] == g.REPOSITORY and scope["infrastructure"] == [],
            "Wrong repository or unauthorized infrastructure build")
    require(scope["native_group_caps"] == {"wall_seconds":1200,"cpu_seconds":1200}
            and scope["native_prior_debits"] == {"wall_seconds":0,"cpu_seconds":0},
            "Changed finite new-cohort budget")
    require(scope["limits"]["overall_wall_seconds"] == 1800
            and scope["limits"]["overall_cpu_seconds"] == 1800
            and scope["limits"]["virtual_memory_bytes"] == 8*1024**3
            and scope["limits"]["per_audit_wall_seconds"] == 60
            and scope["limits"]["cleanup_wall_seconds"] == 3
            and scope["limits"]["compiler_version_wall_seconds"] == 30
            and scope["limits"]["threads"] == 1, "Changed inherited strict resource limits")
    require(scope["future_full34_authority"] is None and scope["future_full93_authority"] is None
            and scope["future_current_execution"] is None and scope["future_carrier_authority"] is None,
            "Source-only scope cannot contain future outcomes")
    require(len(scope["base_context"]) == 89
            and sum(p.endswith(".olean") for p in scope["base_context"]) == 34,
            "Changed admitted362 base34/89")
    require(len(scope["targets"]) == COHORTS[mode]["modules"]
            and sum(len(r["endpoints"]) for r in scope["targets"]) == COHORTS[mode]["endpoints"]
            and sum(s["explicit_arguments"] for r in scope["targets"] for s in r["full_statements"])
            == COHORTS[mode]["arguments"], "Incomplete literal full callers")
    require(scope["automatic_supplier_rebuild"] is False
            and scope["provider_requests_by_component"] == 0
            and scope["canonical_ledger_written"] is False, "Changed no-rebuild/no-provider boundary")
    require(set(scope["prior_cohorts"]) == set(COHORTS[mode]["prior"]), "Different predecessor cohort")
    return scope,raw


def check_binding(binding,scope):
    mode = scope["cohort"]
    require(binding["schema"] == "p196-freebit55-fixed-cohort-run-binding-v1"
            and binding["state"] == "ROOT_BOUND_LOCAL_EXACT_CONTEXT_FOR_FIXED_COHORT"
            and binding["cohort"] == mode and binding["supplier_mode"] == "RESTORE_ONLY_NO_RECOMPILE",
            "Inactive: current carrier, execution and prerequisite acceptance remain unbound")
    current = execution(binding)
    require(os.environ.get("GITHUB_REPOSITORY") == scope["repository"]
            and os.environ.get("GITHUB_SHA") == current["source_commit"]
            and os.environ.get("GITHUB_RUN_ID") == str(current["run_id"])
            and os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Different actual hosted execution")
    for field in ("root_input_review","current_host_source_review"):
        require(isinstance(binding.get(field),str)
                and re.fullmatch("[0-9a-f]{40}",binding[field]), "Unbound Root authority: "+field)
    require(binding["provider_requests_by_component"] == 0
            and binding["accepted_dependency_native_runs"] == 0,
            "Component cannot acquire or rerun accepted dependencies")
    for name in ("controller_record","scope_record","input_custody_record"):
        pin(binding[name])
    require(pin(binding["scope_record"]) == pin(scope["_record"]), "Wrong bound cohort scope")
    carrier = binding["current_carrier_record"]
    require(isinstance(carrier,dict) and type(carrier.get("bytes")) is int
            and 0 < carrier["bytes"] <= scope["limits"]["carrier_max_bytes"]
            and isinstance(carrier.get("sha256"),str)
            and re.fullmatch("[0-9a-f]{64}",carrier["sha256"]), "Unbound whole current carrier")
    require(set(binding["prior_cohorts"]) == set(COHORTS[mode]["prior"]),
            "Missing actually accepted prior cohort")
    for name in COHORTS[mode]["prior"]:
        previous = binding["prior_cohorts"][name]
        require(isinstance(previous,dict) and previous["admitted"] is True
                and previous["new_execution_requested"] is False, "Prior cohort lacks Root admission")
        execution(previous)
        for field in ("acceptance_record","root_admission_record","independent_review_record"):
            pin(previous[field])
    return current


class FixedFreebitCohort(g.StandaloneGate):
    def __init__(self,scope,scope_raw,binding,binding_raw,controller_filename):
        g.WORK_NAME = "p196-freebit55-"+scope["cohort"]
        super().__init__(scope,scope_raw,binding,binding_raw)
        self.mode_name = scope["cohort"]
        self.controller_filename = controller_filename
        self.raw_exporter = x.RawStageExporter(g,self.evidence,scope["exporter_limits"])
        self.export_errors = []
        self.parent_snapshot = {}
        self.parent_objects = {}
        self.accepted_prerequisites = {}
        self.supplier_provenance = {}
        self.status = "AUTHENTICATING_EXACT_LOCAL_FREEBIT_PREREQUISITES"

    def remaining(self):
        wall,cpu = super().remaining()
        wall = min(wall,self.scope["native_group_caps"]["wall_seconds"]
                   -(self.limits["overall_wall_seconds"]-wall))
        cpu = min(cpu,self.scope["native_group_caps"]["cpu_seconds"]
                  -(self.limits["overall_cpu_seconds"]-cpu))
        require(wall > 0 and cpu >= 1, "Fixed cohort cumulative1200 wall/CPU exhausted")
        return wall,cpu

    def export(self,action,member):
        try:
            return getattr(self.raw_exporter,action)(member)
        except BaseException as error:
            self.export_errors.append({"action":action,"member":member,
                                      "type":type(error).__name__,"message":str(error)})
            return None

    def input_raw(self,relative,expected):
        return g.read_pinned(self.inputs,relative,expected,expected["bytes"],self.protected_inputs)

    def retained_json(self,relative,expected):
        raw = self.input_raw(relative,expected)
        g.write_new(self.evidence/"original-inputs"/g.safe_relative(relative),raw,True)
        return g.load_json(raw,relative)

    def install_context_record(self,relative,raw):
        record = self.install(relative,raw)
        if relative.endswith(".olean"):
            module = relative[:-6].replace("/",".")
            require(module not in self.objects, "Refusing replacement of an admitted object")
            self.objects[module] = record
        else:
            require(relative not in self.context_fixed, "Duplicate context text/ilean")
            self.context_fixed[relative] = record

    def validate_source_audit(self,row):
        source = g.read_pinned(HERE,row["source"]["path"],row["source"],
                              row["source"]["bytes"],self.protected_inputs)
        audit = g.read_pinned(HERE,row["audit"]["path"],row["audit"],
                             row["audit"]["bytes"],self.protected_inputs)
        st,at = source.decode("utf-8",errors="strict"),audit.decode("utf-8",errors="strict")
        require(re.findall(r"(?m)^import (\S+)$",st) == row["imports"],
                "Literal source imports changed")
        require(re.findall(r"(?m)^#print axioms (\S+)$",at) == row["endpoints"],
                "Literal full-audit observations changed")
        for item in row["full_statements"]:
            require(st.count(item["public_header"]+" := by") == 1
                    and at.count(item["full_header"]+item["header_delimiter"]) == 1
                    and at.count(item["full_call"]) == 1, "Full original public caller changed")
        return source,audit

    def prepare_base(self):
        s = self.scope
        for helper in s["helpers"]:
            g.read_pinned(HERE,helper["path"],helper["record"],
                          helper["record"]["bytes"],self.protected_inputs)
        g.read_pinned(HERE,self.controller_filename,self.binding["controller_record"],
                      self.binding["controller_record"]["bytes"],self.protected_inputs)
        g.read_pinned(HERE,s["scope_filename"],s["_record"],
                      s["_record"]["bytes"],self.protected_inputs)
        custody = self.retained_json(s["paths"]["input_custody"],self.binding["input_custody_record"])
        require(custody["schema"] == "p196-freebit55-root-local-input-custody-v1"
                and execution(custody) == execution(self.binding)
                and custody["cohort"] == self.mode_name
                and custody["whole_current_carrier"] == self.binding["current_carrier_record"]
                and custody["root_input_review"] == self.binding["root_input_review"]
                and custody["base362_admission"] == s["base_authority"]["root_record"]
                and custody["native_execution_requested_by_reader"] is False,
                "Root local custody does not bind this exact current carrier/context")
        base = self.retained_json(s["paths"]["base_root_admission"],s["base_authority"]["root_record"])
        self.retained_json(s["paths"]["base_independent_review"],s["base_authority"]["peer_record"])
        require(base["schema"] == s["base_authority"]["schema"]
                and base["status"] == s["base_authority"]["status"]
                and base["execution"] == s["base_authority"]["execution"]
                and base["accepted_context"] == {"objects":34,"files":89}
                and byte_map(base["accepted_context_records"]) == s["base_context"]
                and pin(base["independent_review"]) == pin(s["base_authority"]["peer_record"])
                and base["canonical_ledger_written"] is False
                and base["canonical_replay_key"] is None, "Different accepted362 complete authority")
        base_root = g.root_directory(str(self.inputs/s["paths"]["base_context"]))
        require(exact_files(base_root) == set(s["base_context"]), "Base34 context file set differs")
        for relative,expected in s["base_context"].items():
            raw = self.input_raw(s["paths"]["base_context"]+"/"+relative,expected)
            self.install_context_record(relative,raw)
        require(byte_map(self.context_snapshot()) == s["base_context"]
                and len(self.objects) == 34, "Wrong exact base34 restoration")
        carrier = Path(self.binding["whole_current_carrier_custody"])
        require(carrier.is_absolute(), "Whole current carrier must be a regular local file")
        self.carrier_path = g.regular_path(g.root_directory(str(carrier.parent)),carrier.name)
        self.carrier_record = g.file_record(self.carrier_path,self.binding["current_carrier_record"]["bytes"])
        g.require_identity(self.carrier_record,self.binding["current_carrier_record"],"whole current carrier")
        self.runtime_records,runtime_raw,_ = g.runtime_inventory(s,self.runtime)
        g.write_new(self.evidence/"runtime-manifest.original.json",runtime_raw,True)

    def restore_prior(self,name):
        spec,bound = self.scope["prior_cohorts"][name],self.binding["prior_cohorts"][name]
        receipt = self.retained_json(spec["acceptance_path"],bound["acceptance_record"])
        self.retained_json(spec["root_admission_path"],bound["root_admission_record"])
        self.retained_json(spec["independent_review_path"],bound["independent_review_record"])
        require(receipt["schema"] == "p196-freebit55-fixed-cohort-acceptance-v1"
                and receipt["status"] == STATUS[name] and receipt["cohort"] == name
                and execution(receipt) == execution(bound)
                and receipt["counts"] == COHORTS[name]
                and receipt["runtime_manifest_sha256"] == self.scope["runtime"]["manifest_sha256"]
                and receipt["canonical_ledger_written"] is False
                and receipt["trace_synthesized"] is False
                and receipt["accepted_dependency_native_runs"] == 0
                and len(receipt["stage_records"]) == COHORTS[name]["stages"]
                and all(r["status"] == "PASS" for r in receipt["stage_records"]),
                "Prior cohort is not a complete actually admitted exact result")
        previous = self.context_snapshot()
        require(byte_map(previous) == byte_map(receipt["restored_parent_context"]),
                "Prior cohort restored-parent context differs")
        completed = receipt["accepted_current_modules"]
        require(set(completed) == {r["module"] for r in spec["targets"]},
                "Prior cohort accepted-module set differs")
        expected_final = dict(byte_map(previous))
        for row in spec["targets"]:
            module = row["module"]
            accepted = completed[module]
            require(pin(accepted["source"]) == pin(row["source"])
                    and pin(accepted["audit"]) == pin(row["audit"])
                    and accepted["endpoints"] == row["endpoints"]
                    and accepted["full_statements"] == row["full_statements"]
                    and set(accepted["observed_axioms"]) == set(row["endpoints"])
                    and all(set(v) <= set(self.scope["allowed_axioms"])
                            for v in accepted["observed_axioms"].values())
                    and accepted["canonical_replay_key"] is None
                    and accepted["ledger_written"] is False,
                    "Prior accepted source/object/full interface differs")
            source,audit = self.validate_source_audit(row)
            expected_final[row["context_source"]] = pin(row["source"])
            expected_final[row["context_audit"]] = pin(row["audit"])
            expected_final[row["context_object"]] = pin(accepted["object"])
            self.install_context_record(row["context_source"],source)
            self.install_context_record(row["context_audit"],audit)
            obj = self.input_raw(spec["context_path"]+"/"+row["context_object"],pin(accepted["object"]))
            self.install_context_record(row["context_object"],obj)
            if name == "suppliers":
                fixed = self.scope["supplier_records"][module]
                require(pin(accepted["object"]) == pin(fixed["object"])
                        and pin(accepted["ilean"]) == pin(fixed["ilean"])
                        and accepted["new_mathematical_credit"] == 0
                        and accepted["source_compilations"] == 0, "Supplier transfer credit or bytes changed")
                ilean_path = row["context_object"][:-6]+".ilean"
                expected_final[ilean_path] = pin(fixed["ilean"])
                self.install_context_record(ilean_path,
                    self.input_raw(spec["context_path"]+"/"+ilean_path,fixed["ilean"]))
        require(byte_map(receipt["final_context_records"]) == expected_final
                and byte_map(self.context_snapshot()) == expected_final
                and len(self.objects) == COHORTS[name]["final_objects"]
                and len(expected_final) == COHORTS[name]["final_files"],
                "Prior complete context extension changed or omitted files")
        self.accepted_prerequisites[name] = {
            "execution":execution(bound),"acceptance_record":bound["acceptance_record"],
            "root_admission_record":bound["root_admission_record"],
            "independent_review_record":bound["independent_review_record"],
            "restored_epoch":self.context_snapshot(),"new_native_actions":0}

    def restore_supplier_payloads(self):
        for row in self.scope["targets"]:
            module = row["module"]
            supplied = self.scope["supplier_records"][module]
            capsule_raw = g.read_pinned(HERE,supplied["capsule_path"],supplied["capsule_record"],
                                       supplied["capsule_record"]["bytes"],self.protected_inputs)
            capsule = g.load_json(capsule_raw,"complete original supplier capsule")
            g.write_new(self.evidence/"original-suppliers"/(supplied["name"]+".capsule.original.json"),
                        capsule_raw,True)
            authority_raw = g.read_pinned(HERE,supplied["authority_path"],supplied["authority_record"],
                                         supplied["authority_record"]["bytes"],self.protected_inputs)
            g.write_new(self.evidence/"original-suppliers"/(supplied["name"]+".authority.original.json"),
                        authority_raw,True)
            authority = g.load_json(authority_raw,"original supplier authority")
            require(authority["status"] == supplied["authority_status"], "Prior supplier authority differs")
            if supplied["name"] == "historical239":
                require(capsule["schema"] == "p196-historical239-recovered-original-products-copy-capsule-v1"
                        and capsule["status"] == "EXACT_HISTORICAL_BYTES_COPIED_NO_NEW_ACCEPTANCE"
                        and capsule["module"] == module
                        and capsule["accepted_key"] == supplied["historical_key"]
                        and capsule["new_ledger_entries"] == 0
                        and capsule["new_mathematical_credit"] == 0,
                        "Historical239 copy is not its complete original historical authority")
                members = {p:(v["base64"],v["record"]) for p,v in capsule["files"].items()}
            else:
                require(supplied["name"] == "n1_runtime36"
                        and capsule["schema"] == "manager82.source35.actual-stage-capsule.v1"
                        and capsule["run_id"] == supplied["prior_run"]
                        and capsule["stage_id"] == "01-compile"
                        and authority["module"] == module
                        and pin(authority["source_identity"]) == pin(row["source"])
                        and pin(authority["audit_identity"]) == pin(row["audit"]),
                        "Original Runtime36 N1 capsule/admission differs")
                require(all(v["encoding"] == "base64" for v in capsule["files"]),
                        "Unsupported original capsule encoding")
                members = {v["path"]:(v["content"],v["identity"]) for v in capsule["files"]}
                require(len(members) == len(capsule["files"]), "Duplicate original capsule member")
            require(set(members) == set(supplied["capsule_members"]), "Whole capsule member set differs")
            decoded = {}
            for name,(encoded,old_record) in members.items():
                g.safe_relative(name)
                require(isinstance(encoded,str), "Nontext base64 payload")
                require(len(encoded) <= 4*((supplied["capsule_members"][name]["bytes"]+2)//3),
                        "Oversize encoded original member")
                raw = base64.b64decode(encoded,validate=True)
                require(base64.b64encode(raw).decode("ascii") == encoded, "Noncanonical original base64")
                actual = g.byte_identity(raw)
                g.require_identity(actual,supplied["capsule_members"][name],name)
                g.require_identity(actual,old_record,"original capsule member "+name)
                if name in (supplied["object_member"],supplied["ilean_member"],supplied.get("source_member")):
                    decoded[name] = raw
            source,audit = self.validate_source_audit(row)
            if supplied.get("source_member") is not None:
                require(decoded[supplied["source_member"]] == source, "Copied original239 source differs")
            obj,ilean = decoded[supplied["object_member"]],decoded[supplied["ilean_member"]]
            g.require_identity(g.byte_identity(obj),supplied["object"],"selected supplier olean")
            g.require_identity(g.byte_identity(ilean),supplied["ilean"],"selected supplier ilean")
            require(module not in self.objects, "Supplier would replace a protected current object")
            self.install_context_record(row["context_source"],source)
            self.install_context_record(row["context_audit"],audit)
            self.install_context_record(row["context_object"],obj)
            self.install_context_record(row["context_object"][:-6]+".ilean",ilean)
            self.supplier_provenance[module] = {
                "original_capsule":supplied["capsule_record"],
                "prior_authority":supplied["authority_record"],
                "historical_foundation":supplied["historical_foundation"],
                "target_foundation":self.scope["target_foundation"],
                "foundation_object_equal":supplied["foundation_object_equal"],
                "hash_equality_is_not_transfer_acceptance":True,
                "historical_key":supplied.get("historical_key"),
                "historical_ledger_installed_as_current":False,
                "source_compilations":0,"new_mathematical_credit":0,"automatic_rebuild":False}

    def prepare(self):
        self.prepare_base()
        self.restored_base = self.context_snapshot()
        for name in COHORTS[self.mode_name]["prior"]:
            self.restore_prior(name)
        self.parent_snapshot = self.context_snapshot()
        self.parent_objects = dict(self.objects)
        if self.mode_name == "suppliers":
            self.restore_supplier_payloads()
        else:
            for row in self.scope["targets"]:
                require(row["module"] not in self.objects, "Refusing existing accepted source compilation")
                source,audit = self.validate_source_audit(row)
                self.install_context_record(row["context_source"],source)
                self.install_context_record(row["context_audit"],audit)
                parent = self.context/g.safe_relative(row["context_object"]).parent
                require(parent.is_dir() and not parent.is_symlink(), "Missing safe object output parent")
        self.initial_snapshot = self.context_snapshot()
        require(len(self.objects) == COHORTS[self.mode_name]["initial_objects"]
                and len(self.initial_snapshot) == COHORTS[self.mode_name]["initial_files"],
                "Wrong exact initial cohort object/file count")
        self.protected_unchanged(full=True)
        self.remaining()
        g.write_json(self.evidence/"freebit-parent-validation.json",{
            "schema":"p196-freebit55-fixed-cohort-parent-validation-v1",
            "status":"EXACT_LOCAL_CONTEXT_RESTORED_NO_NATIVE_ACTION",
            "cohort":self.mode_name,"execution":execution(self.binding),
            "base_context":self.restored_base,"restored_parent_context":self.parent_snapshot,
            "initial_context":self.initial_snapshot,"prior_cohorts":self.accepted_prerequisites,
            "supplier_originals":self.supplier_provenance,
            "whole_current_carrier":self.carrier_record,
            "runtime_manifest_sha256":self.scope["runtime"]["manifest_sha256"],
            "accepted_dependency_native_runs":0,"provider_requests_by_component":0,
            "canonical_ledger_written":False,"trace_synthesized":False})
        self.export("required","freebit-parent-validation.json")
        self.status = "READY_FOR_FIXED_COHORT_ONLY"

    def transfer_stage(self,number,kind,row):
        require(self.mode_name == "suppliers" and kind in ("replay","audit"),
                "Existing suppliers may only receive interoperability replay/full audit")
        self.remaining()
        self.protected_unchanged()
        before = self.context_snapshot()
        module = row["module"]
        direct = self.direct_dependencies(row)
        require(module in self.objects, "Missing exact original supplier object")
        if kind == "replay":
            command = [str(self.checker),"-v",module]
            cap = self.scope["native_group_caps"]["wall_seconds"]
        else:
            command = [str(self.lean),*g.FLAGS,"--root="+str(self.context),row["context_audit"]]
            cap = self.limits["per_audit_wall_seconds"]
        name = str(number).zfill(2)+"-"+kind
        g.write_json(self.evidence/"stage-inputs"/(name+".json"),{
            "module":module,"classification":"EXISTING_SUPPLIER_INTEROPERABILITY",
            "context_before":before,"direct_dependency_objects":direct,
            "source":self.context_fixed[row["context_source"]],
            "full_interface_count":len(row["full_statements"]) if kind == "audit" else None,
            "new_mathematical_credit":0,"source_compilations":0})
        proc,after,axioms,error = None,None,None,None
        try:
            stdout,stderr,proc = self.process(name,command,cap)
            after = self.context_snapshot()
            require(after == before, "Transfer replay/audit modified source, object, ilean or imports")
            if kind == "audit":
                axioms = g.observed_axioms(stdout+b"\n"+stderr,row["endpoints"],self.scope["allowed_axioms"])
            self.protected_unchanged()
        except BaseException as failure:
            error = {"type":type(failure).__name__,"message":str(failure)}
        receipt = {
            "schema":"p196-original18-native-stage-v1","status":"PASS" if error is None else "FAILED",
            "module":module,"classification":"EXISTING_SUPPLIER_INTEROPERABILITY","kind":kind,
            "command":command,"process":proc,"context_before":before,"context_after":after,
            "direct_dependency_objects":direct,"observed_axioms":axioms,"error":error,
            "mathematical_endpoint_credit":0,"source_compilations":0,
            "canonical_replay_key":None,"ledger_written":False,"trace_synthesized":False}
        path = self.evidence/"stage-results"/(name+".json")
        g.write_json(path,receipt)
        self.stage_records.append({"name":name,"module":module,"kind":kind,
            "classification":"EXISTING_SUPPLIER_INTEROPERABILITY",
            "status":receipt["status"],"record":g.file_record(path)})
        require(error is None, "Supplier incompatibility/failure retained; automatic rebuild is forbidden")
        return axioms

    def observed_compiler(self,phase):
        try:
            return self.compiler_observation(phase)
        finally:
            self.export("process","compiler-"+phase)
            self.export("emit","compiler-"+phase+".json")

    def run(self):
        self.prepare()
        self.observed_compiler("before-native")
        number = 0
        for row in self.scope["targets"]:
            observations = {}
            kinds = ("replay","audit") if self.mode_name == "suppliers" else ("compile","replay","audit")
            for kind in kinds:
                number += 1
                name = str(number).zfill(2)+"-"+kind
                try:
                    if self.mode_name == "suppliers":
                        observations[kind] = self.transfer_stage(number,kind,row)
                    else:
                        observations[kind] = self.stage(number,kind,row,"NEW_SOURCE")
                finally:
                    self.export("stage",name)
            if self.mode_name != "suppliers":
                require(observations["compile"] == observations["audit"],
                        "New source/full imported caller axiom maps differ")
            item = {
                "status":"EXISTING_SUPPLIER_TRANSFER_ACCEPTED" if self.mode_name == "suppliers"
                         else "STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED",
                "source":g.source_pin(row),"audit":pin(row["audit"]),
                "object":self.objects[row["module"]],"endpoints":row["endpoints"],
                "full_statements":row["full_statements"],"observed_axioms":observations["audit"],
                "source_compilations":0 if self.mode_name == "suppliers" else 1,
                "new_mathematical_credit":0 if self.mode_name == "suppliers" else len(row["endpoints"]),
                "canonical_replay_key":None,"ledger_written":False,"trace":None}
            if self.mode_name == "suppliers":
                item["ilean"] = self.context_fixed[row["context_object"][:-6]+".ilean"]
                item["prior_proof_authority"] = self.supplier_provenance[row["module"]]
            self.accepted[row["module"]] = item
        self.observed_compiler("after-native")
        self.protected_unchanged(full=True)
        final = self.context_snapshot()
        counts = COHORTS[self.mode_name]
        require(len(self.accepted) == counts["modules"]
                and len(self.objects) == counts["final_objects"] and len(final) == counts["final_files"]
                and len(self.stage_records) == counts["stages"]
                and all(r["status"] == "PASS" for r in self.stage_records),
                "Incomplete fixed cohort: no whole-cohort acceptance")
        require(all(self.objects[m] == old for m,old in self.parent_objects.items())
                and all(final[p] == old for p,old in self.parent_snapshot.items()),
                "Accepted parent context changed")
        require(not self.export_errors and not self.raw_exporter.missing_members,
                "Raw originals retained but export incomplete")
        self.remaining()
        self.status = STATUS[self.mode_name]
        used = g.resource.getrusage(g.resource.RUSAGE_CHILDREN)
        cpu = used.ru_utime+used.ru_stime-self.cpu_start.ru_utime-self.cpu_start.ru_stime
        receipt = {
            "schema":"p196-freebit55-fixed-cohort-acceptance-v1","status":self.status,
            "cohort":self.mode_name,**execution(self.binding),"counts":counts,
            "base362_admission":self.scope["base_authority"]["root_record"],
            "restored_parent_context":self.parent_snapshot,"initial_context_records":self.initial_snapshot,
            "final_context_records":final,"accepted_current_modules":self.accepted,
            "stage_records":self.stage_records,"compiler_observations":self.compiler_records,
            "accepted_prerequisites":self.accepted_prerequisites,"supplier_originals":self.supplier_provenance,
            "runtime_manifest_sha256":self.scope["runtime"]["manifest_sha256"],
            "whole_current_carrier":self.carrier_record,
            "native_group_caps":self.scope["native_group_caps"],
            "native_prior_debits":self.scope["native_prior_debits"],
            "aggregate_native_wall_seconds":time.monotonic()-self.started,
            "aggregate_child_cpu_seconds":cpu,
            "accepted_dependency_native_runs":0,"provider_requests_by_component":0,
            "canonical_ledger_written":False,"trace_synthesized":False,
            "automatic_supplier_rebuild":False}
        g.write_json(self.evidence/"freebit-cohort-acceptance.json",receipt)
        self.export("required","freebit-cohort-acceptance.json")
        return receipt

    def close_receipt(self,failure):
        present = {}
        for row in self.scope["targets"]:
            path = self.context/g.safe_relative(row["context_object"])
            if path.exists() and not path.is_symlink() and path.is_file():
                present[row["module"]] = g.file_record(path)
        used = g.resource.getrusage(g.resource.RUSAGE_CHILDREN)
        cpu = used.ru_utime+used.ru_stime-self.cpu_start.ru_utime-self.cpu_start.ru_stime
        result = {
            "schema":"p196-freebit55-fixed-cohort-attempt-v1",
            "status":self.status if failure is None else "FAILED_NO_COMPLETE_COHORT_ACCEPTANCE",
            "cohort":self.mode_name,**execution(self.binding),"failure":failure,
            "last_started_stage":self.current_stage,"completed_stage_records":self.stage_records,
            "accepted_current_modules":self.accepted,"present_objects":present,
            "object_presence_is_not_acceptance":True,"automatic_supplier_rebuild":False,
            "aggregate_native_wall_seconds":time.monotonic()-self.started,"aggregate_child_cpu_seconds":cpu,
            "native_group_caps":self.scope["native_group_caps"],
            "native_prior_debits":self.scope["native_prior_debits"],
            "accepted_dependency_native_runs":0,"provider_requests_by_component":0,
            "canonical_ledger_written":False,"raw_export_errors":self.export_errors}
        g.write_json(self.evidence/"attempt-result.json",result)
        self.export("required","attempt-result.json")
        g.write_json(self.evidence/"raw-export-summary.json",self.raw_exporter.collect_existing())
        print("FREEBIT55_COHORT_ATTEMPT "+json.dumps({
            "cohort":self.mode_name,"status":result["status"],"stages":len(self.stage_records),
            "accepted_modules":sorted(self.accepted),"failure":failure},sort_keys=True),flush=True)


def main(mode,scope_filename,scope_record,controller_filename):
    require(len(sys.argv) == 2, "One absolute Root-bound local input is required")
    scope,scope_raw = load_scope(mode,scope_filename,scope_record)
    scope["_record"] = pin(scope_record)
    path = Path(sys.argv[1])
    require(path.is_absolute(), "Binding must be an absolute local path")
    path = g.regular_path(g.root_directory(str(path.parent)),path.name)
    _,binding_raw = g.file_record(path,1024*1024,True)
    binding = g.load_json(binding_raw,"Root current binding")
    check_binding(binding,scope)
    gate,failure = None,None
    try:
        gate = FixedFreebitCohort(scope,scope_raw,binding,binding_raw,controller_filename)
        gate.run()
    except BaseException as error:
        failure = {"type":type(error).__name__,"message":str(error)}
    finally:
        if gate is not None:
            gate.close_receipt(failure)
    if failure is not None:
        print("FREEBIT55_COHORT_FAILURE "+json.dumps(failure,sort_keys=True),flush=True)
        return 1
    return 0
