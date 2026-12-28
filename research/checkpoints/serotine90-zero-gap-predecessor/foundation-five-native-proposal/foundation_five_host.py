#!/usr/bin/env python3
"""Source-only proposal. Inactive without exact Root review and first-intake authority."""
from pathlib import Path
import ast
import base64
import importlib.util
import json
import os
import re
import shutil
import stat
import sys
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve(strict=True).parent
def verified_module(path, expected, name):
    import hashlib
    for parent in reversed([path.parent, *path.parent.parents]):
        before = parent.lstat()
        if not stat.S_ISDIR(before.st_mode) or parent.is_symlink():
            raise RuntimeError("Unsafe local source parent")
    before = path.lstat()
    if not stat.S_ISREG(before.st_mode) or path.is_symlink() or before.st_size != expected["bytes"]:
        raise RuntimeError("Wrong exact helper type or size")
    raw = path.read_bytes()
    actual = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
              "computed_git_blob": hashlib.sha1(("blob " + str(len(raw)) + "\0").encode() + raw).hexdigest()}
    fields = ("st_dev", "st_ino", "st_mode", "st_size", "st_mtime_ns", "st_ctime_ns", "st_nlink")
    after = path.lstat()
    if actual != {k: expected[k] for k in actual} or any(getattr(before, k) != getattr(after, k) for k in fields):
        raise RuntimeError("Local helper identity or epoch changed")
    ast.parse(raw.decode("utf-8", errors="strict"), filename=str(path))
    info = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(info)
    exec(compile(raw, str(path), "exec"), module.__dict__)
    return module


LEGACY = {"bytes":106999,"computed_git_blob":"8ee1d5ef6734c2a55361901e23b7341f200e04e4","sha256":"1034d0cd2265edd478210b48f57dec3e29cf8789df83b7c8e675bfe020e76480"}
GATE = {"bytes":47799,"computed_git_blob":"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a","sha256":"bc9ebea157b0263c56fbfacca2f4853e898ee469d3cf07aa11d98a98ddc46a4e"}
L = verified_module(HERE/"transport/foundation222_host.original.py", LEGACY, "five_exact_transport")
g = verified_module(HERE/"helpers/standalone_gate.py", GATE, "five_exact_gate")
g.WORK_NAME = "p196-foundation-five-native"
need = L.require

def pinned(path, record):
    actual, raw = L.file_record(path, record["bytes"], True)
    L.expected_record(actual, record, str(path))
    return raw

def manifest(expected):
    raw = (HERE/"package-manifest.json").read_bytes()
    need(L.identity(raw)["computed_git_blob"] == expected, "Manifest differs from workflow pin")
    value = L.original_json(raw, "package manifest")
    need(value["schema"] == "p196-foundation-five-package-v1", "Wrong manifest")
    for relative, record in value["files"].items():
        pinned(HERE/L.safe_relative(relative), record)
    return value, raw

def public_document(wrapper, label):
    need(type(wrapper) is dict and set(wrapper) == {"record","body_base64"}, label+" missing")
    text = wrapper["body_base64"]
    need(type(text) is str and len(text) <= 131072, label+" too large")
    raw = base64.b64decode(text, validate=True)
    need(base64.b64encode(raw).decode("ascii") == text, "Noncanonical document base64")
    L.expected_record(L.identity(raw), wrapper["record"], label)
    return L.original_json(raw, label)

def preflight(manifest_git, require_active):
    m, mraw = manifest(manifest_git)
    spec_raw = pinned(HERE/"host-spec.json", m["files"]["host-spec.json"])
    scope_raw = pinned(HERE/"scope.json", m["files"]["scope.json"])
    spec, scope = L.original_json(spec_raw,"host spec"),L.original_json(scope_raw,"native scope")
    need(spec["schema"] == "p196-foundation-five-host-proposal-v1"
         and scope["counts"]["new_modules"] == 5
         and sum(len(r["endpoints"]) for r in scope["targets"]) == 6
         and sum(s["explicit_arguments"] for r in scope["targets"] for s in r["full_statements"]) == 30,
         "Changed exact five/six/thirty selection")
    activation_raw = (HERE/"run-activation.json").read_bytes()
    need(len(activation_raw) <= 524288, "Oversized activation")
    activation = L.original_json(activation_raw,"activation")
    if not require_active:
        need(activation["state"] == "INACTIVE_SOURCE_ONLY", "Inspection expects inactive proposal")
        return spec, scope, m, None
    need(activation["schema"] == "p196-foundation-five-activation-v1"
         and activation["state"] == "ROOT_AUTHORIZED_EXACT_FIVE"
         and activation["package_manifest_git"] == manifest_git,
         "Inactive: exact new review and custody authority required")
    review = public_document(activation["root_review"], "Root source review")
    clearance = public_document(activation["first_intake_clearance"], "First-intake clearance")
    need(review["schema"] == "p196-foundation-five-root-source-review-v1"
         and review["status"] == "READY_FOR_EXACT_FIVE"
         and review["package_manifest_git"] == manifest_git
         and review["target_records"] == m["target_records"]
         and set(review["closed_source_peer_records"]) == {r["module"] for r in scope["targets"]}
         and all(type(v) is str and re.fullmatch("[0-9a-f]{40}",v)
                 for v in review["closed_source_peer_records"].values()),
         "Current host/target source reviews are incomplete")
    need(clearance["schema"] == "p196-foundation-five-first-intake-authority-v1"
         and clearance["status"] == "AUTHORIZED_EXACT_ONCE"
         and clearance["package_manifest_git"] == manifest_git
         and clearance["base_commit"] == activation["base_commit"]
         and clearance["workflow_git"] == activation["workflow_git"]
         and clearance["branch"] == spec["branch"]
         and clearance["scope_task"] == "p196-r179-foundation-five-native-once"
         and clearance["carrier"] == spec["parent"]["artifact"]
         and clearance["runtime_archive_record"] == spec["runtime_archive_record"]
         and clearance["foundation"] == spec["foundation"]["context"]
         and clearance["native_prior_debits"] == {"attempts":0,"wall_seconds":0,"cpu_seconds":0}
         and clearance["prior_intake_requests"] == 0
         and clearance["native_group_caps"] == scope["native_group_caps"],
         "Genuine first-intake/runtime custody or zero-prior authority is missing")
    need(os.environ.get("GITHUB_REPOSITORY") == spec["repository"]
         and os.environ.get("GITHUB_REF") == "refs/heads/"+spec["branch"]
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_RUN_ATTEMPT") == "1",
         "Wrong current repository, branch, event or attempt")
    workspace = L.root_directory(os.environ["GITHUB_WORKSPACE"])
    source_commit = os.environ["GITHUB_SHA"]
    base = activation["base_commit"]
    need(re.fullmatch("[0-9a-f]{40}",source_commit) and re.fullmatch("[0-9a-f]{40}",base),
         "Current source/base missing")
    need(L.h.git(workspace,["rev-list","--parents","-n","1","HEAD"]).decode().strip().split()
         == [source_commit,base], "Wrong clean base")
    w = spec["workflow"]
    delta = L.h.git(workspace,["diff","--name-status","-z",base,source_commit]).decode().split("\0")
    need(delta[-1] == "" and len(delta) == 5
         and {delta[i+1]:delta[i] for i in (0,2)} ==
         {w["active_path"]:"A",w["activation_path"]:"M"}, "Only two activation paths may change")
    need(L.h.git(workspace,["status","--porcelain=v1","--untracked-files=all"]) == b"", "Dirty checkout")
    draft = (HERE/"workflow.inactive.yml").read_bytes()
    active = (workspace/L.safe_relative(w["active_path"])).read_bytes()
    need(active == draft and L.identity(active)["computed_git_blob"] == activation["workflow_git"],
         "Active workflow differs from reviewed draft")
    inactive = dict(activation)
    inactive.update(state="INACTIVE_SOURCE_ONLY",package_manifest_git=None,base_commit=None,
                    workflow_git=None,root_review=None,first_intake_clearance=None)
    need(L.original_json(L.h.git(workspace,["show",base+":"+w["activation_path"]]),"base activation")
         == inactive, "Base is not the exact inactive template")
    for path, record in m["files"].items():
        relative = w["packet_directory"]+"/"+path
        L.expected_record(L.identity(L.h.git(workspace,["show",base+":"+relative])),
                          record,"base source "+relative)
    authority_raw = pinned(HERE/"authority/parent-runtime-authority.json",
                           m["files"]["authority/parent-runtime-authority.json"])
    authority = L.validate_runtime_authority(spec,authority_raw,workspace)
    component = verified_module(HERE/"foundation_five.py",
                                m["files"]["foundation_five.py"],"five_native")
    component.g = g
    source = {
        "schema":"p196-foundation-five-source-preflight-v1","status":"EXACT_CURRENT_FIVE_SOURCE_BOUND",
        "source_commit":source_commit,"base_commit":base,"run_id":int(os.environ["GITHUB_RUN_ID"]),
        "attempt":1,"root_host_review":activation["root_review"]["record"]["computed_git_blob"],
        "fresh_carrier_clearance":activation["first_intake_clearance"]["record"]["computed_git_blob"],
        "source_records":{w["packet_directory"]+"/"+p:r for p,r in m["files"].items()},
        "prior_native_debits":clearance["native_prior_debits"]}
    return spec, scope, m, (spec_raw,scope_raw,workspace,component,authority,source,activation_raw,mraw)

class Host(L.Foundation222Reusable177Host):
    def execute_component(self):
        self.prepare_direct_inputs()
        binding = {
            "schema":"p196-foundation-five-current-binding-v1","state":"ROOT_AUTHORIZED_EXACT_FIVE",
            "supplier_mode":"COPY_CANONICAL_FOUNDATION_BUILD_FIVE",
            **{k:self.source[k] for k in ("source_commit","base_commit","run_id","attempt")},
            "job_id":self.job_id,"root_input_review":self.source["root_host_review"],
            "current_host_source_review":self.source["root_host_review"],
            "input_root":str(self.inputs),"runtime_root":str(self.runtime),
            "whole_current_carrier_custody":str(self.out/self.spec["paths"]["archive"]),
            "current_carrier_record":L.native_pin(self.archive_record),
            "foundation_copy_receipt_record":L.native_pin(self.foundation_copy_record),
            "prior_native_debits":self.source["prior_native_debits"]}
        raw = (json.dumps(binding,indent=2,sort_keys=True)+"\n").encode()
        L.new_bytes(self.out/"receipts/current-component-binding.json",raw,self.out,readonly=True)
        self.native_phase = True
        gate = self.component.make_gate(g,HERE)(self.scope,self.scope_raw,binding,raw)
        self.gate = gate
        protected = {self.workspace/L.safe_relative(p):r for p,r in self.source["source_records"].items()}
        protected.update({self.out/L.safe_relative(p):r for p,r in self.parent_selected_records.items()})
        protected[self.out/self.spec["paths"]["runtime_zip"]] = self.runtime_archive_record
        for path, expected in protected.items():
            actual = g.file_record(path, expected["bytes"])
            g.require_identity(actual, expected, "protected current input")
            gate.protected_inputs[str(path)] = actual
        failure = None
        try:
            self.component_started = True
            gate.run()
        except BaseException as error:
            failure = L.failure_record(error)
            raise
        finally:
            gate.close_receipt(failure)
            self.component_closed = True
        self.status = "FIVE_TRIPLES_COMPLETE_ROOT_ADMISSION_PENDING"

    def run(self):
        need(shutil.disk_usage(self.tmp).free >= self.spec["limits"]["minimum_free_bytes_before_intake"],
             "Insufficient observed free space")
        token = os.environ.get("GH_TOKEN","")
        need(token, "Authorized read token absent")
        self.current_job(token)
        path = self.acquire(token)
        self.authenticate_reusable177(path)
        self.materialize_runtime()
        self.execute_component()

    def close(self, failure):
        L.new_json(self.out/"receipts/host-result.json",{
            "schema":"p196-foundation-five-host-result-v1",
            "status":self.status if failure is None else "FAILED_NO_FULL_FIVE_ACCEPTANCE",
            "failure":failure,"source":self.source,"job_id":self.job_id,"request_counts":self.counts,
            "component_started":self.component_started,"component_closed":self.component_closed,
            "accepted_dependency_compiles":0,"accepted_dependency_replays":0,"root_admission":False},self.out)

def collect(spec):
    tmp = L.root_directory(os.environ["RUNNER_TEMP"])
    records = {}
    total = 0
    for key in ("output_directory","inputs_directory","child_work_directory"):
        root = tmp/spec["paths"][key]
        if not root.exists():
            continue
        need(root.is_dir() and not root.is_symlink(), "Unsafe owned evidence root")
        for path in sorted(root.rglob("*")):
            need(not path.is_symlink(), "Evidence symlink")
            if path.is_file():
                rec = L.file_record(path,spec["limits"]["collection_total_bytes"])
                total += rec["bytes"]
                need(len(records) < spec["limits"]["collection_file_limit"]
                     and total <= spec["limits"]["collection_total_bytes"],"Finite evidence cap exceeded")
                records[str(path.relative_to(tmp))] = rec
    out = tmp/spec["paths"]["output_directory"]
    out.mkdir(mode=0o700,exist_ok=True)
    L.new_json(out/"collection.json",{
        "schema":"p196-foundation-five-collection-v1","files":records,"bytes":total,
        "expanded_runtime_uploaded":False,"originals_deleted":0,"native_processes":0,
        "root_admission":False},out)

def main():
    need(len(sys.argv) == 3 and sys.argv[1] in ("inspect","run","collect"),
         "Use inspect|run|collect MANIFEST_GIT")
    mode, manifest_git = sys.argv[1:]
    if mode == "collect":
        m,_ = manifest(manifest_git)
        spec = L.original_json(pinned(HERE/"host-spec.json",m["files"]["host-spec.json"]),"spec")
        collect(spec)
        return 0
    spec,scope,m,current = preflight(manifest_git,mode=="run")
    if mode == "inspect":
        print(json.dumps({"state":"INACTIVE_SOURCE_ONLY","counts":scope["counts"],
                          "pending":spec["pending_clearance"]},sort_keys=True))
        return 0
    spec_raw,scope_raw,workspace,component,authority,source,activation_raw,mraw = current
    host = Host(spec,spec_raw,workspace,L.root_directory(os.environ["RUNNER_TEMP"]),
                source,component,scope,scope_raw,authority)
    L.new_bytes(host.out/"source/activation.original.json",activation_raw,host.out,readonly=True)
    L.new_bytes(host.out/"source/package-manifest.original.json",mraw,host.out,readonly=True)
    failure = None
    try:
        host.run()
        manifest(manifest_git)
    except BaseException as error:
        failure = L.failure_record(error)
    finally:
        host.close(failure)
    return 0 if failure is None else 1

if __name__ == "__main__":
    raise SystemExit(main())
