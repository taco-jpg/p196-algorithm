#!/usr/bin/env python3
"""Prepare inactive original624 byte-copy inputs from retained metadata only."""
from pathlib import Path
import copy
import hashlib
import json
import re
import ast

ROOT = Path(__file__).resolve().parents[2]
BASE = ROOT / "native624"
DEST = ROOT / "native627" / "provider"
PREP = ROOT / "native627" / "preparation"
DEST.mkdir(parents=True, exist_ok=True)
def raw(path): return path.read_bytes()
def read(path): return json.loads(raw(path))
def encoded(value): return (json.dumps(value, indent=2) + "\n").encode()
def sha(data): return hashlib.sha256(data).hexdigest()
def git(data): return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
def pin(data): return {"sha256": sha(data), "git_blob": git(data), "bytes": len(data)}
def write(name, data):
    path = DEST / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    return pin(data)

core_bytes = raw(ROOT / "native624_original_intake/core626.json")
acceptance_bytes = raw(ROOT / "native624_original_intake/acceptance626.json")
core, acceptance = json.loads(core_bytes), json.loads(acceptance_bytes)
plan_bytes = raw(BASE / "controls/target_plan.json")
plan = json.loads(plan_bytes)
prior_bytes = raw(BASE / "provider/selected288_pairs.json")
prior = json.loads(prior_bytes)
prior_spec_bytes = raw(BASE / "provider/copy621_spec.json")
prior_spec = json.loads(prior_spec_bytes)
old_source = (BASE / "provider/copy_original621_selected288.py").read_text()
workflow_bytes = raw(PREP / "executed624_workflow.yml.txt")
assert sha(core_bytes) == "7a9efb1ea99e1d1fa7fcdff3f9368c1ba9cd7b2ec7f9277b959e4dde6f99b1dd"
assert sha(acceptance_bytes) == "c925c096c7f4b7bec8c07ba1212d46a3533c05b419c371a9281ad671c69101fa"
assert sha(plan_bytes) == "369795fbffc636afef5a9f11e4fe60ae80594e465c0a8ce9b2f153581c13efad"
assert sha(workflow_bytes) == "95c8aef5d93263b5379fd73e3d09b51964e3fcd559d4b6746677809c64f0a8f1"
assert b"          compression-level: 0\n" in workflow_bytes
assert core["accepted_count"] == 626 and len(core["pairs"]) == 626
assert acceptance["accepted_ordinals"] == [624,625,626]
assert acceptance["new_pairs"] == core["pairs"][623:626]
assert len(plan["targets"]) == 30 and sum(len(t["expected_audits"]) for t in plan["targets"]) == 117
assert len(prior) == 288
old_manifest = {row["module"]: row for row in prior}
success = {row["module"]: row for row in acceptance["successful_targets"]}
original_targets = {row["module"]: row for row in plan["targets"][:3]}
assert set(success) == set(original_targets)
modules = set(old_manifest) | set(success)
assert len(modules) == 291
main_root = "p196_native624_three_same_j_remaining/lean"
runtime_suffix = "p196_native624_original621_copy288/runtime/P196_Completion36_Runtime_51818078399.zip"
selected = []
for ordinal, current in enumerate(core["pairs"], 1):
    if current["module"] not in modules: continue
    module = current["module"]
    row = {"ordinal":ordinal, **copy.deepcopy(current), "original_location":main_root,
           "provenance":"ORIGINAL624_ACCEPTED_PREFIX_TARGET" if module in success else "ORIGINAL624_SELECTED288_INPUT"}
    for kind, extension in [("source",".lean"),("object",".olean")]:
        relative = module.replace(".","/") + extension
        if module in success:
            size = original_targets[module]["source_bytes"] if kind=="source" else success[module]["object_bytes"]
        else:
            size = old_manifest[module][kind]["bytes"]
        row[kind] = {"relative":relative, "original_absolute_path":"/home/runner/work/_temp/"+main_root+"/"+relative,
                     "archive_suffix":main_root+"/"+relative, "full_archive_member":None,
                     "bytes":size,"sha256":current[kind+"_sha256"],"mode":"0444"}
    selected.append(row)
pair_bytes = sum(row[k]["bytes"] for row in selected for k in ["source","object"])
assert pair_bytes == 180314958
runtime = copy.deepcopy(prior_spec["auxiliary_runtime_archive"])
runtime["original_absolute_path"] = "/home/runner/work/_temp/" + runtime_suffix
runtime["archive_suffix"] = runtime_suffix
runtime["full_archive_member"] = None
artifact = acceptance["original_artifact"]
assert artifact["id"] == 17929338815 and artifact["size_in_bytes"] == 3864514010
assert artifact["digest"] == "sha256:a1d503acbffa6b6f7a9c98f831751d61581ae92a34ffca1c1bf7a032e992b9bf"
inputs = {
 "core626.json":core_bytes,
 "original624_acceptance.json":acceptance_bytes,
 "retained_artifact_metadata.json":encoded({"artifacts":[artifact]}),
 "original624_target_plan.json":plan_bytes,
 "prior_selected288_pairs.json":prior_bytes,
 "prior_copy621_spec.json":prior_spec_bytes,
 "selected291_pairs.json":encoded(selected),
 "historical_inventory_downloader.py":raw(BASE/"provider/historical_inventory_downloader.py"),
 "evidence/original_workflow.yml.txt":workflow_bytes,
 "evidence/original_run_new_targets.py.txt":raw(BASE/"controls/run_new_targets.py"),
 "evidence/original_restore_runtime36.py.txt":raw(BASE/"controls/restore_runtime36.py"),
 "history/copy_original621_selected288.py":old_source.encode(),
 "adopted_peers/native624_tail_full_review.json":raw(ROOT/"native624_tail_peer/review.json"),
 "transport_bound_authorization.json":raw(PREP/"transport_bound_authorization.json")
}
input_pins = {name:write(name,data) for name,data in inputs.items()}
spec = {
 "schema":"p196-original624-selected291-byte-provider-spec/v1",
 "status":"INACTIVE_METADATA_ONLY_NOT_EXECUTED",
 "artifact":{"id":artifact["id"],"size_in_bytes":artifact["size_in_bytes"],
             "sha256":artifact["digest"].removeprefix("sha256:"),"workflow_run":artifact["workflow_run"]},
 "authority":{"accepted_count":626,"core_sha256":sha(core_bytes),"accepted_publication":"238a5e9cad1db341451d61f21ddc8104d716f6c1"},
 "original":{"run":51994212083,"job":160759202976,"attempt":1,
             "head":"1dab08287d846de6d5e32665ffb211034b12651f","tree":"ea17b5b411b602f19911baf67952dd1600327098",
             "original_log_acquisition":"CLOSED_NOT_READ_BY_PROVIDER","acceptance_sha256":sha(acceptance_bytes),
             "successful_prefix_ordinals":[624,625,626],"failed_target_position":4,"no_failed_target_object_selected":True},
 "selected_pairs":291,"selected_source_object_members":582,"selected_pair_bytes":pair_bytes,
 "selected_manifest":{"path":"selected291_pairs.json",**input_pins["selected291_pairs.json"]},
 "selected_groups":{"ORIGINAL624_SELECTED288_INPUT":288,"ORIGINAL624_ACCEPTED_PREFIX_TARGET":3},
 "auxiliary_runtime_archive":runtime,"selected_total_bytes":740731536,"opened_member_body_limit":583,
 "member_identity":{"mode":"UNIQUE_CANONICAL_REVIEWED_WORK_SUFFIXES_WITH_ONE_COMMON_ARCHIVE_PREFIX",
                    "full_zip_prefix_observed":False,"crc32_observed":False,
                    "reviewed_work_roots":[main_root,"p196_native624_original621_copy288/runtime"],
                    "scope":"Only the fixed582 accepted source/object members and one exact saved runtime ZIP body may be opened. The retained nested original621 ZIP and all original log bodies are not opened."},
 "guards":{"max_archive_members":10000,"max_archive_expanded_bytes":3864514010,
           "max_accepted_source_or_object_member_bytes":67108864,"runtime_archive_exact_size_exception":560416578,
           "download_attempts":1,"fresh_work":True,"single_posix_root":True,"no_symlink_ancestry":True,
           "no_overwrite":True,"source_object_mode":"0444","runtime_archive_mode":"0444","partial_evidence_retained":True,
           "original_proof_or_intake_reexecution":False,"transport_disk_free_minimum_bytes":4672354410,
           "all_archive_member_names_canonical_and_unique":True,"all_archive_member_types_regular_or_directory":True,
           "encrypted_members_allowed":False},
 "explicit_transport_bound_delta":{"prior_provider_sha256":sha(old_source.encode()),"prior_expanded_bytes":2941267084,
           "new_expanded_bytes":3864514010,"new_bound_equals_exact_enclosing_artifact_bytes":True,
           "executed_upload_compression_level":0,
           "authority":"Root explicitly authorized this exact original624-only transport bound. No provider execution or artifact acquisition is authorized to the preparation agent.",
           "authorization_file":"transport_bound_authorization.json",
           "nested_original621_zip":{"archive_suffix":"p196_native624_original621_copy288/P196_Original621_51984742811.zip",
                                    "expected_bytes":2941267084,"body_open_or_extraction_allowed":False},
           "proof_guards":{"rlimit_as_bytes":8589934592,"rlimit_cpu_seconds":1200,"subprocess_wall_timeout_seconds":1200,"unchanged":True}},
 "input_pins":input_pins
}
spec_bytes = encoded(spec)
spec_pin = write("copy624_spec.json",spec_bytes)
# Literal scope-binding transformation. No utility or execution decision is redesigned.
stages=[]
source=old_source
def literal(before,after):
    global source
    count=source.count(before)
    assert count>0, before
    source=source.replace(before,after)
    stages.append({"kind":"literal","before":before,"after":after,"count":count})
literal("p196_native621_k7_same_c","p196_native624_three_same_j_remaining")
literal("p196_native621_original616_copy285","p196_native624_original621_copy288")
literal("original621","original624")
literal("Original621","Original624")
literal("ORIGINAL621","ORIGINAL624")
literal("copy621","copy624")
literal("core623","core626")
literal("selected288","selected291")
literal("SELECTED288","SELECTED291")
literal("SELECTED285","SELECTED288")
literal("prior_selected285","prior_selected288")
literal("prior_copy616","prior_copy621")
literal('"original616"','"original621"')
literal("Original33","Original30")
literal("prior285","prior288")
literal("Exact288","Exact291")
literal("5048a7b7b03934f999e1af95cdf31bbcaf943f84debc14abada73bdf28e603a8",spec["artifact"]["sha256"])
literal("b12c0801401178fa3430f0ce68a412aa37253e2f06060d3e6fd0cd130fa7b9e6",sha(core_bytes))
literal("e6f5ed05b0e50c219984975546a579cf6101062e",spec["original"]["head"])
literal("48865196e74f81cfc9cce78ddb312cccd7b5a49eb7842c3af7a3d6b620c2460a",sha(spec_bytes))
numbers={17926018862:17929338815,2941267084:3864514010,173040532:180314958,733457110:740731536,
         168614288:173040532,51984742811:51994212083,160729110362:160759202976,
         288:291,285:288,623:626,620:623,33:30,127:117,576:582,577:583}
pattern=r"\b(?:"+"|".join(map(str,sorted(numbers,reverse=True)))+r")\b"
hits=[]
def number(match):
    before=match.group(0); after=str(numbers[int(before)]); hits.append({"before":before,"after":after}); return after
source=re.sub(pattern,number,source)
stages.append({"kind":"simultaneous_integer_tokens","mapping":{str(k):str(v) for k,v in numbers.items()},"matches":hits})
literal("acceptance[\"accepted_ordinals\"] == [621, 622, 626]", "acceptance[\"accepted_ordinals\"] == [624, 625, 626]")
literal("p196_native624_original624_copy288", "p196_native624_original621_copy288")
literal("P196_Original624_51984742811.zip", "P196_Original624_51994212083.zip")
inverse=source
for stage in reversed(stages):
    if stage["kind"]=="literal": inverse=inverse.replace(stage["after"],stage["before"])
    else:
        inv={v:k for k,v in stage["mapping"].items()}
        reverse_pattern=r"\b(?:"+"|".join(sorted(inv,key=len,reverse=True))+r")\b"
        inverse=re.sub(reverse_pattern,lambda m:inv[m.group(0)],inverse)
assert inverse==old_source,"whole provider inverse"
ast.parse(source)
source_pin=write("copy_original624_selected291.py",source.encode())
write("source_delta.json",encoded({"schema":"p196-copy624-exact-scope-binding-delta/v1",
       "old_source":pin(old_source.encode()),"new_source":source_pin,"stages":stages,
       "whole_inverse_exact":True,"new_functions":0,"native_guard_changes":0,
       "explicit_new_transport_bound":3864514010,"execution":"NOT_EXECUTED"}))
write("README.md",b"# Original624 selected291 byte provider\n\nInactive, hash-bound restoration of exactly291 accepted626 source/object pairs and the previously saved runtime ZIP from original624. Root explicitly authorized the exact3,864,514,010-byte enclosing/expanded bound; all native resource guards remain unchanged. No archive prefix or CRC is claimed before the unique-suffix ZIP-directory binding during a future Root-owned copy. The nested original621 ZIP and original logs are never opened. This preparation performs no provider, proof, original-log or ref action.\n")
print(json.dumps({"source":source_pin,"spec":spec_pin,"pairs":len(selected),"pair_bytes":pair_bytes,"total_bytes":740731536,"stages":len(stages),"inverse":"EXACT","execution":"DATA_ONLY_NO_PROVIDER"}))
