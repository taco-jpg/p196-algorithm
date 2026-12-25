#!/usr/bin/env python3
"""Assemble an inactive original2/3 audit-only salvage packet. No gate is run."""
from pathlib import Path
import ast, copy, difflib, hashlib, json, re, runpy, sys
import yaml

ROOT=Path("research/checkpoints/serotine8-nongrowth-20261224")
BASE=ROOT/"standalone_oddblock_retry_staging"
DEST=ROOT/"standalone_oddblock_salvage_staging"
PACKET=DEST/"packet"
def identity(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def install(path,raw):
    path.parent.mkdir(parents=True,exist_ok=True)
    assert not path.exists() or path.read_bytes()==raw, str(path)
    if not path.exists():path.write_bytes(raw)
def save(name,obj):
    raw=(json.dumps(obj,sort_keys=True,indent=2,ensure_ascii=False)+"\n").encode()
    install(DEST/name,raw)
    return identity(raw)
def main():
    prepared=json.loads(sys.argv[1])
    original_control_bytes=(BASE/"packet/control.json").read_bytes()
    assert hashlib.sha256(original_control_bytes).hexdigest()=="8e1658443424b06ddeb32d5fa4454caeeabb188716a5726b6519b3a9f53661bd"
    baseline=json.loads(original_control_bytes)
    c=prepared["control"]
    targets={t["source_path"] for t in c["targets"]}
    copied=[]
    for name,pin in baseline["packet_files"].items():
        if name in ("gate.py","publish_receipt.py","ImportedExpandedAudit.lean"):continue
        if name.startswith("sources/") and name not in targets:continue
        raw=(BASE/"packet"/name).read_bytes()
        assert identity(raw)==pin, name
        install(PACKET/name,raw);copied.append(name)
    for name,key in [("gate.py","gate"),("publish_receipt.py","publisher"),
                     ("ImportedExpandedAudit.lean","audit"),
                     ("provenance/OriginalFourEndpointAudit.lean.txt","original_audit")]:
        install(PACKET/name,prepared[key].encode())
    assert identity(prepared["original_audit"].encode())=={
        k:c["original_full_audit"][k] for k in ("bytes","sha256","git_blob")}
    c["audit"].update(identity(prepared["audit"].encode()))
    c["packet_files"]={p.relative_to(PACKET).as_posix():identity(p.read_bytes())
                       for p in sorted(PACKET.rglob("*")) if p.is_file() and p.name!="control.json"}
    control_bytes=(json.dumps(c,sort_keys=True,indent=2,ensure_ascii=False)+"\n").encode()
    install(PACKET/"control.json",control_bytes)
    control_pin=identity(control_bytes)
    workflow=prepared["workflow"].replace("__CONTROL_SHA256__",control_pin["sha256"])
    assert "__CONTROL_SHA256__" not in workflow
    install(DEST/"workflow.yml",workflow.encode())
    install(DEST/"pre_release/control.json",control_bytes)
    install(DEST/"pre_release/workflow.yml",workflow.encode())
    protected=["toolchain","checker_commit","runtime","runtime_hydration","limits",
        "old_compilations_allowed","old_replays_allowed","publish_to_main",
        "canonical_verifier_or_policy_changes","original_module_count",
        "prior_accepted_receipt_commit","prior_accepted_source_commit",
        "original_archives","partial_target_reuse"]
    assert all(c[k]==baseline[k] for k in protected)
    assert c["root_review"]["approved"] is False
    assert c["required_source_ancestor"]=="b4a1d2e1f1708ed614ebda9b34455054f74a5119"
    assert c["new_module_count"]==len(c["targets"])==2 and c["new_endpoint_count"]==3
    assert c["fresh_module_count"]==c["fresh_compiles"]==c["fresh_replays"]==0
    assert c["planned_native_processes"]==1 and c["partial_reused_module_count"]==2
    for old,new in zip(baseline["targets"][:2],c["targets"]):
        assert {k:v for k,v in old.items() if k!="verification_status"}=={k:v for k,v in new.items() if k!="verification_status"}
        assert (PACKET/new["source_path"]).read_bytes()==(BASE/"packet"/old["source_path"]).read_bytes()
    parsed=[]
    for name in ("gate.py","publish_receipt.py","helpers/successor_gate.py",
                 "helpers/lean_source.py","helpers/consumer_runtime_hydrate.py"):
        ast.parse((PACKET/name).read_text(),filename=name);parsed.append(name)
    gate=ast.parse(prepared["gate"])
    native_calls=[node.args[0].value for node in ast.walk(gate)
        if isinstance(node,ast.Call) and isinstance(node.func,ast.Attribute)
        and isinstance(node.func.value,ast.Name) and node.func.value.id=="h"
        and node.func.attr=="run_stage" and node.args and isinstance(node.args[0],ast.Constant)]
    assert native_calls==["audit"],native_calls
    defs=[n for n in gate.body if isinstance(n,ast.FunctionDef) and n.name in ("require","select_three_type_audit")]
    namespace={}
    exec(compile(ast.Module(body=defs,type_ignores=[]),"<pure-audit-selection>","exec"),namespace)
    assert namespace["select_three_type_audit"](prepared["original_audit"].encode())==prepared["audit"].encode()
    policy=runpy.run_path(str(PACKET/"helpers/lean_source.py"))
    audit_clean=policy["strip"](prepared["audit"])
    eps=[e for t in c["targets"] for e in t["endpoints"]]
    assert eps==c["audit"]["endpoints"]==baseline["audit"]["endpoints"][:3]
    assert policy["imports"](prepared["audit"])==[t["module"] for t in c["targets"]]
    assert len(re.findall(r"(?m)^example\b",audit_clean))==3
    assert re.findall(r"(?m)^#print axioms (\S+)$",audit_clean)==eps
    assert not list(policy["banned_matches"](audit_clean)) and not list(policy["meta_matches"](audit_clean))
    for t in c["targets"]:
        text=(PACKET/t["source_path"]).read_text();clean=policy["strip"](text)
        assert policy["imports"](text)==t["imports"]
        assert not list(policy["banned_matches"](clean)) and not list(policy["meta_matches"](clean))
    wf=yaml.safe_load(workflow);oldwf=yaml.safe_load((BASE/"workflow.yml").read_text())
    for k in ("permissions","concurrency"):
        assert wf[k]==oldwf[k]
    assert wf["jobs"]["verify"]["timeout-minutes"]==oldwf["jobs"]["verify"]["timeout-minutes"]
    assert wf["jobs"]["verify"]["env"]["LEAN_NUM_THREADS"]=="1"
    embedded=0
    for step in wf["jobs"]["verify"]["steps"]:
        m=re.search(r"python3 - <<'PY'\n(.*?)\nPY",step.get("run",""),re.S)
        if m:ast.parse(m[1]);embedded+=1
    assert not (DEST/"preflight").exists()
    audit_selection={
        "schema":"p196-oddblock-salvage-verbatim-audit-selection-v1",
        "original_full_audit":identity(prepared["original_audit"].encode()),
        "selected_audit":identity(prepared["audit"].encode()),
        "retained_endpoints":eps,"retained_complete_type_count":3,
        "retained_complete_types_byte_identical":True,
        "removals_only":["Witness import line","Final literal-witness example","Final witness axiom-print line"],
        "removed_module":"P196.Direct196Nongrowth.Original1110OddBlockWitness",
        "historical_header_comments_retained_verbatim":True,
        "original_full_four_cohort_accepted":False,
        "qualification":"The historical header still describes its original four-type source. The selected mathematical scope is exactly the three retained examples. Original full-four bytes remain provenance; no witness object or proof is needed."
    }
    save("audit_selection.json",audit_selection)
    changes={k:{"baseline":baseline.get(k),"candidate":c.get(k)}
             for k in sorted(set(baseline)|set(c)) if baseline.get(k)!=c.get(k)}
    save("control_delta.json",{"schema":"p196-oddblock-salvage-control-delta-v1",
                              "protected_fields_unchanged":protected,"changes":changes})
    scope="".join("".join(difflib.unified_diff((BASE/name).read_text().splitlines(True),
                     (DEST/name).read_text().splitlines(True),fromfile="selective_retry/"+name,
                     tofile="inactive_salvage/"+name))
                     for name in ["packet/gate.py","packet/publish_receipt.py","workflow.yml"])
    install(DEST/"controller_scope_diff.patch",scope.encode())
    full_scope=scope+"".join(difflib.unified_diff(original_control_bytes.decode().splitlines(True),
                    control_bytes.decode().splitlines(True),fromfile="selective_retry/packet/control.json",
                    tofile="inactive_salvage/packet/control.json"))
    install(DEST/"controller_full_scope_diff.patch",full_scope.encode())
    install(DEST/"audit_subset_diff.patch","".join(difflib.unified_diff(
        prepared["original_audit"].splitlines(True),prepared["audit"].splitlines(True),
        fromfile="original_c6734f1d_full4_audit",tofile="inactive_exact_first3_types")).encode())
    dependency_names=[n for n in copied if not n.startswith("sources/")]
    original86_names=[n for n in dependency_names if not n.startswith("bundles/original_partial/")]
    assert len(dependency_names)==19 and len(original86_names)==17
    dm=json.loads((PACKET/"dependency_manifest.json").read_text())
    assert len(dm["module_bindings"])==86
    assert sum(bool(r.get("trace_path")) for r in dm["module_bindings"])==75
    assert sum(not r.get("trace_path") for r in dm["module_bindings"])==11
    inventory={"schema":"p196-oddblock-salvage-inactive-packet-inventory-v1",
        "packet_files":{**c["packet_files"],"control.json":control_pin},
        "workflow":identity(workflow.encode()),"root_release_approved":False,
        "original86_dependency_files_unchanged":original86_names,
        "original_partial_provenance_files_unchanged":[n for n in dependency_names if n not in original86_names],
        "source_files_unchanged":[t["source_path"] for t in c["targets"]],
        "no_preparation_run":True,"native_processes":0}
    save("packet_inventory.json",inventory)
    save("assembly_review.json",{
        "schema":"p196-oddblock-salvage-source-only-assembly-review-v1",
        "status":"INACTIVE_METADATA_CHECKS_PASS_INDEPENDENT_REVIEW_PENDING",
        "scope":{"modules":2,"endpoints":3,"fresh_compiles":0,"fresh_replays":0,
                 "planned_fresh_audits":1,"planned_native_processes":1,
                 "original86":86,"original_source_object_entries":172,
                 "original_partial_products_reused":2},
        "control":control_pin,"gate":identity(prepared["gate"].encode()),
        "publisher":identity(prepared["publisher"].encode()),
        "workflow":identity(workflow.encode()),"audit":identity(prepared["audit"].encode()),
        "protected_fields_unchanged":protected,"immutable_original86_files":17,
        "immutable_original_partial_files":2,"native_stage_calls":native_calls,
        "python_files_ast_parsed":parsed,"workflow_yaml_parsed":True,
        "embedded_python_blocks_ast_parsed":embedded,
        "retained_full_type_bytes_exact":True,"failed_witness_target_excluded":True,
        "historical_full4_provenance_retained":True,"no_synthetic_traces":True,
        "root_review_approved":False,"preparation_invocations":0,"native_processes":0,
        "remote_mutations":0,"active_workflow_changed":False,
        "qualification":"Data-only assembly and source/metadata checks. This is not a preparation receipt, independent review, or native audit acceptance."
    })
    save("original_archives.json",{"schema":"p196-oddblock-salvage-original-inputs-v1",
        "original86_archives":c["original_archives"],
        "original_two_product_archive":c["partial_target_reuse"],
        "no_new_archive_or_trace_created":True})
    save("readiness.json",{"schema":"p196-oddblock-salvage-inactive-readiness-v1",
        "status":"READY_FOR_INDEPENDENT_REVIEW_NO_PREPARATION_OR_NATIVE",
        "required_source_ancestor":c["required_source_ancestor"],
        "control":control_pin,"workflow":identity(workflow.encode()),
        "newly_audited_product_count":2,"endpoint_count":3,
        "fresh_compiles":0,"fresh_replays":0,"planned_native_processes":1,
        "original86_unchanged":True,"original_two_products_reused":True,
        "root_release_approved":False,"preparation_invocations":0,
        "actual_preparation_receipt":None,"native_processes":0,
        "workflow_activated":False,"remote_mutations":0,"original_full_four_cohort_accepted":False,
        "note":"No preflight output was created. Original failed witness and diagnostic refactor stay outside the Lean target/import closure."})
    print(json.dumps({"directory":str(DEST),"control":control_pin,
        "gate":identity(prepared["gate"].encode()),"publisher":identity(prepared["publisher"].encode()),
        "workflow":identity(workflow.encode()),"audit":identity(prepared["audit"].encode()),
        "packet_files":len(c["packet_files"])+1,"pinned_files":len(c["packet_files"]),
        "original86_files_unchanged":len(original86_names),"original_partial_files_unchanged":2,
        "preparation_invocations":0,"native_processes":0},indent=2))
if __name__=="__main__":main()
