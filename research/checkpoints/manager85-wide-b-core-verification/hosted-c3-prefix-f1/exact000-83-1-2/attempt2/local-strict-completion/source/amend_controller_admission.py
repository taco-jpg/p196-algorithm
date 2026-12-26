#!/usr/bin/env python3
"""Explicit metadata-only controller amendment. Original DATA receipts remain immutable history."""
import sys
sys.dont_write_bytecode=True
import argparse,copy,hashlib,importlib.util,os,time
from pathlib import Path
HERE=Path(__file__).resolve().parent
DATA_SHA="0a3417a93ea5d0232230d54fad705f257771a139aa0e6d169faf2b54df116f25"
OLD_CONTROLLER={"bytes":11909,"sha256":"c7ae45a697b72aa877ba6ca61915b93cab2eb70bad462b71a32c8a42895c484b","git_blob":"03493e80c014f6bab86f5eddf5028be908a888c9"}
NEW_CONTROLLER={"bytes":12079,"sha256":"1fe4478d00e63a7a65c92390a31643351ff16e4c953678b7b1e384b3ce39f765","git_blob":"bc1875cd6e1de59e963dbc8b097fc52fb556f5c8"}
DELTA_SHA="062373fc24eccc4df5b3e1fd331e1c64e92367f4d4d21d6aea6870ace622f3c5"
def helper():
 path=HERE/"audit_only_data.py"
 if path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest()!=DATA_SHA:raise ValueError("Exact unchanged DATA helper")
 spec=importlib.util.spec_from_file_location("amendment_data",path)
 m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
D=helper()
def derive(old_raw,guard_raw,input_raw,runtime_raw,controller_raw,delta_raw,root,host):
 old,guard=D.loads(old_raw),D.loads(guard_raw);p=D.plan()
 D.need(D.pin(controller_raw)==NEW_CONTROLLER,"EXACT_EXPORT_CORRECTED_CONTROLLER")
 D.need(D.sha(delta_raw)==DELTA_SHA,"EXACT_REVIEWED_EXPORT_ONLY_DELTA")
 delta=D.loads(delta_raw)
 D.need(len(delta["changes"])==2 and {x["path"] for x in delta["changes"]}==
        {"audit_only_executor.py","UNBOUND_AUTHORIZATION.json"} and delta["actual_full_inverse_passed"] is True,
        "ONLY_CONTROLLER_TEMPLATE_EXPORT_DELTA")
 c=next(x for x in delta["changes"] if x["path"]=="audit_only_executor.py")
 D.need(D.pin(c["before"]["utf8"].encode())==OLD_CONTROLLER and
        D.pin(c["after"]["utf8"].encode())==NEW_CONTROLLER and c["after"]["utf8"].encode()==controller_raw,
        "WHOLE_SOURCE_PREIMAGE_POSTIMAGE")
 inverse=controller_raw.decode()
 for r in reversed(delta["replacements"]):
  D.need(inverse.count(r["after"])==r["count"]==1,"EXACT_EXPORT_INVERSE_COUNT")
  inverse=inverse.replace(r["after"],r["before"],1)
 D.need(inverse==c["before"]["utf8"],"WHOLE_EXPORT_INVERSE")
 D.need(old["schema"]=="exact000-audit-only-host-admission-v1" and old["status"]=="EXACT83_SAME_OBJECT_RUNTIME_DATA_READY"
        and old["controller"]==OLD_CONTROLLER and old["restore_root"]==str(root) and old["actual_executor"]==host
        and old["fixed_plan_sha256"]==D.PLAN_SHA and old["scope_sha256"]==p["scope_sha256"]
        and old["native_calls"]==old["source_compilations"]==old["official_replays"]==0 and old["acceptance"] is None,
        "EXACT_ORIGINAL_DATA_ADMISSION")
 D.need(D.pin(input_raw)==old["input_snapshot"] and D.pin(runtime_raw)==old["runtime_snapshot"],
        "UNCHANGED_COMPLETE_RECORDED_SNAPSHOT_IDENTITIES")
 inputs,runtime=D.loads(input_raw),D.loads(runtime_raw)
 D.need(inputs["count"]==170 and inputs["bytes"]==44899583 and inputs["scope_sha256"]==p["scope_sha256"]
        and runtime["regular_files"]==1492 and runtime["symlink_count"]==12
        and runtime["runtime_parent"]==old["runtime_parent"],"ORIGINAL_SNAPSHOT_SCOPE")
 D.need(guard["schema"]=="exact000-audit-only-executed-data-guards-v1" and guard["status"]=="PASS_ACTUAL_DATA_ONLY"
        and guard["failed_checks"]==0 and guard["host_admission_sha256"]==D.sha(D.canonical(old))
        and guard["checks"]=={"original_archive":1,"original_parts":11 if old["archive_route"]=="retained_parts" else 0,
                             "selected_files":170,"runtime_files":1492,"runtime_links":12}
        and guard["native_methods_called"]==[],"EXACT_ORIGINAL_DATA_GUARD")
 provenance={"schema":"exact000-audit-only-controller-binding-amendment-v1",
   "kind":"METADATA_ONLY_AFTER_REVIEWED_EXPORT_PARENT_CORRECTION",
   "original_host_admission":D.pin(old_raw),"original_guard_result":D.pin(guard_raw),
   "original_host_history_path":"HOST_ADMISSION.original759410.json",
   "original_guard_history_path":"GUARD_RESULT.original759410.json",
   "old_controller":OLD_CONTROLLER,"new_controller":NEW_CONTROLLER,"source_delta":D.pin(delta_raw),
   "recorded_input_snapshot":D.pin(input_raw),"recorded_runtime_snapshot":D.pin(runtime_raw),
   "snapshot_byte_identities_unchanged":True,"input_or_runtime_files_rehashed_by_amendment":False,
   "native_executor_requires_full170_and1492_rehash_before_authority":True,
   "old_materializer_did_not_admit_new_controller":True,
   "fresh_claim_census_grant_inferred":False,"native_calls":0}
 new=copy.deepcopy(old);new["controller"]=NEW_CONTROLLER;new["controller_binding_amendment"]=provenance
 fresh_guard=copy.deepcopy(guard);fresh_guard["host_admission_sha256"]=D.sha(D.canonical(new))
 fresh_guard["controller_binding_amendment_sha256"]=D.sha(D.canonical(provenance))
 fresh_guard["checks_reused_from_original_data_guard"]=D.pin(guard_raw)
 fresh_guard["controller_metadata_amended"]=True
 return new,fresh_guard,provenance

def amend(root,expected_admission,expected_guard,delta_path):
 root=D.no_link_parents(Path(root),include_leaf=True)
 old_path,guard_path=D.inside(root,"HOST_ADMISSION.json"),D.inside(root,"GUARD_RESULT.json")
 old_raw,guard_raw=D.regular(old_path,8*D.MIB),D.regular(guard_path,2*D.MIB)
 D.need(D.sha(old_raw)==expected_admission and D.sha(guard_raw)==expected_guard,"EXACT_CALLER_PINNED_ORIGINAL_RECEIPTS")
 input_raw=D.regular(D.inside(root,"INPUT_SNAPSHOT.json"),8*D.MIB)
 runtime_raw=D.regular(D.inside(root,"RUNTIME_SNAPSHOT.json"),8*D.MIB)
 controller_raw=D.regular(HERE/"audit_only_executor.py",128*D.MIB)
 delta_raw=D.regular(Path(delta_path),2*D.MIB)
 u=os.uname();host={"sysname":u.sysname,"nodename":u.nodename,"release":u.release,"machine":u.machine,"uid":os.getuid(),"gid":os.getgid()}
 new,guard,provenance=derive(old_raw,guard_raw,input_raw,runtime_raw,controller_raw,delta_raw,root,host)
 hist_host=D.inside(root,"HOST_ADMISSION.original759410.json")
 hist_guard=D.inside(root,"GUARD_RESULT.original759410.json")
 amendment=D.inside(root,"CONTROLLER_BINDING_AMENDMENT.json")
 for path in (hist_host,hist_guard,amendment):
  D.need(not path.exists() and not path.is_symlink(),"AMENDMENT_ONCE_ONLY_FRESH_HISTORY")
 D.write_fresh(hist_host,old_raw);D.write_fresh(hist_guard,guard_raw)
 D.need(D.regular(hist_host,8*D.MIB)==old_raw and D.regular(hist_guard,2*D.MIB)==guard_raw
        and D.regular(old_path,8*D.MIB)==old_raw and D.regular(guard_path,2*D.MIB)==guard_raw,
        "HISTORY_AND_CURRENT_LITERAL_READBACK")
 D.write_fresh(amendment,D.canonical(provenance))
 old_path.unlink();guard_path.unlink()
 D.write_fresh(old_path,D.canonical(new));D.write_fresh(guard_path,D.canonical(guard))
 D.need(D.regular(old_path,8*D.MIB)==D.canonical(new) and D.regular(guard_path,2*D.MIB)==D.canonical(guard),
        "NEW_CONTROLLER_BINDING_LITERAL_READBACK")
 return {"schema":"exact000-audit-only-controller-amendment-result-v1","status":"METADATA_BINDING_AMENDED_NO_NATIVE",
         "old_host":D.pin(old_raw),"old_guard":D.pin(guard_raw),"new_host":D.pin(D.canonical(new)),
         "new_guard":D.pin(D.canonical(guard)),"amendment":D.pin(D.canonical(provenance)),
         "native_calls":0,"acceptance":None}
def main():
 p=argparse.ArgumentParser();p.add_argument("--restore-root",required=True)
 p.add_argument("--expected-admission",required=True);p.add_argument("--expected-guard",required=True)
 p.add_argument("--delta",required=True);a=p.parse_args();D.data_limits()
 sys.stdout.buffer.write(D.canonical(amend(a.restore_root,a.expected_admission,a.expected_guard,a.delta)))
if __name__=="__main__":main()
