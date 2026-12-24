#!/usr/bin/env python3
"""Strict continuation proofs over exact235 plus pinned new dependency receipts."""
import argparse,hashlib,importlib.util,json,os,pathlib,sys,datetime
ROOT=pathlib.Path(__file__).resolve().parent
TARGETS={
 "rejection":{"module":"P196.UniformCapLeftTailDynamics.RootEightWidthEightRejections",
   "source_sha256":"028a319b31d4f9e830855335ce3144606f5f996f049efca25e7b58e1ed90de49","directory":"width8_rejection_proof",
   "endpoints":["UniformCapLeftTailDynamics.returning_left_root_eight_width_eight_candidate_rejected"],
   "requires":["candidate_proof"]},
 "composition":{"module":"P196.UniformCapLeftTailDynamics.RootEightWidthNine",
   "source_sha256":"055e3a97ef6f091ad633c37384c1f2df39252b97db22ecd25ec897d792e317de","directory":"width9_composition_proof",
   "endpoints":["UniformCapLeftTailDynamics.returning_left_root_eight_width_ge_nine",
    "UniformCapLeftTailDynamics.checked_left_root_eight_width_ge_nine",
    "UniformCapLeftTailDynamics.returning_left_suffix_w62_width_ge_nine",
    "UniformCapLeftTailDynamics.checked_left_suffix_w62_width_ge_nine"],
   "requires":["candidate_proof","width8_rejection_proof"]}
}
BUILD_SHA="28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00"
ORIGINAL_SHA="09f1e888ebbe9944a0f15f5961e22e12b5bcad1da23cf5fd097fd32d100e5221"
LEAN_SHA="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
def sha(p): return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def load(p,want,name):
    assert sha(p)==want,str(p)
    s=importlib.util.spec_from_file_location(name,p);m=importlib.util.module_from_spec(s)
    old=sys.argv
    try:
        sys.argv=[str(p)];s.loader.exec_module(m)
    finally: sys.argv=old
    return m
p=argparse.ArgumentParser();p.add_argument("--lean",required=True);p.add_argument("--checker",required=True);p.add_argument("--target",choices=list(TARGETS),required=True)
a=p.parse_args();chosen=TARGETS[a.target];MODULE=chosen["module"];SOURCE_SHA=chosen["source_sha256"];ENDPOINTS=chosen["endpoints"];lean=pathlib.Path(a.lean).resolve();checker=pathlib.Path(a.checker).resolve()
assert sha(lean)==LEAN_SHA and sha(checker)==CHECKER_SHA
original=load(ROOT/"original_runner.py",ORIGINAL_SHA,"root8_original")
builder=load(ROOT/"build.py",BUILD_SHA,"root8_strict_builder")
builder.ROOT=ROOT/"lean";builder.LEAN=lean;builder.CHECKER=checker
builder.ENV=dict(os.environ,LEAN_PATH=str(builder.ROOT),LEAN_SYSROOT=str(lean.parent.parent),LEAN_NUM_THREADS="1")
baseline_raw=(ROOT/"accepted235.json").read_bytes()
assert hashlib.sha256(baseline_raw).hexdigest()=="f2a628135df09649756aae6dca000d999f6c0e6e42ba2e2a2d490617ae82640d"
baseline=json.loads(baseline_raw)
assert len(baseline)==235
for row in baseline:
    assert sha(builder.ROOT/row["source_relative"])==row["source_sha256"]
    assert sha(builder.ROOT/row["object_relative"])==row["object_sha256"]
dependencies=[]
for name in chosen["requires"]:
    path=ROOT/name/"receipt.json";r=json.loads(path.read_text())
    assert r["status"]=="PASSED",name
    module=r["module"];source_path=builder.ROOT/(module.replace(".","/")+".lean")
    assert sha(source_path)==r["source_sha256"] and sha(source_path.with_suffix(".olean"))==r["object_sha256"]
    dependencies.append({"receipt":str(path),"receipt_sha256":sha(path),"module":module,"source_sha256":r["source_sha256"],"object_sha256":r["object_sha256"]})
source=builder.ROOT/(MODULE.replace(".","/")+".lean");target=source.with_suffix(".olean")
assert sha(source)==SOURCE_SHA and not target.exists()
proof=ROOT/chosen["directory"];proof.mkdir(exist_ok=False)
receipt={"schema":"p196-native-root8-new-coverage/v1","status":"INCOMPLETE","module":MODULE,
    "source_sha256":SOURCE_SHA,"endpoints":ENDPOINTS,"reused_new_dependencies":dependencies,"accepted_pairs":235,
    "accepted_manifest_sha256":hashlib.sha256(baseline_raw).hexdigest(),
    "old_compilations":0,"old_replays":0,"lean_sha256":LEAN_SHA,"checker_sha256":CHECKER_SHA,
    "p196_decided":False}
original.atomic_json(proof/"receipt.json",receipt)
try:
    builder.build(MODULE)
    latest=json.loads((builder.ROOT/"verification"/MODULE.replace(".","_")/"latest.json").read_text())
    bpath=pathlib.Path(latest["receipt"]);built=json.loads(bpath.read_text())
    receipt["builder_receipt"]=str(bpath);receipt["builder_receipt_sha256"]=sha(bpath)
    assert built["passed"] and built["source_unchanged"] and built["source_sha256"]==SOURCE_SHA
    assert built["module"]==MODULE and built["olean_sha256"]==sha(target)
    assert [x["name"] for x in built["steps"]]==["compile","official_kernel_replay"]
    assert all(x["exit_code"]==0 for x in built["steps"])
    assert set(built["axioms"])==set(ENDPOINTS) and all(set(xs)<=original.ALLOWED_AXIOMS for xs in built["axioms"].values())
    audit=proof/"imported_audit.lean";audit.write_text("import "+MODULE+"\n"+"".join("#print axioms "+e+"\n" for e in ENDPOINTS))
    step=original.run_process(builder,[str(lean),"-j1",str(audit)],proof/"imported_audit.log")
    axioms=original.parse_axioms((proof/"imported_audit.log").read_text())
    receipt["imported_audit"]=step;receipt["axioms"]=axioms
    assert step["exit_code"]==0 and step["error_class"] is None
    assert set(axioms)==set(ENDPOINTS) and all(set(xs)<=original.ALLOWED_AXIOMS for xs in axioms.values())
    assert sha(source)==SOURCE_SHA and sha(target)==built["olean_sha256"]
    for row in baseline:
        assert sha(builder.ROOT/row["source_relative"])==row["source_sha256"]
        assert sha(builder.ROOT/row["object_relative"])==row["object_sha256"]
    for d in dependencies:
        path=builder.ROOT/(d["module"].replace(".","/")+".lean")
        assert sha(path)==d["source_sha256"] and sha(path.with_suffix(".olean"))==d["object_sha256"]
    target.chmod(0o444)
    receipt.update(status="PASSED",object_sha256=sha(target),new_objects_checked=1,new_endpoint_audits=len(ENDPOINTS))
except BaseException as exc:
    receipt.update(status="FAILED_NOT_ACCEPTED",error_class=type(exc).__name__,error=str(exc))
    candidates=sorted((builder.ROOT/"verification"/MODULE.replace(".","_")).glob("*/receipt.json"))
    if candidates:
        bpath=candidates[-1];receipt["builder_receipt"]=str(bpath);receipt["builder_receipt_sha256"]=sha(bpath)
    if target.exists():
        quarantine=proof/"quarantine.olean";target.rename(quarantine);receipt["quarantine_sha256"]=sha(quarantine)
    original.atomic_json(proof/"receipt.json",receipt)
    print(json.dumps(receipt),flush=True)
    raise
original.atomic_json(proof/"receipt.json",receipt)
print(json.dumps(receipt),flush=True)
