#!/usr/bin/env python3
"""One strict new candidate-coverage proof over exact235 accepted pairs."""
import argparse,hashlib,importlib.util,json,os,pathlib,sys,datetime
ROOT=pathlib.Path(__file__).resolve().parent
MODULE="P196.UniformCapLeftTailDynamics.RootEightWidthEightCandidates"
ENDPOINT="UniformCapLeftTailDynamics.root_eight_width_eight_candidates_cover"
SOURCE_SHA="397b266b742a8643dc5e1afca12e6324454b789491a1838974680ffb8a38991a"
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
p=argparse.ArgumentParser();p.add_argument("--lean",required=True);p.add_argument("--checker",required=True)
a=p.parse_args();lean=pathlib.Path(a.lean).resolve();checker=pathlib.Path(a.checker).resolve()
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
source=builder.ROOT/(MODULE.replace(".","/")+".lean");target=source.with_suffix(".olean")
assert sha(source)==SOURCE_SHA and not target.exists()
proof=ROOT/"candidate_proof";proof.mkdir(exist_ok=False)
receipt={"schema":"p196-native-root8-new-coverage/v1","status":"INCOMPLETE","module":MODULE,
    "source_sha256":SOURCE_SHA,"endpoint":ENDPOINT,"accepted_pairs":235,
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
    assert set(built["axioms"])=={ENDPOINT} and set(built["axioms"][ENDPOINT])<=original.ALLOWED_AXIOMS
    audit=proof/"imported_audit.lean";audit.write_text("import "+MODULE+"\n#print axioms "+ENDPOINT+"\n")
    step=original.run_process(builder,[str(lean),"-j1",str(audit)],proof/"imported_audit.log")
    axioms=original.parse_axioms((proof/"imported_audit.log").read_text())
    receipt["imported_audit"]=step;receipt["axioms"]=axioms
    assert step["exit_code"]==0 and step["error_class"] is None
    assert set(axioms)=={ENDPOINT} and set(axioms[ENDPOINT])<=original.ALLOWED_AXIOMS
    assert sha(source)==SOURCE_SHA and sha(target)==built["olean_sha256"]
    for row in baseline:
        assert sha(builder.ROOT/row["source_relative"])==row["source_sha256"]
        assert sha(builder.ROOT/row["object_relative"])==row["object_sha256"]
    target.chmod(0o444)
    receipt.update(status="PASSED",object_sha256=sha(target),new_objects_checked=1,new_endpoint_audits=1)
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
