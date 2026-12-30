#!/usr/bin/env python3
"""Prepare the new NineEighteen candidate from already restored exact parents.
No network, codec, proof invocation, accepted rebuild, or parent replay.
Root owns the separate hosted workflow and subsequent fresh proof stages.
"""
import argparse, hashlib, json, stat
from pathlib import Path

def pin(data):
    return {"blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(),
            "sha256":hashlib.sha256(data).hexdigest(),"bytes":len(data)}
def save(path,body):
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():
        assert path.read_bytes()==body, "Conflicting existing file: "+str(path)
    else:
        path.write_bytes(body)
def js(obj):
    return (json.dumps(obj,indent=2)+"\n").encode()
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--root",required=True)
    ap.add_argument("--recovery",required=True)
    ap.add_argument("--source",required=True)
    ap.add_argument("--driver",required=True)
    ap.add_argument("--lean",required=True)
    ap.add_argument("--checker",required=True)
    args=ap.parse_args()
    root=Path(args.root).resolve()
    recovery_path=Path(args.recovery)
    recovery_bytes=recovery_path.read_bytes()
    recovery=json.loads(recovery_bytes)
    assert recovery["schema"]=="p196.NineEighteen158.UnexecutedHostRecovery.v1"
    assert recovery["native_attempts_started"]==0
    assert recovery["expected_input_pairs"]==8 and recovery["expected_input_members"]==16
    assert len(recovery["rows"])==8 and len(recovery["endpoints"])==10
    assert len(recovery["project_edges"])==8 and len(recovery["standard_edges"])==1
    assert not (root/"attempt001").exists(), "A new attempt must not overwrite an existing stage."
    source=Path(args.source).read_bytes()
    driver=Path(args.driver).read_bytes()
    assert pin(source)==recovery["candidate_source"]
    assert pin(driver)==recovery["driver"]
    closure=json.loads(json.dumps(recovery))
    evidence=[]
    for row in closure["rows"]:
        for kind,suffix,prefix in [("source",".lean","accepted/sources"),("object",".olean","lib")]:
            path=root/prefix/(row["module"].replace(".","/")+suffix)
            assert not path.is_symlink(),path
            data=path.read_bytes()
            assert pin(data)==row[kind], (row["module"],kind)
            st=path.stat()
            assert stat.S_IMODE(st.st_mode)==0o444 and st.st_nlink==1, path
            row["prior_"+kind+"_locator"]=row.get(kind+"_path")
            row[kind+"_path"]=str(path)
            evidence.append({"module":row["module"],"kind":kind,"pin":pin(data),
                             "path":str(path),"mode":"0444","links":1,"symlink":False})
    for role,path_text in [("compiler",args.lean),("checker",args.checker)]:
        path=Path(path_text).resolve()
        assert hashlib.sha256(path.read_bytes()).hexdigest()==recovery[role]["sha256"],role
        closure[role]["prior_path"]=closure[role]["path"]
        closure[role]["path"]=str(path)
    assert closure["limits"]=={"cpu_seconds":1200,"wall_seconds":1210,
                              "address_space_bytes":8589934592,"threads":1}
    closure["schema"]="p196.NineEighteen158.HostedExactInputClosure.v1"
    closure["status"]="INPUTS_VERIFIED_CANDIDATE_NOT_EXECUTED"
    closure["source_preparation_identity"]=pin(recovery_bytes)
    closure["hosted_root"]=str(root)
    candidate_path=root/"sources"/(recovery["module"].replace(".","/")+".lean")
    save(candidate_path,source);candidate_path.chmod(0o444)
    save(root/"run_gate.py",driver);(root/"run_gate.py").chmod(0o444)
    save(root/"reports/import-closure.json",js(closure))
    save(root/"reports/current-endpoints.json",js(recovery["endpoints"]))
    report={"schema":"p196.NineEighteen158.HostedPreparationReceipt.v1",
            "status":"PASS_EXACT16_INPUTS_CANDIDATE_NOT_EXECUTED",
            "source":pin(source),"driver":pin(driver),"recovery":pin(recovery_bytes),
            "prepared_closure":pin(js(closure)),"input_members":evidence,
            "compiler":closure["compiler"],"checker":closure["checker"],
            "limits":closure["limits"],"proof_invocations":0,"accepted_rebuilds":0,
            "parent_replays":0,"object_codecs":0,
            "next_commands":[["python3",str(root/"run_gate.py"),"1"],
                             ["python3",str(root/"run_gate.py"),"1","--finish"]],
            "next_command_scope":"Root may run the new strict stage once, then only on its exact successful object run --finish. Local native concurrency requires the shared heavy lock; hosted concurrency is serialized by the workflow."}
    save(root/"reports/preparation-receipt.json",js(report))
    print(json.dumps({"status":report["status"],"source":report["source"],
                      "prepared_closure":report["prepared_closure"],"inputs":len(evidence)}))
if __name__=="__main__":
    main()
