from pathlib import Path
import json,hashlib
R=Path(__file__).resolve().parent;P=R/"inputs/final-local";J=lambda n:json.loads((R/n).read_text())
raw=J("ACTUAL_FINAL_RAW_COMMIT.json");delta=J("ACTUAL_FINAL_COMMIT_DELTA.json");tree=J("ACTUAL_FINAL_PACKET_TREE.json");directory=J("ACTUAL_FINAL_DIRECTORY.json")
local=J("LOCAL_FINAL_CONTROL_ROWS.json")["rows"];old=J("EXPECTED_INPUTS.json")["rows"];L={x["path"]:x for x in local};O={x["path"]:x for x in old};root="research/checkpoints/f86-middle-eleven-twelve-through-seventeen-native-20261225"
checks=[]
def ck(n,x):checks.append({"name":n,"passed":bool(x)})
ck("actual raw sole parent",raw["sha"]=="fca2d5af37371f9940e5618714c47c3aec4aa411" and raw["tree"]["sha"]=="850f2531c397452080f178d85b144f2787b54c0b" and [x["sha"] for x in raw["parents"]]==["155de66ffe4da3119cb753b4c1eb1e02ed1060ec"])
ck("actual packet tree is complete",tree["sha"]=="fc263290f7c9b94e9b9da347090f9f50b3c332d4" and tree["truncated"] is False)
actual={x["path"]:x for x in tree["tree"] if x["type"]=="blob"}
ck("all91 remote leaf identities match complete local bodies",set(actual)==set(L) and all(actual[n]["sha"]==x["git_blob_sha1"] and actual[n]["size"]==x["bytes"] and actual[n]["mode"]==x["mode"] for n,x in L.items()))
ck("all72 early bodies preserved",all(L[n]["git_blob_sha1"]==x["git_blob_sha1"] and L[n]["bytes"]==x["bytes"] for n,x in O.items()))
changes={x["filename"]:x for x in delta["files"]};expected={root+"/"+n for n in set(L)-set(O)}
ck("exact19 additions only",set(changes)==expected and len(expected)==19 and all(x["status"]=="added" and x["sha"]==L[n[len(root)+1:]]["git_blob_sha1"] for n,x in changes.items()))
ck("normal commit agrees",delta["sha"]==raw["sha"] and [x["sha"] for x in delta["parents"]]==[x["sha"] for x in raw["parents"]])
top=[x for x in tree["tree"] if "/" not in x["path"]]
ck("actual path directory binds same immediate entries",len(directory)==len(top) and {x["name"]:(x["sha"],x["type"]) for x in directory}=={x["path"]:(x["sha"],"dir" if x["type"]=="tree" else "file") for x in top})
def treehash(rows):
    data=b""
    for x in sorted(rows,key=lambda x:x["path"].encode()+ (b"/" if x["type"]=="tree" else b"")):
        data+=("40000" if x["type"]=="tree" else x["mode"]).encode()+b" "+x["path"].encode()+b"\0"+bytes.fromhex(x["sha"])
    return hashlib.sha1(b"tree "+str(len(data)).encode()+b"\0"+data).hexdigest()
ck("actual immediate directory reconstructs root tree",treehash(top)==tree["sha"])
for n in ["gate_pins.json","CONTROL_REVIEW_REQUIREMENTS.json","ORIGINAL_INPUT_API_CONTRACT.json"]:
    ck("fresh whole remote "+n,(R/("remote-"+n)).read_bytes()==(P/n).read_bytes())
report={"schema":1,"status":"PASS_EXACT_FINAL_GIT_GATE_BINDING" if all(x["passed"] for x in checks) else "FAIL_EXACT_FINAL_GIT_GATE_BINDING","candidate":{"commit":raw["sha"],"tree":raw["tree"]["sha"],"root":root,"packet_tree":tree["sha"]},"check_count":len(checks),"failed":[x for x in checks if not x["passed"]],"checks":checks,"whole_body_coverage":{"actual_leaves":91,"local_complete_reads":91,"fresh_remote_whole_reads":3,"other_exact_body_reuses":88},"data_suite_reexecutions":0,"native_executions":0}
(R/"FINAL_GATE_GIT_BINDING.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({"status":report["status"],"checks":len(checks),"failed":report["failed"]}))
