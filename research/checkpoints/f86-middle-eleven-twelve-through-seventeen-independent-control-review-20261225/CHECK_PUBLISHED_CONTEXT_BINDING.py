from pathlib import Path
import json,hashlib,copy
R=Path(__file__).resolve().parent;J=lambda n:json.loads((R/n).read_text())
def fp(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob_sha1":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"mode":"100644"}
gate=J("FINAL_GATE_GIT_BINDING.json");old=J("CURRENT_ORIGINAL_CONTEXT.local.json");cur=J("CURRENT_ORIGINAL_CONTEXT.published.json");raw=J("ACTUAL_CONTEXT_RAW_COMMIT.json");diff=J("ACTUAL_CONTEXT_COMMIT_DELTA.json");delta=J("context-CANDIDATE_IDENTITY_DELTA.json");contract=J("context-CONTEXT_BINDING_CONTRACT.json")
root="research/checkpoints/f86-middle-eleven-twelve-through-seventeen-original-context-20261225";rows={x["filename"][len(root)+1:]:x for x in diff["files"]};checks=[]
def ck(n,x):checks.append({"name":n,"passed":bool(x)})
ck("complete final gate binding passed",gate["status"]=="PASS_EXACT_FINAL_GIT_GATE_BINDING" and gate["failed"]==[])
ck("actual context raw sole gate parent",raw["sha"]=="aec29d0ffa748ad6d75b948b8866bc1e367f0890" and raw["tree"]["sha"]=="a95e499fe5ccdc3303ab844074d61654f9592a93" and [x["sha"] for x in raw["parents"]]==[gate["candidate"]["commit"]])
ck("context publication only23 exact new paths",len(diff["files"])==23 and len(rows)==23 and all(x["status"]=="added" and x["filename"].startswith(root+"/") for x in diff["files"]))
b=(R/"CURRENT_ORIGINAL_CONTEXT.published.json").read_bytes();p=fp(b)
ck("whole context remote body identity",p["bytes"]==333700 and p["sha256"]=="e8f23cfbc3215af7a50413d46027e4dd35b7c0d1be5346ada038914315726e97" and p["git_blob_sha1"]==rows["CURRENT_ORIGINAL_CONTEXT.json"]["sha"])
ck("exact three candidate operations",len(delta["context_operations"])==3 and {x["pointer"] for x in delta["context_operations"]}=={"/candidate/commit","/candidate/tree","/candidate/qualification"})
f=copy.deepcopy(old);i=copy.deepcopy(cur)
for x in delta["context_operations"]:
 key=x["pointer"].split("/")[-1];ck("actual operation "+key,f["candidate"][key]==x["before"] and i["candidate"][key]==x["after"]);f["candidate"][key]=x["after"];i["candidate"][key]=x["before"]
ck("complete current context forward",f==cur);ck("complete historical context inverse",i==old)
ck("current candidate binding agrees",cur["candidate"]["commit"]==gate["candidate"]["commit"] and cur["candidate"]["tree"]==gate["candidate"]["tree"] and cur["candidate"]["packet_tree"]==gate["candidate"]["packet_tree"])
for n,pin in cur["reference_bindings"].items():ck("actual reference alias "+n,rows["reference/"+n]["sha"]==pin["git_blob_sha1"])
ck("12 references and complete disabled pins exact",len(cur["reference_bindings"])==12 and cur["reference_bindings"]==old["reference_bindings"] and cur["reviewed_disabled_pins_text"]==old["reviewed_disabled_pins_text"])
ck("all current controls and actual slots still null",all(cur["authority"][k] is None for k in ["control_review_commit","control_review_sha256","current_original_code_context_review_commit"]) and all(x is None for x in cur["actual"].values()))
ck("current claim limits source provider all unchanged",all(cur[k]==old[k] for k in ["claim","limits","targets","endpoints","source_authorities","source_graph","runtime","expected_snapshot","current_original_ledger","original_verifier"]))
ck("exact later binding contract",contract["all_other_fields_unchanged"] is True and contract["allowed_control_fields"]==["authority.control_review_commit","authority.control_review_sha256","authority.current_original_code_context_review_commit"] and contract["actual_root_fields"]==["status","actual","current_original_ledger"])
for name in ["CANDIDATE_IDENTITY_DELTA.json","CONTEXT_BINDING_CONTRACT.json","PUBLICATION_CONTEXT_DATA_CHECKS.json"]:ck("whole context metadata "+name,fp((R/("context-"+name)).read_bytes())["git_blob_sha1"]==rows[name]["sha"])
ck("saved publication report30 authenticated",J("context-PUBLICATION_CONTEXT_DATA_CHECKS.json")["check_count"]==30 and J("context-PUBLICATION_CONTEXT_DATA_CHECKS.json")["failed"]==[])
report={"schema":1,"status":"PASS_EXACT_FINAL_GIT_AND_CONTEXT_BINDING" if all(x["passed"] for x in checks) else "FAIL_EXACT_FINAL_GIT_AND_CONTEXT_BINDING","candidate":gate["candidate"],"context":{"commit":raw["sha"],"tree":raw["tree"]["sha"],"root":root,"packet_tree":"c34958cf44b498d555aacea0c66ff9e0d6a978c0","file":"CURRENT_ORIGINAL_CONTEXT.json",**p},"verification":{"gate_binding_checks":gate["check_count"],"current_context_binding_checks":len(checks),"failed":sum(not x["passed"] for x in checks),"checks":checks,"exact_current_body_coverage":91,"current_context_whole_reads":4,"current_reference_aliases":12,"historical_suites_repeated":0}}
(R/"IMMUTABLE_CURRENT_BINDING.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({"status":report["status"],"gate_checks":gate["check_count"],"context_checks":len(checks),"failed":[x for x in checks if not x["passed"]]}))
