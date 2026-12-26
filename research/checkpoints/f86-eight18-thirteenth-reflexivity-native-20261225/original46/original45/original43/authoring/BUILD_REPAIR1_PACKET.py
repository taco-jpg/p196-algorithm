#!/usr/bin/env python3
"""Author data-only packet assembly, hashes, syntax parsing and exact inverse checks.
Does not invoke a controller, project helper, Lean, checker, model, provider or ref action.
"""
import ast, copy, hashlib, json, os, pathlib, re, stat
base=pathlib.Path("/home/agent/cap_eight18_repair1_gate_0001")
packet=base/"packet"; baseline=base/"baseline"
payload=json.loads((base/"PAYLOAD.json").read_text())
C=payload["constants"]; initial=payload["baseline_rows"]; changes=payload["overwrite_paths"]
checks=[]
def need(name,test):
    checks.append({"check":name,"pass":bool(test)})
    if not test: raise AssertionError(name)
def pins(data):
    if isinstance(data,str): data=data.encode()
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),"git_blob_sha1":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(),"mode":"100644"}
def read(p): return (packet/p).read_text()
def old(p): return (baseline/p).read_text()
def obj(p): return json.loads(read(p))
def save(p,value):
    text=value if isinstance(value,str) else json.dumps(value,indent=2,ensure_ascii=False)+"\n"
    target=packet/p; target.parent.mkdir(parents=True,exist_ok=True)
    tmp=target.with_name(target.name+".author-tmp");tmp.write_text(text);tmp.chmod(0o644);os.replace(tmp,target)
def rows(excludes=()):
    return {p.relative_to(packet).as_posix():pins(p.read_bytes()) for p in sorted(packet.rglob("*")) if p.is_file() and p.relative_to(packet).as_posix() not in excludes}
def inverse(text,groups):
    for g in reversed(groups):
        need("inverse occurrence "+g["name"],text.count(g["after"])==g["occurrences"])
        text=text.replace(g["after"],g["before"])
    return text
controller=read("run_gate.py");workflow=read("WORKFLOW.yml")
need("controller seven-group exact inverse",inverse(controller,obj("CONTROLLER_DELTA.json")["groups"])==old("run_gate.py"))
need("workflow three-group exact inverse",inverse(workflow,obj("WORKFLOW_DELTA.json")["groups"])==old("WORKFLOW.yml"))
for path in ("run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"):
    ast.parse(read(path),filename=path)
    need("Python AST parse only "+path,True)
for i,match in enumerate(re.finditer(r"(?ms)^          python3 - <<'PY'\n(.*?)^          PY\s*$",workflow)):
    body="\n".join(line[10:] if line.startswith("          ") else line for line in match.group(1).splitlines())
    ast.parse(body,filename="WORKFLOW inline "+str(i));need("workflow inline AST parse only "+str(i),True)
need("complete main unchanged",controller[controller.index("def main():"):]==old("run_gate.py")[old("run_gate.py").index("def main():"):])
need("complete bind_restored and native suffix unchanged",controller[controller.index("def bind_restored("):]==old("run_gate.py")[old("run_gate.py").index("def bind_restored("):])
s=controller.index("        def stage(");e=controller.index('        need(len(record["targets"])',s);stage=controller[s:e]
need("exact3921 native engine",pins(stage)["bytes"]==3921 and pins(stage)["sha256"]=="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4")
for p in ("runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json","accepted_imports.json","ACCEPTED43_HANDOFF.json","SOURCE_ADMISSION_RESOLUTION.json","NATIVE_BODY_DELTA.json"):
    need("unchanged original authority or execution body "+p,read(p)==old(p))
need("90 minute outer budget unchanged","timeout-minutes: 90" in workflow)
need("new push route literal",workflow.count("f86-eight18-proof-repair1-native-20261225")==5 and "f86-eight18-native-20261225" not in workflow)
need("source projection29824 exact",('{"bytes":29824,"sha256":"'+C["source_sha256"]+'"}') in workflow)
need("bootstrap log sealed and projected",workflow.count('"r64-eight18-bootstrap.log":None')==1)
need("one compile replay audit only",stage.count('stage(target, "compile",')==stage.count('stage(target, "official_replay",')==stage.count('stage(target, "imported_audit",')==1)
need("positive exact current claim equality retained",'claim["fence"] == pins.get("native_task_fence")' in controller)
need("no hardcoded historical fence1",'claim["fence"] == 1' not in controller and 'pins.get("native_task_fence") == 1' not in controller)
need("actual currentfence2 receipt",obj("ACTUAL_NATIVE_CLAIM.json")=={"task":C["task"]} and C["task"]["fence"]==2 and C["task"]["expiresAt"]-C["task"]["updatedAt"]==900000)
review=obj("source_reviews/OuterElevenTenEightFourNineEighteen.json")
need("genuine current source review exact body",read("source_reviews/OuterElevenTenEightFourNineEighteen.json")==read("repair_source_review/INDEPENDENT_SOURCE_REVIEW.json") and pins(read("source_reviews/OuterElevenTenEightFourNineEighteen.json"))["sha256"]==C["review_sha256"])
need("actual current source review schema",review["schema"]==1 and review["status"]=="PASS_UNCOMPILED" and review["candidate"]["commit"]==C["source_commit"] and review["static_verification"]["check_count"]==415)
need("actual current scope",review["exact_source_scope"]=={"new_modules":1,"endpoints":1,"accepted_inputs":43,"pending_inputs":0,"new_premises":0,"changed_private_proofs":2,"proof_spans":4})
need("actual current source/audit pins",review["source"]["sha256"]==C["source_sha256"] and review["audit"]["sha256"]==C["audit_sha256"])
need("source physical alias exact",read("sources/OuterElevenTenEightFourNineEighteen.lean.txt")==read("repair_source/draft/OuterElevenTenEightFourNineEighteen.lean.txt"))
need("full audit unchanged",read("audits/OuterElevenTenEightFourNineEighteen.lean.txt")==old("audits/OuterElevenTenEightFourNineEighteen.lean.txt")==read("repair_source/draft/ImportedAudit.lean.txt"))
need("original review explicitly historical",pins(read("eight18_source_review/INDEPENDENT_SOURCE_REVIEW.json"))["sha256"]=="8576e82ca9a1ca738d080712b905832bd79d0415f27cdad519cbdfbcbc64c365" and 'historical_source_review = read_json' in controller)
for p,s in payload["edits"].items():
    need("full new/copied body exact "+p,read(p)==s)
for name,r in initial.items():
    raw=(baseline/name).read_bytes(); got=pins(raw)
    need("actual original881 byte/hash/blob "+name,all(got[k]==r[k] for k in ("bytes","sha256","git_blob_sha1")) and r["mode"]=="100644")
    retained=("prior/eight18_failed_original/"+name) if name in changes else name
    need("retained original body "+name,(packet/retained).read_bytes()==raw)
manifest=obj("accepted_imports.json")
need("all43 accepted rows preserved",manifest==json.loads(old("accepted_imports.json")) and len(manifest["imports"])==43)
need("all providers/nulls/keys/modes preserved",manifest["providers"]==json.loads(old("accepted_imports.json"))["providers"] and all(a==b for a,b in zip(manifest["imports"],json.loads(old("accepted_imports.json"))["imports"])))
graph=obj("EXACT_SOURCE_CLOSURE.json")
oldgraph=json.loads(old("EXACT_SOURCE_CLOSURE.json")); transformed=copy.deepcopy(oldgraph);transformed["source_candidate_commit"]=C["source_commit"];transformed["source_graph_sha256"]=pins(read("repair_source/EXACT_SOURCE_CLOSURE.json"))["sha256"]
need("current graph pointer correction only",graph==transformed)
need("43/44/80/5 complete graph",graph["accepted_inputs"]==43 and graph["total_nodes"]==44 and graph["project_edges"]==80 and graph["standard_edges"]==5)
need("current endpoint literal untouched",{k:v for k,v in obj("ENDPOINTS.json")["endpoints"][0].items() if k!="source_candidate_commit"}=={k:v for k,v in json.loads(old("ENDPOINTS.json"))["endpoints"][0].items() if k!="source_candidate_commit"})
# Check every constant source_review JSON key path referenced by the new controller.
class ReviewKeys(ast.NodeVisitor):
    def visit_Subscript(self,node):
        chain=[];cur=node
        while isinstance(cur,ast.Subscript) and isinstance(cur.slice,ast.Constant) and isinstance(cur.slice.value,str):
            chain.insert(0,cur.slice.value);cur=cur.value
        if isinstance(cur,ast.Name) and cur.id=="source_review" and chain:
            value=review
            for key in chain:value=value[key]
            need("actual review schema field "+"/".join(chain),True)
        self.generic_visit(node)
ReviewKeys().visit(ast.parse(controller))
history={"schema":1,"status":"DISABLED_AUTHOR_DATA_PREPARATION","author":"root/cap_continuation","source_review_authorship_disclosed":True,"source_repair_author":"root64","source_repair_review":C["source_review_commit"],"control_approval":"PENDING_ROOT_INDEPENDENT_REVIEW","runtime_and_source_execution":0,"environment_interruption":"Executor disconnected; original staging disappeared in replacement attachment. Exact already-saved Libraryv0 was materialized once and all881 original bodies verified. No original provider/acquisition was repeated.","Library_recovery":"preparation/LIBRARY_RECOVERY.json","author_actions":{"data_only_packet_assembly":True,"Python_AST_parse_only":True,"controller_invocation":False,"project_helper_invocation":False,"Lean_or_checker":False,"model_evaluation":False,"original_provider_acquisition":False,"ref_mutation":False},"new_review_schema":"Actual6e1925 fields; no fabricated old721 count or old source-approval reuse.","historic_fence1_preserved":True,"new_issuance_fence":2,"live_lease_root_owned":True}
save("preparation/AUTHORING_HISTORY.json",history)
script=pathlib.Path(__file__).read_text();save("authoring/BUILD_REPAIR1_PACKET.py",script)
preserved={n:{"retained_path":("prior/eight18_failed_original/"+n if n in changes else n),**r} for n,r in initial.items()}
save("BASELINE_PRESERVATION.json",{"schema":1,"status":"EXACT_ALL881_ORIGINAL_BODY_PRESERVATION","baseline_commit":C["baseline_commit"],"packet_root":C["baseline_root"],"packet_tree":C["baseline_tree"],"original_files":881,"overwritten_originals":len(changes),"records":preserved,"original_failed_evidence_bodies":33,"Library_recovered_exact":True,"source_of_byte_verification":"Complete Libraryv0 archive bytes/export plus authenticated actual ff6f Git blob/mode/size records. Every recovered file was re-read.","no_original_modification":True})
# Known generated names are accounted before package count is frozen.
known=set(rows())|{"PACKAGE.json","AUTHOR_STATIC_CHECKS.json","CONFIG_DELTA.json","REPAIR1_CHANGE_INVENTORY.json","SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json"}
package={"schema":1,"status":"DISABLED_SOURCE_REVIEWED_CONTROL_PENDING","packet_root":C["root"],"parent":C["parent"],"baseline":C["baseline_commit"],"baseline_packet_tree":C["baseline_tree"],"original_failure":C["failure_commit"],"scope":C["scope"],"native_task_fence":2,"source":pins(read("sources/OuterElevenTenEightFourNineEighteen.lean.txt")),"audit":pins(read("audits/OuterElevenTenEightFourNineEighteen.lean.txt")),"source_review":pins(read("source_reviews/OuterElevenTenEightFourNineEighteen.json")),"source_candidate":C["source_commit"],"source_review_commit":C["source_review_commit"],"current_body_count":len(known),"baseline_operative_bodies":881,"overwritten_baseline_copies":len(changes),"original_failure_bodies":33,"current_source_bodies":57,"current_review_bodies":6,"controller_delta_groups":7,"workflow_delta_groups":3,"native_stage":pins(stage),"native_acceptance":None,"no_controller_invocation":True,"no_source_execution":True,"no_project_helper_invocation":True,"no_model_evaluation":True,"no_original_provider_acquisition":True,"full_remote_readback":"Separate immutable readback will authenticate all current whole bodies."}
save("PACKAGE.json",package)
# Exact JSON-pointer operations for substantive configuration files.
def diff(a,b,path=""):
    if type(a) is dict and type(b) is dict:
        out=[]
        for k in sorted(set(a)|set(b)):
            q=path+"/"+k.replace("~","~0").replace("/","~1")
            if k not in a:out.append({"path":q,"op":"add","after":b[k]})
            elif k not in b:out.append({"path":q,"op":"remove","before":a[k]})
            else:out+=diff(a[k],b[k],q)
        return out
    return [] if a==b and type(a)==type(b) else [{"path":path,"op":"replace","before":a,"after":b}]
def apply_delta(o,ops,reverse=False):
    out=copy.deepcopy(o)
    for g in (list(reversed(ops)) if reverse else ops):
        ks=[s.replace("~1","/").replace("~0","~") for s in g["path"].split("/")[1:]]
        t=out
        for k in ks[:-1]:t=t[k]
        k=ks[-1];op=g["op"]
        if (op=="add" and reverse) or (op=="remove" and not reverse):del t[k]
        else:t[k]=copy.deepcopy(g["before"] if reverse else g["after"])
    return out
config_paths=["ACTUAL_NATIVE_CLAIM.json","CLAIM_QUALIFICATION.json","SCOPE.json","ENDPOINTS.json","EXACT_SOURCE_CLOSURE.json","CONTROL_REVIEW_REQUIREMENTS.json","INDEPENDENT_CONTROL_REVIEW.json","PACKAGE.json","PROVENANCE.json","SOURCE_STATUS.json","READINESS_AND_FINALIZATION.json","FINALIZATION_CONTRACT.json","ORIGINAL_BYTE_PROJECTION.json","BASELINE_CONTRACT.json","CODE_REUSE.json"]
deltas=[]
for p in config_paths:
    a=json.loads(old(p));b=obj(p);ds=diff(a,b)
    need("config forward inverse "+p,apply_delta(a,ds)==b and apply_delta(b,ds,True)==a)
    deltas.append({"file":p,"before":pins(old(p)),"after":pins(read(p)),"groups":ds,"complete_forward_inverse":True})
oldpin=json.loads(old("gate_pins.json"));oldcore={k:v for k,v in oldpin.items() if k!="files"};newcore=payload["pins_core"];ds=diff(oldcore,newcore)
need("pins core forward inverse",apply_delta(oldcore,ds)==newcore and apply_delta(newcore,ds,True)==oldcore)
deltas.append({"file":"gate_pins.json","projection":"All fields except generated files map","before":pins(old("gate_pins.json")),"groups":ds,"complete_core_forward_inverse":True,"files_map_rule":"Exact SHA256 of every current file except gate_pins.json. Original complete map remains in prior/eight18_failed_original/gate_pins.json; final readback binds the current complete file."})
save("CONFIG_DELTA.json",{"schema":1,"status":"EXACT_CONFIG_FORWARD_AND_INVERSE","files":deltas,"generated_maps":{"source_manifest_excludes":["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"],"body_bindings_excludes":["BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"],"pins_files_excludes":["gate_pins.json"],"control_approval_excludes_only":"INDEPENDENT_CONTROL_REVIEW.json"},"all_overwritten_originals":"BASELINE_PRESERVATION.json"})
save("REPAIR1_CHANGE_INVENTORY.json",{"schema":1,"baseline":C["baseline_commit"],"current_parent":C["parent"],"overwritten_paths":changes,"overwritten_prior_root":"prior/eight18_failed_original","complete_original_inverse_rule":"Restore every listed prior body to its original relative path, then remove only the added paths from the exact readback; unchanged original paths are byte-identical.","current_selected_source":C["source_commit"],"current_genuine_source_review":C["source_review_commit"],"controller_groups":7,"workflow_groups":3,"config_files":len(deltas),"current_complete_count":len(known),"source_and_proof_authority":"Current source/audit/review are complete original immutable bodies, never reconstructed from snippets.","metadata_counts_and_maps":"All final counts, hashes and exact changed-file sets are independently generated and bound by the final complete readback."})
save("AUTHOR_STATIC_CHECKS.json",{"schema":1,"status":"PASS_DATA_ONLY_AUTHOR_CHECKS_NOT_INDEPENDENT_REVIEW","check_count":len(checks),"checks":checks,"all_pass":all(r["pass"] for r in checks),"source_review_author_now_authors_controls":True,"independent_controls":"PENDING_ROOT_REVIEW","checks_exclude_final_self_referential_manifest_hashes":True,"final_complete_hash_checks":"Separate readback receipt after complete manifest/pins assembly","controller_or_helper_invocations":0,"native_or_checker_processes":0,"finite_model_runs":0,"original_artifact_or_provider_acquisitions":0,"Library_rematerializations":1,"ref_actions":0,"physical_accepted_input_restoration_performed":False,"Python_AST_syntax_parsing_only":True})
source_ex=["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"]
save("SOURCE_MANIFEST.json",{"schema":1,"scope":C["scope"],"rows":rows(source_ex),"excludes":source_ex,"cycles":"Manifest then body bindings then gate pins; external independent review excludes only its current receipt."})
body_ex=["BODY_BINDINGS.json","gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json"]
save("BODY_BINDINGS.json",{"schema":1,"rows":rows(body_ex),"excludes":body_ex})
pinsobj=copy.deepcopy(newcore);pinsobj["files"]={p:r["sha256"] for p,r in rows(["gate_pins.json"]).items()}
save("gate_pins.json",pinsobj)
final=rows()
assert set(final)==known and len(final)==package["current_body_count"]
assert len(pinsobj["files"])==len(final)-1
assert pinsobj["control_review"]=={"file":"INDEPENDENT_CONTROL_REVIEW.json","sha256":final["INDEPENDENT_CONTROL_REVIEW.json"]["sha256"]}
assert pinsobj["closure"]=={"file":"accepted_imports.json","sha256":final["accepted_imports.json"]["sha256"],"expected_import_count":43}
assert pinsobj["enabled"] is False and pinsobj["native_task_fence"]==2
for n,h in pinsobj["files"].items():assert final[n]["sha256"]==h
for n,r in obj("SOURCE_MANIFEST.json")["rows"].items():assert r==final[n]
for n,r in obj("BODY_BINDINGS.json")["rows"].items():assert r==final[n]
for p in packet.rglob("*"):
    if p.is_file():assert not p.is_symlink() and stat.S_IMODE(p.lstat().st_mode)==0o644
# Do not mutate or write into the recovered baseline.
for n,r in initial.items():assert pins((baseline/n).read_bytes())["sha256"]==r["sha256"]
actualchanged=[n for n in initial if final[n]["sha256"]!=initial[n]["sha256"]]
assert set(actualchanged)==set(changes)
added=sorted(set(final)-set(initial))
out={"schema":1,"status":"PASS_DISABLED_COMPLETE_DATA_ASSEMBLY","packet":str(packet),"constants":C,"files":final,"count":len(final),"bytes":sum(r["bytes"] for r in final.values()),"pins":len(pinsobj["files"]),"immutable_approval":len(pinsobj["files"])-1,"overwritten":actualchanged,"added":added,"checks":len(checks),"all_original881_retained_and_rechecked":True,"current43_native_admission":False,"controller_helper_Lean_model_provider_ref_actions":0,"Python_AST_parsing_only":True}
(base/"FINAL_DATA_BINDINGS.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps({k:v for k,v in out.items() if k not in ("files","overwritten","added","constants")}))

