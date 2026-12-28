from pathlib import Path
import json,hashlib,copy
R=Path(__file__).resolve().parent;P=R/"current";J=lambda p:json.loads(p.read_text())
def fp(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob_sha1":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"mode":"100644"}
checks=[]
def ck(n,x):checks.append({"name":n,"passed":bool(x)})
raw=J(R/"ACTUAL_CURRENT_RAW_COMMIT.json");tree=J(R/"ACTUAL_CURRENT_PACKET_TREE.json");delta=J(R/"ACTUAL_CURRENT_COMMIT_DELTA.json")
root="research/checkpoints/f86-middle-eleven-twelve-ten-seventeen-eleven-surviving-rows-source-20261225";actual={x["path"]:x for x in tree["tree"] if x["type"]=="blob"};oldrows={x["path"]:x for x in J(R/"HISTORICAL_ACTUAL_PACKET_ROWS.json")}
C=J(P/"PUBLIC_TYPES.json");O=J(P/"history/audit103ad/PUBLIC_TYPES.json");D=J(P/"AUDIT_RETENTION_REPAIR.json");parent=J(P/"reference/PARENT_SOURCE_REVIEW.json")
src="draft/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenSurvivingRows.lean.txt"
S=(P/src).read_text();A=(P/"draft/FullTypeAudit.lean.txt").read_text();OA=(P/"history/audit103ad/draft/FullTypeAudit.lean.txt").read_text();PA=(P/"parent/draft/FullTypeAudit.lean.txt").read_text()
ck("raw sole103ad parent and current tree",raw["sha"]=="31484717aaad8a5e0156757bd70e232ab0341d53" and raw["tree"]["sha"]=="c5dca3cf562f9a6a54e1c665008d1cee58c8ed5f" and [x["sha"] for x in raw["parents"]]==["103adff00906b2c5a5f9d5e6f98da03eb331c92d"])
ck("complete132 current packet",tree["sha"]=="e8f9a5ced93d477114060c66acfd4553e2166c5f" and tree["truncated"] is False and len(actual)==132)
changes={x["filename"][len(root)+1:]:x for x in delta["files"]}
ck("only9 modifications10 additions under current root",len(changes)==19 and sum(x["status"]=="modified" for x in changes.values())==9 and sum(x["status"]=="added" for x in changes.values())==10 and all(x["filename"].startswith(root+"/") for x in delta["files"]))
ck("all19 current changed complete bodies match Git",all(fp((P/n).read_bytes())["git_blob_sha1"]==x["sha"]==actual[n]["sha"] for n,x in changes.items()))
back={n:x["sha"] for n,x in actual.items()}
for n,x in changes.items():
 if x["status"]=="added":back.pop(n)
 else:back[n]=oldrows[n]["git_blob_sha1"]
ck("full122 prior identities recovered exactly",back=={n:x["git_blob_sha1"] for n,x in oldrows.items()})
ck("all9 archived old bodies retained",len(D["archived_before"])==9 and all(actual[x["archive"]]["sha"]==oldrows[x["path"]]["git_blob_sha1"]==x["git_blob_sha1"] for x in D["archived_before"]))
ck("source is whole old unchanged body",fp(S.encode())==C["source"]==O["source"]==D["source"] and actual[src]["sha"]==oldrows[src]["git_blob_sha1"] and src not in changes)
ck("source theorem full type unchanged",C["complete_source_type"]==O["complete_source_type"] and C["full_type"]==O["full_type"])
ck("source telescope and full parent unchanged",C["public_telescope"]==O["public_telescope"] and C["whole_parent_conclusion"]==O["whole_parent_conclusion"] and C["whole_parent_conclusion_preserved"] is True)
mark="theorem "+C["endpoint"].rsplit(".",1)[-1]
ck("actual source literal full theorem matches",S.count(mark)==1 and S.split(mark,1)[1].split(" := by",1)[0]==C["complete_source_type"])
def at(t):
 p=t.index("\nexample");return t[p+8:t.index(" :=\n",p)]
ck("actual current audit full type",at(A)==C["complete_literal_audit_type"]==C["full_literal_type"])
ck("whole genuine parent expanded literal audit",at(PA)==parent["complete_literal_audit_type"]==parent["full_literal_type"])
marker="columnSum d L 9 = 17 →\n";si=parent["complete_source_type"].index(marker)+len(marker);li=parent["complete_literal_audit_type"].index(marker)+len(marker)
prefix=parent["complete_source_type"][:si]+"    (\n"+parent["complete_source_type"][si:]+"\n    ) ∧\n"
literal=parent["complete_literal_audit_type"][:li]+"    (\n"+parent["complete_literal_audit_type"][li:]+"\n    ) ∧\n"
ck("original prefix before parent conjunction exact",parent["complete_source_type"][:si]==parent["complete_literal_audit_type"][:li])
ck("whole source parent prefix retained",C["complete_source_type"].startswith(prefix))
appendix=C["complete_source_type"][len(prefix):]
ck("entire parent expanded literal conclusion now retained",C["complete_literal_audit_type"]==literal+appendix)
ck("same complete eleven-row appendix",fp(appendix.encode())==D["unchanged_appendix"] and len(appendix)==4564)
ck("all three parent aliases actually expanded",all(n not in C["complete_literal_audit_type"] and n in O["complete_literal_audit_type"] for n in ["NineteenSupport","NinePlateau","TwentiethMiddleRows"]))
ck("source and expanded audit types are distinct",C["complete_source_type"]!=C["complete_literal_audit_type"])
ck("single whole audit forward inverse",OA.count(O["complete_literal_audit_type"])==1 and A.count(C["complete_literal_audit_type"])==1 and OA.replace(O["complete_literal_audit_type"],C["complete_literal_audit_type"])==A and A.replace(C["complete_literal_audit_type"],O["complete_literal_audit_type"])==OA)
restored=copy.deepcopy(C)
for k in ["audit","complete_literal_audit_type","full_literal_type"]:restored[k]=O[k]
ck("PUBLIC_TYPES exactly3 field changes",restored==O)
ck("all current audit fingerprints agree",fp(A.encode())==C["audit"]==D["audit_after"] and fp(OA.encode())==O["audit"]==D["audit_before"])
ck("boundary original17/14/five and zero new premises",C["original_binders"]==17 and C["original_premises"]==14 and C["conclusion_implications"]==5 and C["new_public_premises"]==0)
ck("literal audit invokes same full endpoint",A.count("\nexample\n")==1 and C["endpoint"] in A.split(" :=\n",1)[1] and "#print axioms" in A)
G=J(P/"EXACT_SOURCE_CLOSURE.json");OG=J(P/"history/audit103ad/EXACT_SOURCE_CLOSURE.json");bg=copy.deepcopy(G);bg["audit"]=OG["audit"]
ck("source closure only audit binding changed",bg==OG)
ck("publication-time graph remains explicit62+7+1",G["accepted_inputs"]==62 and G["total_nodes"]==70 and G["project_edges"]==107 and G["standard_edges"]==5)
scope=J(P/"SOURCE_SCOPE.json")
ck("current source uncompiled with no native acceptance",scope["native_acceptance"] is False and all(x==0 for x in scope["execution"].values()))
nb=J(P/"NEW_PROOF_BINDINGS.json")
ck("exact11 existing necessary rows retained",len(nb["exact_scalar_rows"])==11 and {x[4] for x in nb["exact_scalar_rows"]}=={1,2,6,7,8,10,11,12,15,16,17})
ck("same witness names preserved",nb["new_public_proof"]["same_actual_witnesses"]==["a","p","V","W"] and J(P/"PUBLIC_COMPOSITION.json")["same_witnesses"]==["a","p","V","W"])
ck("corrected93 report exactly reproduced once",(R/"CURRENT93_REPRODUCED.json").read_bytes()==(R/"ACTUAL_CURRENT_AUTHOR_DATA_REPORT.json").read_bytes() and J(R/"CURRENT93_REPRODUCED.json")["check_count"]==93 and J(R/"CURRENT93_REPRODUCED.json")["failed"]==0)
oldrep=J(R/"HISTORICAL_INDEPENDENT_INTEGRATION_REPORT.json");retained=[x for x in oldrep["records"] if x["pass"]]
ck("52 prior successful proof checks retained without rerun",len(retained)==52 and oldrep["check_count"]==54 and oldrep["failed"]==2)
ck("old233 exact author reproduction preserved",J(R/"HISTORICAL_AUTHOR_REPRODUCTION_BINDING.json")["check_count"]==233 and J(R/"HISTORICAL_AUTHOR_REPRODUCTION_BINDING.json")["byte_exact"] is True)
report={"schema":1,"status":"PASS_CURRENT_LITERAL_AUDIT_SOURCE_REVIEW" if all(x["passed"] for x in checks) else "FAIL_CURRENT_LITERAL_AUDIT_SOURCE_REVIEW","new_current_checks":len(checks),"failed":[x for x in checks if not x["passed"]],"checks":checks,"prior_passed_integration_checks_reused":52,"prior_two_literal_findings_preserved":True,"independent_current_total":52+len(checks),"author_reproduction":{"historical233_reused":True,"current93_once_byte_exact":True},"execution":{"Lean":0,"checker":0,"native":0,"original_provider":0,"historical_suites":0}}
(R/"CURRENT_INDEPENDENT_AUDIT_REVIEW.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({"new_checks":len(checks),"total_independent":report["independent_current_total"],"failed":report["failed"]}))
