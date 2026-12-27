from pathlib import Path
import ast,hashlib,json,difflib
ROOT=Path("/workspace/scratch/ffba608bf883/ffba_recovery91")
OUT=ROOT/"original614_one_pair_provider";AUTH=OUT/"author_packet"
def pin(b):
 if isinstance(b,str):b=b.encode()
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def jt(x):return json.dumps(x,ensure_ascii=False,indent=2)+"\n"
def save(n,x):(AUTH/n).write_text(jt(x))
new=(OUT/"copy_original614_pair.py").read_text()
old=(AUTH/"history/copy_original609_pair.py").read_text()
helper=(OUT/"historical_inventory_downloader.py").read_text()
trees={n:ast.parse(t,filename=n) for n,t in (("current",new),("baseline",old),("downloader",helper))}
checks=[]
def ck(n,v,detail=None):
 checks.append({"id":n,"pass":bool(v),"detail":detail})
 if not v:raise AssertionError(n)
ck("source-current-pin",pin(new)["sha256"]=="9dc4bff4f75122f3e29ad1e3398977984a4f83edb4df557fa89e1a37139dcc0b")
ck("baseline-pin",pin(old)["sha256"]=="69da6f6b51fd24f3cbdbfb9a660502b2c046b965d283296c6bc4bf16196d2845")
ck("downloader-literal",pin(helper)["sha256"]=="904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb")
def funs(tree):return {n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
nf,of=funs(trees["current"]),funs(trees["baseline"])
ck("eleven-functions",len(nf)==len(of)==11)
utilities=("require","sha","encoded","file_sha","canonical_local","member_name","read_pinned_json","safe_error")
function_rows=[]
for name in utilities:
 a=ast.get_source_segment(old,of[name]);b=ast.get_source_segment(new,nf[name])
 ck("literal-utility-"+name,a==b)
 function_rows.append({"name":name,"status":"LITERAL_REUSED_UTILITY","identity":pin(b)})
for name,oldname in (("verify_inputs","verify_inputs"),("copy614","copy609"),("main","main")):
 a=ast.get_source_segment(old,of[oldname]);b=ast.get_source_segment(new,nf[name])
 ck("changed-body-"+name,a!=b)
 function_rows.append({"name":name,"prior_name":oldname,"status":"COMPLETE_NEW_SCOPED_BODY_REVIEW_REQUIRED","old":pin(a),"new":pin(b)})
save("function_delta.json",{"schema":"p196-original614-function-delta/v1","utility_count":8,"changed_bodies":3,"functions":function_rows,"downloader":pin(helper),"subject_import_or_execution":False})
ol,nl=old.splitlines(True),new.splitlines(True)
edits=[]
for tag,i1,i2,j1,j2 in difflib.SequenceMatcher(a=ol,b=nl,autojunk=False).get_opcodes():
 if tag!="equal":edits.append({"old_start":i1,"old_end":i2,"new_start":j1,"new_end":j2,"old":"".join(ol[i1:i2]),"new":"".join(nl[j1:j2])})
fwd=ol[:]
for e in reversed(edits):ck("old-hunk-"+str(e["old_start"]),''.join(fwd[e["old_start"]:e["old_end"]])==e["old"]);fwd[e["old_start"]:e["old_end"]]=e["new"].splitlines(True)
inv=nl[:]
for e in reversed(edits):ck("new-hunk-"+str(e["new_start"]),''.join(inv[e["new_start"]:e["new_end"]])==e["new"]);inv[e["new_start"]:e["new_end"]]=e["old"].splitlines(True)
ck("whole-forward","".join(fwd)==new);ck("whole-inverse","".join(inv)==old)
save("provider_delta.json",{"schema":"p196-original614-provider-exact-delta/v1","baseline":pin(old),"current":pin(new),"edits":edits,"forward_exact":True,"inverse_exact":True,"scope":"Metadata/provenance specialization of reviewed original609 provider, plus observed directory/mode receipt fields and exact destination readonly-mode verification. All eight utilities and complete downloader remain literal."})
spec=json.loads((OUT/"copy614_spec.json").read_text())
core=json.loads((OUT/"core648.json").read_text())
accept=json.loads((OUT/"original614_acceptance.json").read_text())
art=json.loads((OUT/"retained_artifact_metadata.json").read_text())["artifacts"][0]
binding=json.loads((OUT/"executed614_candidate_binding.json").read_text())
ck("spec-pin",pin((OUT/"copy614_spec.json").read_bytes())["sha256"]=="1d1652cc18c91759feb2764600606e0f7ff0e964a978fd1ba58665a274cca8ad")
ck("core648",core["accepted_count"]==len(core["pairs"])==648)
pair=core["pairs"][613]
ck("single-ordinal",spec["pair"]["ordinal"]==614)
for k in ("module","source_sha256","object_sha256","imports"):ck("tuple-"+k,spec["pair"][k]==pair[k]==accept[k])
ck("selected-counts",spec["selected_pairs"]==1 and spec["selected_members"]==2 and spec["selected_total_bytes"]==404337)
ck("archive-pins",spec["artifact"]["id"]==17917252459 and spec["artifact"]["size_in_bytes"]==906168025 and spec["artifact"]["sha256"]=="3ea7128ea036b3f507b71352fa1c1344ef618b0b63d3a8199fd5309e6606f051")
ck("artifact-metadata-adopted",art==accept["retained_artifact"] and spec["artifact"]["workflow_run"]==art["workflow_run"])
ck("original-provenance",accept["original"]["run"]==51961823804 and accept["original"]["job"]==160656589352 and accept["original"]["attempt"]==1 and accept["original"]["head"]==binding["candidate"])
ck("original-acceptance",accept["accepted_before"]==613 and accept["accepted_after"]==614)
for kind,size,ext in (("source",7137,".lean"),("object",397200,".olean")):
 x=spec[kind];rel=pair["module"].replace(".","/")+ext
 ck("size-"+kind,x["bytes"]==size==accept[kind+"_bytes"])
 ck("digest-"+kind,x["sha256"]==pair[kind+"_sha256"])
 ck("suffix-"+kind,x["archive_suffix"]=="p196_native614_raw_target/lean/"+rel and x["relative"]==rel)
 ck("path-"+kind,x["original_absolute_path"]=="/home/runner/work/_temp/"+x["archive_suffix"])
 ck("unobserved-"+kind,x["full_archive_member"] is None and x["crc32"] is None and x["archive_mode"] is None)
for rel,p in spec["input_pins"].items():
 ck("input-"+rel,pin((OUT/rel).read_bytes())==p)
wf=next(x for x in binding["new_files"] if x["path"]==binding["workflow"])
ck("executed-workflow-pin",wf["sha256"]==pin((OUT/"executed614_workflow.yml.txt").read_bytes())["sha256"])
limits=spec["limits"]
for k,v in {"whole_archive_bytes":906168025,"maximum_archive_members":10000,"maximum_archive_expanded_bytes":2147483648,"maximum_selected_member_bytes":67108864,"maximum_selected_total_bytes":404337,"nested_archive_opens":0,"other_member_body_opens":0}.items():ck("limit-"+k,limits[k]==v)
# These are static syntax/call-site checks, not calls into the subject.
calls=[n for n in ast.walk(trees["current"]) if isinstance(n,ast.Call)]
attrs=[n.func.attr for n in calls if isinstance(n.func,ast.Attribute)]
ck("single-downloader-callsite",attrs.count("download_artifact")==1)
ck("single-zip-constructor",attrs.count("ZipFile")==1)
ck("no-extraction-api",not any(x in attrs for x in ("extract","extractall","scan_zip","install","run","Popen","system")))
opens=[n for n in calls if isinstance(n.func,ast.Attribute) and isinstance(n.func.value,ast.Name) and n.func.value.id=="archive" and n.func.attr=="open"]
ck("single-selected-open-callsite",len(opens)==1)
ck("fixed-two-member-loop",'for kind, name in (("source", sources[0]), ("object", object_member)):' in new)
for token in ['len(infos) <= 10000','expanded <= 2 * 1024 * 1024 * 1024','member_name(info.filename)','info.filename not in names','len(objects) == 1','len(sources) == 1 and sources[0] == prefix + source_suffix','stat.S_IFMT(mode) in (0, stat.S_IFREG)','not (info.flag_bits & 1)','destination.open("xb")','destination.chmod(0o444)','total <= MAX_TOTAL','size <= expected["bytes"]','not work.exists()','mode=0o700','ready_for_new_proof_gate": False','then_current_catalog_comparison_required": True']:
 ck("guard-"+token,token in new)
for token in ("RESULT_SHA","original_native_result.json","51935452699","17907561266","copy609(","selected609_members","core614.json","459288","5851"):
 ck("no-stale-"+token,token not in new)
for token in ("compiler_calls","checker_calls","old_intake_calls","acceptance_assessments","accepted_replays","original_evidence_mutations","original_log_reads"):
 ck("zero-action-"+token,'"'+token+'": 0' in new)
ck("fresh-download-only",'status == "DOWNLOADED_EXACT_ZIP"' in new)
ck("failure-preservation",'"FAILED_COPY_PARTIAL_EVIDENCE_RETAINED"' in new and 'finally:' in new and '(work / "copy_receipt.json").write_bytes' in new)
ck("archive-mode-record-is-observed",'"archive_mode_raw": mode' in new and '"archive_external_attr": info.external_attr' in new)
ck("destination-mode-is-checked",'stat.S_IMODE(destination.stat().st_mode) == 0o444' in new)
ck("no-helper-inventory-use","Inventory" not in new and "scan_zip" not in new)
save("author_validation.json",{"schema":"p196-original614-static-author-validation/v1","status":"PASS","checks":len(checks),"results":checks,"ast_parse":{"provider":True,"baseline":True,"downloader":True},"subject_execution":False,"method":"Static source/JSON/AST inspection only; no subject import, function call, simulated copy, archive fixture, download, or accepted execution."})
print(jt({"status":"PASS","checks":len(checks),"source":pin(new),"edits":len(edits),"functions":len(nf),"literal_utilities":8}))
