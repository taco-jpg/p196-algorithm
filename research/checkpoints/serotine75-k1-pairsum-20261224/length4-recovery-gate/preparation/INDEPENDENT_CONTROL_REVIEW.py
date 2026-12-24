#!/usr/bin/env python3
"""Independent frozen Length4 metadata review; no gate import or proof execution."""
import sys
def guard(e,a):
 if e.startswith(("subprocess.","socket.","os.exec","os.spawn")) or e in {"os.system","os.fork","os.posix_spawn"}:raise RuntimeError("METADATA_ONLY:"+e)
sys.addaudithook(guard)
from pathlib import Path
import ast,hashlib,json,re
W=Path("/workspace/scratch/075963184f49");R=W/"manager88_k1_length4_recovery_gate";P=R/"packet";M=W/"manager88-k1-window-retention"
pins={"packet/gate.py":"28d4bddea6cc78533d2012661f808aa5d8f38b289e4115189369f501e56aa700","packet/length_dependencies.py":"8d0c48078cc1f89eb28c428488e286959db5406a65c337e80f47c6a3da39dc49","packet/manifest.json":"14b3ced78a530af7d0548193f18eb9e80baf11710c140704081d6e42a745c3b8","workflow.yml.txt":"bf97ff26fc0993be4e006d08f6ca4055331526e8760304c0309b58088f34a1ef","PUBLICATION_MAP.json":"5ea0db26232eb99169ea2945a624b2f9d6973900e1e0db3106fed170b2cdd563","PUBLICATION_TEXTS.json":"092d1d1d5a8fe86ef5f0a7520735d34f840fbbd71f6f83bd86b5e19f9dd19abd"}
checks=[]
def h(b):return hashlib.sha256(b).hexdigest()
def ck(n,v):
 checks.append({"check":n,"pass":bool(v)})
 if not v:raise AssertionError(n)
def j(p):return json.loads(p.read_bytes())
out={"status":"NOT_ACCEPTED","reviewer":"/root/loaded11_gate_prepare","native_processes":0,"network_calls":0,"remote_mutations":0,"gate_imported":False,"author_preflight_reexecuted":False,"old_mathematical_proofs_repeated":False,"new_mathematical_acceptance":False}
try:
 for n,s in pins.items():ck("frozen "+n,h((R/n).read_bytes())==s)
 c=j(P/"manifest.json");g=(P/"gate.py").read_text();w=(R/"workflow.yml.txt").read_text()
 for group in ["controls","input_files"]:
  for n,s in c[group].items():ck(group+" "+n,h((P/n).read_bytes())==s)
 ck("complete packet closure",{str(p.relative_to(P)) for p in P.rglob("*") if p.is_file() and "__pycache__" not in p.parts}==set(c["controls"])|set(c["input_files"])|{"manifest.json"})
 for n in ["base_gate.py","prior_reuse.py","runtime_inputs.py"]:ck("unchanged established helper "+n,(P/n).read_bytes()==(W/"manager88_k1_loaded11_hosted_gate/repair-v2/packet"/n).read_bytes())
 ck("owner fence task",c["task_id"]=="p196-k1-lengthtransport4-exclusive-lean-verification" and (c["verification_owner"],c["verification_fence"],c["owner_assignment_event"])==(88,2,5045))
 ck("parent",c["publication_parent"]=="b7a57fd8ffb58cf1934c60f3f17b266e6a46d6dc")
 old=W/"manager88_k1_program_adapter/length_transport"
 for n in ["LengthTransport.lean.txt","LengthTransportImportedAudit.lean.txt"]:ck("canonical unchanged "+n,(P/n).read_bytes()==(old/n).read_bytes())
 a=(P/"LengthTransportImportedAudit.lean.txt").read_bytes();e=(P/"ImportedAudit.lean.txt").read_bytes();ends=c["endpoints"]
 ck("exact305-byte append",e==a+("\n"+"".join("#check @"+n+"\n" for n in ends)).encode() and len(e)-len(a)==305)
 ck("four full examples and queries",len(re.findall(r"(?m)^example\b",a.decode()))==4 and re.findall(r"(?m)^#print axioms (\S+)",a.decode())==ends)
 apps=re.findall(r":=\s*\n\s*(P196[\w.]+)\s*\n([^\n]+)",a.decode());args=[re.findall(r"\((\w+)\s*:=\s*(\w+)\)",line) for _,line in apps]
 ck("all23 original explicit arguments",[x[0] for x in apps]==ends and [[x for x,y in row] for row in args]==[["L","A"],["L","A","N","M","hres","t"],["L","A","N","M","assigned","H","digits","hres"],["L","A","N","assigned","H","digits","hres"]] and all(x==y for row in args for x,y in row))
 expected=j(M/"LENGTH4_INDEPENDENT_EXPECTED_INPUTS.json")["pairs"];actual=c["expected_dependency_bindings"]
 ck("seven exact import names",[x["module"] for x in actual]==[x["module"] for x in expected] and len(actual)==7)
 for x,y in zip(actual,expected):ck("pair "+x["module"],all(x[k+"_sha256"]==y[k]["sha256"] and x[k+"_bytes"]==y[k]["bytes"] for k in ["source","object"]))
 ck("genuine Loaded provider",c["archives"]["loaded11"]["artifact_id"]==17806153052 and c["archives"]["loaded11"]["sha256"]=="c478a0fe898a9820a013e33ab2d653db84be3c4cf846bb9e212b4ef578089924")
 prior=j(M/"loaded11_run_51680732175/extracted/packet-source/manifest.json")
 ck("same runtime identities",c["runtime"]==prior["runtime"] and c["archives"]["runtime"]==prior["archives"]["runtime"])
 ck("strict policy",c["policy"]=={"allowed_axioms":["propext","Classical.choice","Quot.sound"],"memory_bytes":2147483648,"stage_wall_seconds":30,"threads":1} and c["whole_native_wall_seconds"]==120)
 ck("strict flags",c["native_flags"]==["-j1","-s65536","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"])
 ck("three new zero old",c["native_stage_count"]==3 and all(c[k]==0 for k in ["dependency_compilations","dependency_replays","checker_builds","runtime_builds"]))
 t=ast.parse(g);cl=next(x for x in t.body if isinstance(x,ast.ClassDef) and x.name=="Gate");run=next(x for x in cl.body if isinstance(x,ast.FunctionDef) and x.name=="run_length4");main=next(x for x in t.body if isinstance(x,ast.FunctionDef) and x.name=="main")
 rt=ast.get_source_segment(g,run);mt=ast.get_source_segment(g,main);calls=[x for x in ast.walk(run) if isinstance(x,ast.Call) and isinstance(x.func,ast.Attribute) and x.func.attr=="stage"]
 ck("exact three call sites",[ast.literal_eval(x.args[0]) for x in calls]==["01-compile","02-replay","03-imported-audit"])
 vp=mt.index("validate_packet(c,packet)");ck("guards before providers",all(mt.index(x)<vp for x in ["GITHUB_ACTIONS","GITHUB_REPOSITORY","GITHUB_RUN_ATTEMPT","GITHUB_EVENT_NAME","GITHUB_REF","a.allocation!=allocation"]) and vp<mt.index("inputs=Inputs(")<mt.index("deps=load_seven(")<mt.index("gate.run_length4()"))
 ck("fresh target and boundary checks","No target object may precede its compilation" in g and "An original import object changed" in rt and "before-bindings.json" in rt and "after-bindings.json" in rt)
 ck("complete axiom/type guards","set(observed)==set(self.c['endpoints'])" in rt and "all(set(v)<=ALLOWED" in rt and "require(printed==self.c['endpoints']" in rt)
 assignment=next(x for x in ast.walk(run) if isinstance(x,ast.Assign) and any(isinstance(y,ast.Name) and y.id=="display_names" for y in x.targets));pattern=ast.literal_eval(assignment.value.args[0])
 log=(M/"worddfs7_run_51682436639/extracted/logs/03-imported-audit.log").read_text();known=j(M/"worddfs7_run_51682436639/extracted/module-acceptance.json")["endpoints"];ns="P196.K1WindowRetention.DFS."
 ck("fixed parser on genuine short-at logs",[n if n.startswith(ns) else ns+n for n in re.findall(pattern,log)]==known)
 ck("attempt1 same75 workflow","branches: [research/serotine75-k1-pairsum-verify-20261224]" in w and "if: github.run_attempt == 1" in w and "persist-credentials: false" in w)
 ck("one launch two pins",w.count('python3 -B "$P196_R88_PACKET/gate.py" --execute')==1 and w.count(pins["packet/manifest.json"])==2)
 ck("always evidence",w.count("if: always()")==2 and "retention-days: 90" in w and "if-no-files-found: error" in w)
 pm=j(R/"PUBLICATION_MAP.json");texts=j(R/"PUBLICATION_TEXTS.json");by={x["path"]:x for x in texts};ck("68 unique bodies",len(texts)==len(by)==68 and len(pm["files"])==67)
 for x in pm["files"]:
  b=(R/x["local"]).read_bytes();y=by[x["destination"]];ck("published "+x["local"],len(b)==x["bytes"]==y["bytes"] and h(b)==x["sha256"]==y["sha256"] and b==y["content"].encode())
 ck("map self",by[pm["self_destination"]]["content"].encode()==(R/"PUBLICATION_MAP.json").read_bytes())
 ck("single workflow",[n for n in by if n.startswith(".github/workflows/")]==[".github/workflows/serotine75-k1-pairsum.yml"])
 ck("all packet files mapped",{str(p.relative_to(R)) for p in P.rglob("*") if p.is_file() and "__pycache__" not in p.parts}<={x["local"] for x in pm["files"]})
 ck("restoration25 independently reviewed",j(M/"LENGTH4_HELD77_RESTORATION_REVIEW.json")["status"]=="PASS_EXACT_25_HELD77_BLOB_RESTORATION")
 ck("historical versus active binding explicit","Norm compilation omitted warningAsError" in c["historical_qualification"] and "repaired LoadedTables39803/object1e068" in c["historical_qualification"] and c["held77_provenance"]["historical_controls_executed"] is False)
 for n,s in pins.items():ck("unchanged after review "+n,h((R/n).read_bytes())==s)
 out.update({"status":"PASS_FROZEN_LENGTH4_CONTROL_REVIEW","frozen_hashes":pins,"verification_owner":88,"verification_fence":2,"owner_assignment_event":5045,"publication_parent":c["publication_parent"],"existing_pairs":7,"planned_native_stages":3,"full_expected_contracts":4,"explicit_arguments":23,"published_files":68,"unresolved_defects":[],"resolved_findings":["25 held77 bodies restored exactly after one transport LF.","Type parser accepts optional @ and short/full names while retaining exact ordered four-name coverage."],"design_inspection":"Complete new controller and seven-pair selector read. Genuine c478 acceptance and all original receipts are required; seven exact pairs restored without fallback compile; target absent before compilation; SAME object replay; complete intended four-type/axiom audit; source/object and compiler/checker boundary bindings; established fail-closed resource runner unchanged. Original Loaded01221 notes remain inert provenance; active Loaded39803/object1e068 supersedes them.","author_preflight":"Author138 evidence retained; root separately executed it. No attribution of those138 to this independent review.","remaining":"Root publication/activation and actual native result review; no Length4 acceptance is asserted here.","original_decimal196_status":"UNDECIDED","canonical_integration":False})
except Exception as e:out["failure"]=type(e).__name__+": "+str(e)
finally:
 out["check_count"]=len(checks);out["checks"]=checks;out["executable_sha256"]=h(Path(__file__).read_bytes());p=R/"INDEPENDENT_CONTROL_REVIEW.json";p.write_text(json.dumps(out,indent=2,sort_keys=True)+"\n");b=p.read_bytes();print(json.dumps({"status":out["status"],"checks":len(checks),"failure":out.get("failure"),"path":str(p),"bytes":len(b),"sha256":h(b),"executable_sha256":out["executable_sha256"]}))
if out["status"]!="PASS_FROZEN_LENGTH4_CONTROL_REVIEW":sys.exit(1)

