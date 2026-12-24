#!/usr/bin/env python3
"""Exact source-only tactic availability audit; no Lean/checker invocation."""
from pathlib import Path
import hashlib,json,re,zipfile
ROOT=Path("/workspace/scratch/ee28969dc423")
OUT=Path(__file__).resolve().parent
MAN=ROOT/"evidence/future5_preparation/inputs/accepted_input_manifest.json"
LOC=ROOT/"evidence/future5_preparation/inputs/input_byte_locators.json"
CONSUMER=ROOT/"evidence/future5_preparation/sources/P196/NeutralNineCap/EightBulkForcedPrefixInletMismatch.lean.txt"
NEW=ROOT/"evidence/depth2_run_51668827495/snapshot/new-module/P196/NeutralNineCap/EightBulkWidthTwoActualInletPathExclusion.lean.txt"
RUNTIME=Path("/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/src/lean")
def sha(b):return hashlib.sha256(b).hexdigest()
def pin(p):
    b=p.read_bytes();return {"path":str(p),"bytes":len(b),"sha256":sha(b)}
m=json.loads(MAN.read_text());l=json.loads(LOC.read_text())
need=lambda x,msg:None if x else (_ for _ in ()).throw(RuntimeError(msg))
need(sha(MAN.read_bytes())=="0d567c729cbfa0858849fe46b7c2e2ead60be9e5ed3eefee8429d36e8889dd9b","Input manifest changed")
project={};files=[];archives={}
for row in l["required_overlay_files"]:
    if row["role"]!="source":continue
    key=row["verification_archive_key"];archive=l["local_archives_indexed"][key]
    if key not in archives:archives[key]=zipfile.ZipFile(archive["path"])
    chain=row["locator"]["archive_member_chain"];need(len(chain)==1,"Unexpected nested archive locator")
    b=archives[key].read(chain[0]);need(len(b)==row["expected_bytes"] and sha(b)==row["expected_sha256"],"Source member differs")
    project[row["module"]]=b.decode()
    files.append({"module":row["module"],"sha256":sha(b),"bytes":len(b),"archive_key":key,"archive":archive["path"],"member":chain[0]})
for z in archives.values():z.close()
b=NEW.read_bytes();need(sha(b)=="a364df36d5624385ee542891e31d23abcf78b92676ac9005672fded40c7ca72d","Accepted113th source differs")
module="P196.NeutralNineCap.EightBulkWidthTwoActualInletPathExclusion";project[module]=b.decode();files.append({"module":module,**pin(NEW)})
def imports(s):return [x for line in s.splitlines() if re.match(r"^\s*import\s+",line) for x in re.sub(r"^\s*import\s+","",line).split()]
known={x["module"]:x["imports"] for x in m["imports"]};known[module]=["P196.NeutralNineCap.EightBulkBaseDomainCache"]
for n,s in project.items():need(imports(s)==known[n],"Import header differs: "+n)
consumer=CONSUMER.read_text();visited=set();external=set()
def visit(n):
    if not n.startswith("P196."):external.add(n);return
    need(n in project,"Unbound import: "+n)
    if n in visited:return
    visited.add(n)
    for dep in known[n]:visit(dep)
for n in imports(consumer):visit(n)
need(len(project)==113 and visited==set(project),"Forced consumer closure differs from113")
project_hits=[];registration_candidates=[]
reg=re.compile(r"^\s*(?:(?:local|scoped|private)\s+)?(?:macro|macro_rules|syntax|elab|elab_rules|initialize|builtin_initialize)\b|register(?:Builtin|Tactic|Parser|Syntax)|builtin_tactic|tactic_alt|addTactic",re.M)
for n,s in sorted(project.items()):
    lines=s.splitlines()
    for i,line in enumerate(lines,1):
        if re.search(r"\bby_contra\b",line):project_hits.append({"module":n,"line":i,"text":line})
        if reg.search(line):registration_candidates.append({"module":n,"line":i,"context":lines[max(0,i-3):min(len(lines),i+2)]})
runtime_files=[];runtime_hits=[]
for prefix in ["Init","Lean","Std"]:
    for p in sorted((RUNTIME/prefix).rglob("*.lean")):
        b=p.read_bytes();runtime_files.append(pin(p))
        for i,line in enumerate(b.decode().splitlines(),1):
            if re.search(r"\bby_contra\b|theorem byContradiction|def byContradiction",line):
                runtime_hits.append({"path":str(p),"sha256":sha(b),"line":i,"text":line})
core=RUNTIME/"Init/Classical.lean";lines=core.read_text().splitlines()
replacement=[{"line":i,"text":line} for i,line in enumerate(lines,1) if "theorem byContradiction" in line]
result={"schema":"p196-forced3-source-only-tactic-closure-audit-v1","status":"SOURCE_AUDIT_COMPLETE_REVIEW_REQUIRED","consumer":pin(CONSUMER),"accepted_input_manifest":pin(MAN),"byte_locators":pin(LOC),"project_dependency_count":len(project),"forced_consumer_reachable_project_count":len(visited),"runtime_imports":sorted(external),"project_sources":files,"project_by_contra_occurrences":project_hits,"project_registration_candidates":registration_candidates,"runtime_source_file_count":len(runtime_files),"runtime_source_inventory_sha256":sha((json.dumps(runtime_files,sort_keys=True,separators=(",",":"))+"\n").encode()),"runtime_by_contra_or_replacement_occurrences":runtime_hits,"replacement_lemma_source":pin(core),"replacement_lemma_declaration":replacement,"native_processes_launched":0,"graph_queries":0,"old_proofs_rebuilt":0,"old_proofs_replayed":0,"forced3_actual_compile_attempted":False,"proof_credit":0}
OUT.mkdir(parents=True,exist_ok=True)
(OUT/"closure_tactic_audit.json").write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
(OUT/"runtime_source_inventory.json").write_text(json.dumps(runtime_files,indent=2,sort_keys=True)+"\n")
print(json.dumps({"project_dependencies":len(project),"reachable":len(visited),"project_by_contra":project_hits,"registration_candidates":registration_candidates,"runtime_sources":len(runtime_files),"runtime_matches":runtime_hits,"replacement":replacement,"audit_sha256":sha((OUT/"closure_tactic_audit.json").read_bytes())}))
