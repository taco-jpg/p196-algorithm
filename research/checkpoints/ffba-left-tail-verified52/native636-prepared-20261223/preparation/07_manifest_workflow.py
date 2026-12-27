from pathlib import Path
import hashlib,json,re,difflib
R=Path("/workspace/scratch/ffba608bf883/ffba_recovery91");B=R/"native635_reconstructed/sealed_author";O=R/"native636";C=O/"controls"
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def emit(rel,v):
 b=v if isinstance(v,bytes) else v.encode();p=O/rel;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,rel
 else:p.write_bytes(b)
 return pin(b)
def put(rel,v):return emit(rel,json.dumps(v,indent=2)+"\n")
files=[{"path":f.relative_to(C).as_posix(),"sha256":pin(f.read_bytes())["sha256"],"bytes":f.stat().st_size} for f in sorted(C.rglob("*")) if f.is_file() and f.name not in ["controls_manifest.json","workflow.template.yml.txt","SECTION_MANIFEST.json"]]
manifest={"schema":"p196-native636-runtime-controls-manifest/v1","status":"INACTIVE_FIXED1_PROVIDER_AND_CONTROL_REVIEW_REQUIRED","files":files,"python_asts":["run_new_targets.py","restore_runtime36.py","validate_static.py","trusted_build.py","install_runtime36.py","historical_inventory_downloader.py"],"provider_input_manifests":["provider_inputs/original635.json"],"compiler_calls":0,"checker_calls":0,"provider_calls":0,"ref_actions":0}
mp=put("controls/controls_manifest.json",manifest)
before=(B/"controls/workflow.template.yml.txt").read_text()
replacements={
 "8d679f4dfd57ccd7bd400ce9c42f214fd04026e6db3faf27d43c2767dd69d303":mp["sha256"],
 "Run5 fixed new targets in dependency order and retain the original prefix":"Run the single repaired target and retain its original evidence",
 "five_ten_sources_remaining":"five_exclusion_remaining","five-ten-sources":"five-exclusion",
 "native635":"native636","repair635":"repair636","original634":"original635","Original634":"Original635",
 "selected313":"selected317","copy313":"copy317","copy634":"copy635","exact313":"exact317","52030549422":"52037595427"}
pattern="|".join(re.escape(k) for k in sorted(replacements,key=len,reverse=True))
after=re.sub(pattern,lambda m:replacements[m.group()],before)
assert after.count("ci/ffba-five-exclusion-repair636-20261223")==2
wp=emit("controls/workflow.template.yml.txt",after)
a=before.splitlines(keepends=True);b=after.splitlines(keepends=True);ops=[]
for tag,i,j,k,l in difflib.SequenceMatcher(a=a,b=b,autojunk=False).get_opcodes():
 if tag!="equal":ops.append({"old_start":i,"new_start":k,"before":"".join(a[i:j]),"after":"".join(b[k:l])})
f=a[:];v=b[:]
for x in reversed(ops):
 f[x["old_start"]:x["old_start"]+len(x["before"].splitlines(keepends=True))]=x["after"].splitlines(keepends=True)
 v[x["new_start"]:x["new_start"]+len(x["after"].splitlines(keepends=True))]=x["before"].splitlines(keepends=True)
assert "".join(f)==after and "".join(v)==before
d=json.loads((O/"preparation/executable_delta_partial.json").read_bytes())
d["status"]="COMPLETE_INACTIVE_NATIVE636_EXECUTABLE_DELTA"
d["records"]["workflow.template.yml.txt"]={"baseline":pin(before.encode()),"current":wp,"changes":ops,"whole_forward_exact":True,"whole_inverse_exact":True,"workflow_activated":False}
d["records"]["copy_original635_selected317.py"]=json.loads((O/"provider/source_delta.json").read_bytes())
put("preparation/execution_delta.json",d)
excluded="!$"+"{{ runner.temp }}/p196_native636_original635_copy317/P196_Original635_52037595427.zip"
assert excluded in after and after.count("!$")==1
put("preparation/upload_exclusion.json",{"schema":"p196-native636-single-enclosing-archive-upload-exclusion/v1","status":"INACTIVE_TEMPLATE_ONLY","exact_line":excluded,"provider_download_destination":"P196_Original635_52037595427.zip","provider_work":"p196_native636_original635_copy317","artifact_id":17947780056,"artifact_bytes":1026860409,"copy_reads_unchanged":True,"deletion":False,"selected634_proof_bodies_and_runtime_retained":True,"all_controls_receipts_partial_native_evidence_retained":True,"nested_archive_opening":False})
print(json.dumps({"manifest":mp,"workflow":wp,"control_inputs":len(files),"workflow_hunks":len(ops),"activated":False},indent=2))
