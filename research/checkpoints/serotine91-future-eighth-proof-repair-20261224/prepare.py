from pathlib import Path
import hashlib,json,subprocess,os,re,difflib
B=Path(__file__).resolve().parent; ROOT=B.parent.parent; W=B/'work'
def sha(b): return hashlib.sha256(b).hexdigest()
expected=json.loads((B/'EXPECTED_IMPORTS.json').read_text())
paths=[ROOT/p for p in subprocess.check_output(['rg','--files','research_cache'],cwd=ROOT,text=True).splitlines()]
index={}
for p in paths:index.setdefault(p.name,[]).append(p)
staged={};missing=[]
for mod,pins in expected.items():
 row={}
 for ext,key in [('.lean','source_sha256'),('.olean','object_sha256'),('.trace','trace_sha256')]:
  if key not in pins:continue
  name=mod.rsplit('.',1)[-1]+ext
  candidates=index.get(name,[])+(index.get(name+'.txt',[]) if ext=='.lean'else [])
  found=None
  for p in candidates:
   if not p.exists():continue
   if sha(p.read_bytes())==pins[key]:found=p;break
  if found is None:missing.append({'module':mod,'extension':ext,'sha256':pins[key]});continue
  dst=W/(mod.replace('.','/')+ext);dst.parent.mkdir(parents=True,exist_ok=True)
  if dst.exists():assert sha(dst.read_bytes())==pins[key]
  else:dst.symlink_to(found)
  row[ext]={'source_path':str(found),'staged_path':str(dst),'bytes':found.stat().st_size,'sha256':pins[key]}
 staged[mod]=row
report={'status':'MISSING_ACCEPTED_IMPORT_FILES'if missing else'EXACT_ACCEPTED_IMPORTS_STAGED','imports':staged,'missing':missing,'old_compilations':0,'old_replays':0}
(B/'PREPARATION.json').write_text(json.dumps(report,indent=2)+'\n')
src=(B/'ElevenSixFourteenFutureEighthCuts.r1.lean.txt').read_bytes()
original=(B/'ElevenSixFourteenFutureEighthCuts.original.lean.txt').read_bytes()
audit=(B/'ImportedAudit.lean.txt').read_bytes()
print(json.dumps({'imports':len(staged),'missing':missing,'source_bytes':len(src),'source_sha256':sha(src),'original_sha256':sha(original),'audit_sha256':sha(audit)}))
