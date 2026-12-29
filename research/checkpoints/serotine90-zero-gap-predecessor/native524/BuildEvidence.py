from pathlib import Path
import json,hashlib,zipfile,base64,io
root=Path('/workspace/scratch/0650993c5835')
paths=[
 ("accepted/g7-boundary",root/".root-epsilon-native/g7-boundary-ancestor-strict-simp-v2","PASS"),
 ("accepted/s12-sixteen-zero",root/".root-epsilon-native/incoming-s12-sixteen-zero-qualified-prefix-v4","PASS"),
 ("accepted/s12-fixed-sixth",root/".root-epsilon-native/incoming-s12-zero-fixed-sixth-direct-width-v1","PASS"),
 ("accepted/s12-eighteen",root/".root-epsilon-native/incoming-s12-zero-eighteen-direct-width-v1","PASS"),
 ("accepted/s12-seventeen",root/".root-epsilon-native/incoming-s12-sixteen-seventeen-direct-width-v1","PASS"),
 ("failed/g7-boundary-original",root/".root-epsilon-native/g7-boundary-ancestor-v1","FAILED_OR_INTERRUPTED"),
 ("failed/s12-sixteen-zero-width",root/".root-epsilon-native/incoming-s12-sixteen-zero-width-proof-v2","FAILED_OR_INTERRUPTED"),
 ("failed/s12-sixteen-zero-diagnostic",root/".root-epsilon-native/incoming-s12-sixteen-zero-phase-diagnostic-v3","FAILED_OR_INTERRUPTED")]

files=[];rows=[];outcomes=[]
def ident(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
for label,p,status in paths:
 r=json.loads((p/'RESULT.json').read_text())
 assert r['status']==status
 if status=='PASS':assert len(r['stages'])==3 and all(s['returncode']==0 for s in r['stages'])
 outcomes.append({'path':label,'module':r['module'],'status':r['status'],'result':ident((p/'RESULT.json').read_bytes())})
 for f in sorted(p.rglob('*')):
  if f.is_file() and not f.is_symlink() and f.suffix!='.pyc':
   name=label+'/'+str(f.relative_to(p));b=f.read_bytes()
   rows.append({'path':name,**ident(b)});files.append((name,b))
buf=io.BytesIO()
with zipfile.ZipFile(buf,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for n,b in files:z.writestr(n,b)
raw=buf.getvalue()
with zipfile.ZipFile(io.BytesIO(raw)) as z:
 assert z.namelist()==[n for n,b in files]
 for n,b in files:assert z.read(n)==b
manifest={'schema':'p196.cp524-native-evidence.v1','archive':{'filename':'P196_CP524_Native_Evidence.zip',**ident(raw)},'outcomes':outcomes,'member_count':len(rows),'members':rows,'qualification':'Five newly accepted target modules and three actual failed attempts. Complete original source, object, three strict gates and full imported audits are preserved. Diagnostic source retains exact phase markers; final local name qualification and preventive width-only deltas are separately bound. No accepted provider native repetition.'}
(root/'.p196-runtime/P196_CP524_Native_Evidence.zip').write_bytes(raw)
(root/'.p196-runtime/CP524_NATIVE_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
encoded=base64.b64encode(raw).decode();parts=(len(encoded)+399999)//400000
for i in range(parts):(root/f'.p196-runtime/CP524_NATIVE_PART_{i}.b64').write_text(encoded[i*400000:(i+1)*400000])
print(json.dumps({'archive':manifest['archive'],'members':len(rows),'parts':parts,'outcomes':outcomes}))
