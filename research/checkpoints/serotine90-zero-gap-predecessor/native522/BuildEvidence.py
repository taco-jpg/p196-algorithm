from pathlib import Path
import json,hashlib,zipfile,base64,io
root=Path('/workspace/scratch/0650993c5835')
paths=[
 ("accepted/eight-sixth",root/".root-epsilon-native/incoming-zero-epsilon-eight-sixth-v1","PASS"),
 ("accepted/sixteen-one",root/".root-epsilon-native/incoming-sixteen-one-sixth-private-name-v4","PASS"),
 ("accepted/seventh-obstruction",root/".root-epsilon-native/incoming-sixteen-one-seventh-obstruction-v1","PASS"),
 ("accepted/low-four-five-raw",root/".root-epsilon-native/low-four-five-fifth-raw-v1","PASS"),
 ("accepted/low-four-five-actual",root/".root-epsilon-native/low-four-five-actual-original21-v1","PASS"),
 ("accepted/fifth-eighteen",root/".root-epsilon-native/incoming-zero-epsilon-fifth-eighteen-hr-v2","PASS"),
 ("accepted/older-zero-actual",root/".root-epsilon-native/incoming-older-zero-fifth-replay-audit-v2","PASS"),
 ("accepted/older-zero-history",root/".root-epsilon-native/incoming-s12-older-zero-fifth-history-v1","PASS"),
 ("failed/fifth-eighteen-original",root/".root-epsilon-native/incoming-zero-epsilon-fifth-eighteen-v1","FAILED_OR_INTERRUPTED"),
 ("failed/output-nine-original",root/".root-epsilon-native/prior-output-nine-original-v1","FAILED_OR_INTERRUPTED"),
 ("failed/main20-audit-resume",root/".root-epsilon-native/main20-unchanged-audit-resume-v1","FAILED_OR_INTERRUPTED")]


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
manifest={'schema':'p196.cp522-native-evidence.v1','archive':{'filename':'P196_CP522_Native_Evidence.zip',**ident(raw)},'outcomes':outcomes,'member_count':len(rows),'members':rows,'qualification':'Eight newly accepted target modules. OlderZero resume retains original compile/object from CP521 original carrier and adds only replay/full audit. Failed FifthEighteen, old output9 and Main20 audit resume retained. Exact external original target paths are bound by resume RESULT and previous CP521 carrier; no accepted provider copies/rebuilds/replays.'}
(root/'.p196-runtime/P196_CP522_Native_Evidence.zip').write_bytes(raw)
(root/'.p196-runtime/CP522_NATIVE_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
encoded=base64.b64encode(raw).decode();parts=(len(encoded)+399999)//400000
for i in range(parts):(root/f'.p196-runtime/CP522_NATIVE_PART_{i}.b64').write_text(encoded[i*400000:(i+1)*400000])
print(json.dumps({'archive':manifest['archive'],'members':len(rows),'parts':parts,'outcomes':outcomes}))
