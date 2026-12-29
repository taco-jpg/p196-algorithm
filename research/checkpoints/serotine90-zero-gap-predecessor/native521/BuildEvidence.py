from pathlib import Path
import json,hashlib,zipfile,base64,io
root=Path('/workspace/scratch/0650993c5835')
paths=[
 ('accepted/main15',root/'.root-epsilon-native/main15-older-twelve-eighteen-actual-private-names-v4','PASS'),
 ('accepted/main16',root/'.root-epsilon-native/main16-older-six-nine-seven-fourth-fresh-v3','PASS'),
 ('accepted/main17',root/'.root-epsilon-native/main17-older-six-nine-three-six-fifth-selected-v1','PASS'),
 ('accepted/main18',root/'.root-epsilon-native/main18-older-twelve-eighteen-fifth-bound-v1','PASS'),
 ('accepted/main19',root/'.root-epsilon-native/main19-s12-actual-fifth-zero-theta-v1','PASS'),
 ('accepted/incoming-zero-sixth',root/'.root-epsilon-native/incoming-zero-epsilon-sixth-v1','PASS'),
 ('partial/main20-audit-timeout',root/'.root-epsilon-native/main20-terminal100-twelve-fifth-two-v1','FAILED_OR_INTERRUPTED'),
 ('partial/older-zero-actual-replay-timeout',root/'.root-epsilon-native/incoming-older-zero-fifth-actual-v1','FAILED_OR_INTERRUPTED'),
 ('failed/sixteen-one-original',root/'.root-epsilon-native/incoming-sixteen-one-sixth-v1','FAILED_OR_INTERRUPTED'),
 ('failed/sixteen-one-isolated',root/'.root-epsilon-native/incoming-sixteen-one-sixth-isolated-v2','FAILED_OR_INTERRUPTED')]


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
manifest={'schema':'p196.cp521-native-evidence.v1','archive':{'filename':'P196_CP521_Native_Evidence.zip',**ident(raw)},'outcomes':outcomes,'member_count':len(rows),'members':rows,'qualification':'Main15 through19 and incoming ZeroEpsilonSixth accepted. Original main20 compile/replay succeeded, full audit timed out and remains unaccepted. OlderZeroFifthActual original compile succeeded, replay timed out. Two SixteenOneSixth source attempts timed out with no diagnostic; no failure attribution to a proof leaf. All partial objects and original logs retained. Accepted provider copies/rebuilds/replays0.'}
(root/'.p196-runtime/P196_CP521_Native_Evidence.zip').write_bytes(raw)
(root/'.p196-runtime/CP521_NATIVE_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
encoded=base64.b64encode(raw).decode();parts=(len(encoded)+399999)//400000
for i in range(parts):(root/f'.p196-runtime/CP521_NATIVE_PART_{i}.b64').write_text(encoded[i*400000:(i+1)*400000])
print(json.dumps({'archive':manifest['archive'],'members':len(rows),'parts':parts,'outcomes':outcomes}))
