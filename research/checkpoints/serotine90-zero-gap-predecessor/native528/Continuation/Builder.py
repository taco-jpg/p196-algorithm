from pathlib import Path
import json,hashlib,zipfile,base64,io
root=Path('/workspace/scratch/0650993c5835')
paths=[("accepted/g7-terminal-actual-original22",root/".root-epsilon-native/g7-terminal-actual-explicit-width-transports-v3","PASS"),("partial/original-global-low-interface",root/".root-epsilon-native/terminal-global-fourth-low-original-palindrome-v1","FAILED_OR_INTERRUPTED")]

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
manifest={'schema':'p196.cp528Continuation-native-evidence.v1','archive':{'filename':'P196_CP528Continuation_Native_Evidence.zip',**ident(raw)},'outcomes':outcomes,'member_count':len(rows),'members':rows,'qualification':'One newly accepted full original22 terminal actual endpoint; the original GlobalLow source/object and successful compile/replay are preserved as PARTIAL because its full audit failed. No GlobalLow endpoint is admitted in this carrier. Complete exact original source/object, three strict gates, full imported audit and plan are preserved. Accepted providers are reused through exact identity checks and are not rebuilt or replayed. The prior interrupted G15 attempt remains UNKNOWN and is excluded from accepted evidence.'}
(root/'.p196-runtime/P196_CP528Continuation_Native_Evidence.zip').write_bytes(raw)
(root/'.p196-runtime/CP528Continuation_NATIVE_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
encoded=base64.b64encode(raw).decode();parts=(len(encoded)+399999)//400000
for i in range(parts):(root/f'.p196-runtime/CP528Continuation_NATIVE_PART_{i}.b64').write_text(encoded[i*400000:(i+1)*400000])
print(json.dumps({'archive':manifest['archive'],'members':len(rows),'parts':parts,'outcomes':outcomes}))
