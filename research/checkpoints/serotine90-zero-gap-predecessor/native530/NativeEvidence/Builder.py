from pathlib import Path
import json,hashlib,zipfile,base64,io
root=Path('/workspace/scratch/0650993c5835')
p=root/'.root-epsilon-native/g7-compact-isolated-scalar-proofs-v3'
def ident(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
r=json.loads((p/'RESULT.json').read_text())
assert r['status']=='PASS' and len(r['stages'])==3 and all(s['returncode']==0 for s in r['stages'])
for key in ['source','audit','object']:
 assert ident(Path(r[key]['path']).read_bytes())==r[key]['identity'],key
files=[];members=[]
for f in sorted(p.rglob('*')):
 if f.is_file() and not f.is_symlink() and f.suffix!='.pyc':
  name='accepted/g7-compact-sixth/'+str(f.relative_to(p));b=f.read_bytes()
  files.append((name,b));members.append({'path':name,**ident(b)})
buf=io.BytesIO()
with zipfile.ZipFile(buf,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for n,b in files:
  i=zipfile.ZipInfo(n,(2026,12,24,0,0,0));i.compress_type=zipfile.ZIP_DEFLATED
  z.writestr(i,b,compresslevel=9)
raw=buf.getvalue()
with zipfile.ZipFile(io.BytesIO(raw)) as z:
 assert z.namelist()==[n for n,b in files]
 for n,b in files:assert z.read(n)==b
manifest={'schema':'p196.cp530-native-evidence.v1','archive':{'filename':'P196_CP530_Native_Evidence.zip',**ident(raw)},'member_count':len(members),'members':members,'outcomes':[{'module':r['module'],'status':r['status'],'result':ident((p/'RESULT.json').read_bytes()),'source':r['source']['identity'],'audit':r['audit']['identity'],'object':r['object']['identity'],'stages':r['stages'],'observed_axioms':r['observed_axioms']}],'qualification':'Exact original accepted Compact6319 source/object/three gates. Earlier unaccepted source7aba and compiled object001516 remain preserved in CP529; no successful stage or provider is repeated. Full public types and full audit unchanged. GlobalActual and full G7 exclusion remain pending. P196 OPEN.','accepted_provider_rebuilds':0,'accepted_provider_replays':0}
(root/'.p196-runtime/P196_CP530_Native_Evidence.zip').write_bytes(raw)
(root/'.p196-runtime/CP530_NATIVE_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
encoded=base64.b64encode(raw).decode();parts=(len(encoded)+399999)//400000
for i in range(parts):(root/f'.p196-runtime/CP530_NATIVE_PART_{i}.b64').write_text(encoded[i*400000:(i+1)*400000])
print(json.dumps({'archive':manifest['archive'],'member_count':len(members),'parts':parts}))
