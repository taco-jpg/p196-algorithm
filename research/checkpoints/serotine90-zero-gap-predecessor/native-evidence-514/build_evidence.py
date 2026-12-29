from pathlib import Path
import json,hashlib,zipfile,base64,io
root=Path('/workspace/scratch/0650993c5835'); work=root/'.root-epsilon-native'
attempts=['epsilon0-flat-v3','epsilon1-growing-p-supplier-v1','epsilon1-growing-p-supplier-v2','epsilon1-growing-p-history-v1','epsilon1-growing-first-v1','epsilon1-q-supplier-v1','epsilon1-q-supplier-v2','epsilon0-h-growing-v1','epsilon0-h-growing-v2']
sources=[('epsilon/'+a,work/a) for a in attempts]+[('main-remaining-eight',root/'.p196-runtime/local-eight-fifteen-evidence')]
rows=[]; files=[]; outcomes=[]
def identity(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
for prefix,p in sources:
 result=json.loads((p/'RESULT.json').read_text())
 if result['status'] in ['STARTED','RUNNING']: raise RuntimeError('Still active: '+prefix)
 outcomes.append({'path':prefix,'status':result['status'],'module':result.get('module'),'result':identity((p/'RESULT.json').read_bytes())})
 for f in sorted(p.rglob('*')):
  if f.is_file() and not f.is_symlink() and f.suffix!='.pyc':
   data=f.read_bytes(); name=prefix+'/'+str(f.relative_to(p)); rows.append({'path':name,**identity(data)}); files.append((name,data))
buf=io.BytesIO()
with zipfile.ZipFile(buf,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for name,data in files: z.writestr(name,data)
raw=buf.getvalue()
with zipfile.ZipFile(io.BytesIO(raw)) as z:
 assert z.namelist()==[x[0] for x in files]
 for name,data in files: assert z.read(name)==data
manifest={'schema':'p196.cp514-native-evidence.v1','archive':{'filename':'P196_CP514_Native_Evidence.zip',**identity(raw)},'outcomes':outcomes,'member_count':len(rows),'members':rows,'qualification':'Exact new attempts only. Failed whole modules are unaccepted. Existing dependency symlinks are excluded; accepted source/object custody remains separately pinned.'}
(root/'.p196-runtime/P196_CP514_Native_Evidence.zip').write_bytes(raw)
(root/'.p196-runtime/CP514_NATIVE_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
encoded=base64.b64encode(raw).decode(); count=(len(encoded)+399999)//400000
for i in range(count): (root/f'.p196-runtime/CP514_NATIVE_PART_{i}.b64').write_text(encoded[i*400000:(i+1)*400000])
print(json.dumps({'archive':manifest['archive'],'members':len(rows),'parts':count,'outcomes':outcomes}))
