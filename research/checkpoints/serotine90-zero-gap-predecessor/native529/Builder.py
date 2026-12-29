from pathlib import Path
import json,hashlib,zipfile,base64,io
root=Path('/workspace/scratch/0650993c5835')
paths=[
 ("audit-only/global-low-completion",root/".root-epsilon-native/global-low-namespace-full-audit-only-v2","PASS"),
 ("partial/g7-sixth-four-candidates",root/".root-epsilon-native/g7-compact-sixth-context-exact-v2","FAILED_OR_INTERRUPTED")
]
def ident(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
files=[];members=[];outcomes=[]
for label,p,status in paths:
 r=json.loads((p/'RESULT.json').read_text())
 assert r['status']==status
 if status=='PASS':assert len(r['stages'])==3 and all(s['returncode']==0 for s in r['stages'])
 else:assert len(r['stages'])==2 and r['stages'][0]['returncode']==0 and r['stages'][1]['returncode']==-9 and r['stages'][1]['timeout']
 outcomes.append({'path':label,'module':r['module'],'status':r['status'],'result':ident((p/'RESULT.json').read_bytes()),'object':r['object']['identity'],'source':r['source']['identity'],'new_native_stages':r.get('native_subprocesses',len(r['stages'])),'reused_successful_stages':r.get('reused_successful_stages',0)})
 for f in sorted(p.rglob('*')):
  if f.is_file() and not f.is_symlink() and f.suffix!='.pyc':
   name=label+'/'+str(f.relative_to(p));b=f.read_bytes()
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
manifest={
 'schema':'p196.cp529-native-evidence.v1',
 'archive':{'filename':'P196_CP529_Native_Evidence.zip',**ident(raw)},
 'outcomes':outcomes,'member_count':len(members),'members':members,
 'dependencies':[{'commit':'fd8fa48a387bca9b010b3ce61b08cd73af931441','carrier':'422e8098c7784ec72263f9e39dcbea8b694e5a5b','purpose':'Exact original GlobalLow source4042864b, object98746c99, successful source/official stages and original failed full audit; current audit-only receipt completes this same object.'},
 {'git_blob':'e8a9bba99819d12690c996d5adf9ff9dacad3d82','purpose':'Exact selected GlobalLow full audit, already anchored at CP528.'}],
 'qualification':'GlobalLow completion reuses its exact original successful source/official stages and object without repetition. The compact sixth-candidate module is unaccepted: original compilation passed, official unchanged-object checking timed out, full audit was not invoked. Its successful compile and exact object are preserved for scoped continuation; no recompile of that same source is needed. Complete recorded source/object/audit custody is through this archive and the exact earlier dependency carrier. No global P196 theorem is claimed.',
 'accepted_provider_rebuilds':0,'accepted_provider_replays':0
}
(root/'.p196-runtime/P196_CP529_Native_Evidence.zip').write_bytes(raw)
(root/'.p196-runtime/CP529_NATIVE_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
encoded=base64.b64encode(raw).decode();parts=(len(encoded)+399999)//400000
for i in range(parts):(root/f'.p196-runtime/CP529_NATIVE_PART_{i}.b64').write_text(encoded[i*400000:(i+1)*400000])
print(json.dumps({'archive':manifest['archive'],'member_count':len(members),'parts':parts,'outcomes':outcomes}))
