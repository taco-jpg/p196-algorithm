from pathlib import Path
import hashlib,json,zipfile,io,re
root=Path('/workspace/scratch/8614d5bda595/p196-r17-generic-eight-attempts/ci51676522964')
raw=(root/'original-artifact.zip').read_bytes()
sha=lambda b:hashlib.sha256(b).hexdigest()
assert len(raw)==14582686 and sha(raw)=='75c61c610de20b90178df36e0904911effa14e5029552a4304c5bc0b59e1ff65'
z=zipfile.ZipFile(io.BytesIO(raw));assert z.testzip() is None
def get(s):
 hits=[n for n in z.namelist() if n==s or n.endswith('/'+s)];assert len(hits)==1,(s,hits)
 return z.read(hits[0])
base='r17-three-outer-run'
module='P196.Actual196NongrowthAdjacency.ThreeTenPredecessors'
stem=module.replace('.','/')
s=get(base+'/work/'+stem+'.lean');o=get(base+'/work/'+stem+'.olean');a=get(base+'/work/ThreeTenPredecessorsAudit.lean')
assert sha(s)=='57488faf3911ab18e8cc7dd33b4bb60666fe0671eedcb6de83fc2dc36e22a54d'
assert sha(o)=='e540febc82af9874ec8ed966d16323c3f524c5f79aacce9ce16a84e16138f511' and len(o)==608512
assert sha(a)=='644b13f392257c05cad9be280137404d9859bd062a8859fb94e17875e4cd3d04'
mp=base+'/modules/00-ThreeTenPredecessors/'
result_b=get(mp+'result.json');r=json.loads(result_b)
assert r['status']=='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS'
assert r['module']==module and r['source_sha256']==sha(s) and r['object_sha256']==sha(o) and r['audit_source_sha256']==sha(a)
assert r['source_commit']=='7bc5f2a1d0f395ed506d254361559216674b1a30' and r['workflow_run']=='51676522964'
assert r['native_processes']==3 and r['dependency_compilations']==r['dependency_replays']==r['fabricated_traces']==0
assert len(r['endpoints'])==4 and [x['stage'] for x in r['records']]==['compile','replay','audit']
files={stem+'.lean':s,stem+'.olean':o,'ImportedAudit.lean':a,'result.json':result_b}
for rec in r['records']:
 name=rec['stage'];jb=get(mp+'evidence/'+name+'.json');lb=get(mp+'evidence/'+name+'.log')
 assert json.loads(jb)==rec and rec['status']=='PASS' and rec['exit_code']==0
 assert rec['source_sha256']==sha(s) and rec['object_sha256']==sha(o) and rec['audit_source_sha256']==sha(a)
 assert sha(lb)==rec['log_sha256']
 if name!='compile':assert rec['input_object_sha256']==sha(o)
 files['evidence/'+name+'.json']=jb;files['evidence/'+name+'.log']=lb
rx=re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",re.S)
log=files['evidence/audit.log'].decode();pairs=rx.findall(log);axes={n:[v.strip() for v in t.split(',') if v.strip()] for n,t in pairs}
assert len(pairs)==4 and set(axes)==set(r['endpoints']) and axes==r['axioms'] and not rx.sub('',log).strip()
assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in axes.values())
before=json.loads(get(base+'/before.json'));after=json.loads(get(base+'/after.json'));whole=json.loads(get(base+'/result.json'))
assert before['dependencies']==after['dependencies'] and len(before['dependencies'])==6 and after['native_processes']==4
assert whole['accepted_modules']==[r] and whole['failed_module']=='P196.Actual196NongrowthAdjacency.OuterThreeBound'
for m,p in before['dependencies'].items():
 assert sha(get(base+'/work/'+m.replace('.','/')+'.lean'))==p['source_sha256']
 assert sha(get(base+'/work/'+m.replace('.','/')+'.olean'))==p['object_sha256']
for n in ['before.json','after.json','runtime-hydration.json','control.json']:
 files['original-'+n]=get(base+'/'+n)
files['evidence/dependency-reuse.json']=get(mp+'evidence/dependency-reuse.json')
binding={'status':'ACCEPTED_THREETEN_FOUR_ORIGINAL_ARTIFACT_BOUND','source_commit':r['source_commit'],'run_id':51676522964,'job_id':159741310845,'artifact_id':17805126751,'artifact_sha256':sha(raw),'artifact_bytes':len(raw),'artifact_members':len(z.infolist()),'module':module,'source_sha256':sha(s),'source_bytes':len(s),'object_sha256':sha(o),'object_bytes':len(o),'audit_source_sha256':sha(a),'audit_source_bytes':len(a),'endpoints':r['endpoints'],'axioms':axes,'records':r['records'],'accepted_native_stages':3,'old_imports_unchanged':6,'unfinished_module':'P196.Actual196NongrowthAdjacency.OuterThreeBound','unfinished_log_sha256':'1c8fd4d8a832aea93098d3e5287f9c116f0589fd7da0948e06a8af0aedfa3f65','native_commands_in_binder':0,'whole196_resolved':False}
files['ORIGIN.json']=(json.dumps(binding,indent=2,sort_keys=True)+'\n').encode()
target=root/'accepted-three-ten-products.zip'
with zipfile.ZipFile(target,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as out:
 for n,b in sorted(files.items()):
  info=zipfile.ZipInfo(n,(1980,1,1,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16;out.writestr(info,b)
portable=target.read_bytes()
manifest={'format':'portable exact original members plus identified ORIGIN metadata','archive_sha256':sha(portable),'archive_bytes':len(portable),'source_commit':r['source_commit'],'run_id':51676522964,'files':{n:{'sha256':sha(b),'bytes':len(b)} for n,b in sorted(files.items())},'native_commands':0}
(root/'accepted-three-ten-binding.json').write_text(json.dumps(binding,indent=2,sort_keys=True)+'\n')
(root/'accepted-three-ten-manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
print(json.dumps({'binding':binding,'manifest':manifest,'portable_git_blob':hashlib.sha1(b'blob '+str(len(portable)).encode()+b'\0'+portable).hexdigest()}))
