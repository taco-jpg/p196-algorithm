import base64,gzip,hashlib,json,re,tarfile
from pathlib import Path
out=Path(__file__).parent
base=Path('/workspace/scratch/p196-direct386-original8-L-native-v105')
def pin(p):
 n=p.stat().st_size;h=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b);g.update(b)
 return dict(bytes=n,sha256=h.hexdigest(),git_blob=g.hexdigest())
files=[];targets=[]
specs=[('GrowingPreviousNineOneBackInlet','a75a1351381186626dc2e147648edfba9d6a1e42','975573cf0026d6791600ee74fab2ba3ae9d2acd0',[14,14]),('FourGrowingPredecessors','7a599424e282777054f031dbfa04122addb4baf3','9698b4c462c5bd6e900f2374ac233c9684c0c969',[0,4,4])]
for mod,source,audit,arities in specs:
 src=base/'modules'/mod/'attempt-0001';r=json.loads((src/'RESULT.json').read_text())
 assert r['status']=='THREEPASS_EXACT_SELECTED_TARGET' and len(r['stages'])==3 and all(x['status']=='PASS' for x in r['stages'])
 assert r['selected']['source']['git_blob']==source and r['selected']['audit']['git_blob']==audit
 for q in r['outputs'].values():assert pin(Path(q['path']))['sha256']==q['sha256']
 log=(src/'logs/3-imported_full_audit.stdout').read_text();axioms={}
 audit_pattern=re.compile(r"^'([^'\n]+)' (does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",re.MULTILINE)
 for m in audit_pattern.finditer(log):
  assert m.group(1) not in axioms
  axioms[m.group(1)]=[] if m.group(2)=='does not depend on any axioms' else [x.strip() for x in m.group(3).split(',') if x.strip()]
 assert not audit_pattern.sub('',log).strip()
 assert len(axioms)==len(arities) and all(set(a)<={'propext','Classical.choice','Quot.sound'} for a in axioms.values())
 assert 'sorryAx' not in log
 auth=json.loads((src/'AUTHORIZATION.json').read_text())
 targets.append({'module':r['module'],'selected':r['selected'],'result':pin(src/'RESULT.json'),'arities':arities,'axioms':axioms,'stage_seconds':[x['active_seconds'] for x in r['stages']],'active_seconds':r['active_seconds'],'cleanup_seconds':r['cleanup_seconds'],'one_current_attempt':True,'native_stages':3,'exact_current_task':auth['exact_task'],'historical_preparation_claim_retained':r['claim'],'objects':r['outputs'],'source_edits':0,'audit_edits':0,'accepted_provider_replay':0,'foreign_history':'UNKNOWN_NOT_RESET, bounded checks only'})
 for p in sorted(src.rglob('*')):
  if not p.is_file():continue
  rel=p.relative_to(src)
  if 'objects' in rel.parts and p.name not in [mod+'.olean',mod+'.ilean']:continue
  files.append((mod+'/'+str(rel),p))
recovered=base/'recovered/neighbor-five-rank-accepted'
rr=json.loads((recovered/'RECOVERY.json').read_text())
assert rr['new_native_calls']==0 and rr['object']['git_blob']=='124d4c7c4b6c4825c118406d99c7f9e66475c0a2'
for p in sorted(recovered.rglob('*')):
 if p.is_file() and 'encoded-object' not in p.relative_to(recovered).parts:
  files.append(('existing-rank-recovery/'+str(p.relative_to(recovered)),p))
handoff={'schema':'direct386-two-exact-provider-native-and-existing-rank-recovery-v1','status':'TWO_EXACT_THREEPASS_AND_ONE_EXISTING_ACCEPTED_OBJECT_RECOVERY','targets':targets,'recovered_rank':rr,'total_new_native_stages':6,'total_new_target_attempts':2,'active_seconds':sum(x['active_seconds'] for x in targets),'cleanup_seconds':0,'new_inverse_or_old_comparison_replays':0,'old_rank_proof_replay':0,'original8_L':'UNCOMPILED','P196':'UNDECIDED'}
(out/'HANDOFF.json').open('x').write(json.dumps(handoff,indent=2)+'\n')
files.extend([('publication/BUILD_CAPSULE.py',Path(__file__)),('publication/HANDOFF.json',out/'HANDOFF.json')])
files.extend(('publication/history/'+p.name,p) for p in sorted((out/'history').glob('*')) if p.is_file())
index={'schema':'direct386-complete-two-targets-and-rank-file-index-v1','member_count':len(files),'files':[dict(path=n,**pin(p)) for n,p in files],'reused_dependency_objects_excluded':True}
(out/'FILE_INDEX.json').open('x').write(json.dumps(index,indent=2)+'\n')
files.append(('publication/FILE_INDEX.json',out/'FILE_INDEX.json'))
archive=out/'TwoProvidersAndRankRecovery.complete.tar.gz'
with archive.open('xb') as f:
 with gzip.GzipFile(filename='',mode='wb',fileobj=f,mtime=0) as gz:
  with tarfile.open(fileobj=gz,mode='w') as tf:
   for n,p in files:
    ti=tarfile.TarInfo(n);ti.size=p.stat().st_size;ti.mode=0o644;ti.mtime=0;ti.uid=ti.gid=0;ti.uname=ti.gname=''
    with p.open('rb') as h:tf.addfile(ti,h)
with tarfile.open(archive,'r:gz') as tf:
 ms=tf.getmembers();assert len(ms)==len(files)
 for m,(n,p) in zip(ms,files):
  assert m.name==n and m.size==p.stat().st_size
  h=hashlib.sha256();f=tf.extractfile(m)
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
  assert h.hexdigest()==pin(p)['sha256']
pr=out/'archive-parts';pr.mkdir();parts=[]
with archive.open('rb') as f:
 i=0
 while b:=f.read(131072):
  i+=1;p=pr/('part-%03d.b64.txt'%i);p.write_bytes(base64.b64encode(b)+b'\n');parts.append(dict(path=str(p.relative_to(out)),raw_bytes=len(b),**pin(p)))
manifest={'schema':'direct386-encoded-two-targets-rank-recovery-v1','archive':dict(path=str(archive),**pin(archive)),'tar_members':len(files),'parts':parts,'whole_archive_blob_created':False,'local_roundtrip_all_members_verified':True,'native_calls_in_packaging':0}
(out/'ARCHIVE_PARTS.local.json').open('x').write(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'status':handoff['status'],'files':len(files),'parts':len(parts),'archive':manifest['archive'],'active_seconds':handoff['active_seconds']}))
