from pathlib import Path
import json,hashlib,re,base64,zlib
ROOT=Path(__file__).resolve().parent
WORK=ROOT.parent.parent
OUT=ROOT/'publication'
assert not OUT.exists() or not any(OUT.iterdir()), 'Frozen checkpoint exists; reuse it.'
OUT.mkdir(exist_ok=True)
def pin(b):
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
files={}
def add(k,b):
 if isinstance(b,str):b=b.encode()
 value={**pin(b),'text':b.decode()}
 if k in files:assert files[k]==value,k
 files[k]=value
attempts=[];accepted=[]
for d in sorted((ROOT/'native').iterdir()):
 if not d.is_dir():continue
 r=json.loads((d/'RECEIPT.json').read_text())
 source=(d/'SOURCE.lean.txt').read_bytes();assert pin(source)['git_blob']==r['source_git_blob']
 stdout=(d/'STDOUT.txt').read_text() if (d/'STDOUT.txt').exists() else ''
 audits=len(re.findall(r"^'.*?' (?:depends on axioms:|does not depend on any axioms)",stdout,re.M))
 records={}
 for p in sorted(d.iterdir()):
  if not p.is_file():continue
  if p.suffix=='.olean':
   b=base64.b64encode(p.read_bytes()).decode()+'\n';key='root/native/'+d.name+'/'+p.name+'.b64'
  else:b=p.read_bytes();key='root/native/'+d.name+'/'+p.name
  add(key,b);records[p.name]={k:files[key][k] for k in ('git_blob','bytes','sha256')}
 e={'run':d.name,'module':r['module'],'source':pin(source),'native':r,'records':records,'clean_audits':0}
 if r['status']=='PASS':
  assert r['exit_code']==0 and all(x not in stdout for x in ['sorryAx','Lean.ofReduceBool','Lean.trustCompiler','Lean.trustEval'])
  raw=Path(r['object']).read_bytes();assert len(raw)==r['object_bytes'] and hashlib.sha256(raw).hexdigest()==r['object_sha256']
  e.update(status='LEAN_VERIFIED',clean_audits=audits)
  accepted.append(e);add('root/source/'+r['module'].replace('.','/')+'.lean',source)
 elif (d/'STORAGE_INTERRUPTION.json').exists():
  e.update(status='REJECTED_STORAGE_INTERRUPTION',storage=json.loads((d/'STORAGE_INTERRUPTION.json').read_text()))
 else:
  assert r['status']!='RUNNING','Active invocation: do not freeze'
  e['status']='REJECTED_ORIGINAL_RETAINED'
 attempts.append(e)
for p in sorted((ROOT/'source').rglob('*.lean')):
 add('root/source/'+p.relative_to(ROOT/'source').as_posix(),p.read_bytes())
packets=[
 'semantic_pending/phase17_eleven_seventh/tail_certificate_repair/packet',
 'semantic_pending/phase17_eleven_seventh/parent_field_repair/packet',
 'semantic_pending/phase17_eleven_width/packet',
 'semantic_pending/phase17_eleven_nine_closed/packet',
 'semantic_pending/phase17_eleven_eight_selected/packet',
 'semantic_pending/phase17_eleven_eight_selected/structure_literal_repair/packet',
 'semantic_pending/phase17_eleven_width_nine/packet',
 'semantic_pending/root_phase49_history_peer',
 'semantic_pending/runtime_phase21_eight_seventh_peer',
 'runtime_pending/high17_fifteen_eight_width/packet',
 'runtime_pending/phase21_eight_seventh/packet',
 'runtime_pending/phase21_eight_seventh_namespace_repair/packet',
 'runtime_pending/phase25_zero_sixth/packet',
 'runtime_pending/phase25_zero_sixth_namespace_repair/packet',
 'runtime_pending/offline_provider_plan_286/packet',
 'frontier_pending/phase13_low_seven_nine_selected/packet',
 'frontier_pending/phase13_low_seven_nine_one/packet',
 'frontier_pending/phase13_low_seven_nine_seventh/packet',
 'frontier_pending/phase13_low_seven_nine_seventh_decidable/packet',
 'frontier_pending/phase13_low_seven_nine_seventh_decidable/packet_current',
 'frontier_pending/phase13_low_seven_nine_seventh_closed/packet',
 'frontier_pending/runtime25_zero_sixth_peer/packet']
packet_records=[]
for rel in packets:
 folder=WORK/rel;assert folder.exists(),rel
 count=0
 for p in sorted(folder.rglob('*')):
  if p.is_file():
   add('packets/'+p.relative_to(WORK).as_posix(),p.read_bytes());count+=1
 packet_records.append({'directory':rel,'files':count})
for p in sorted((WORK/'runtime_pending/terminal53_copy_restore').rglob('*')):
 if p.is_file() and p.suffix not in {'.olean','.zip','.zst'}:
  add('reused53/'+p.relative_to(WORK/'runtime_pending/terminal53_copy_restore').as_posix(),p.read_bytes())
for p in sorted((ROOT/'research').rglob('*')):
 if p.is_file():add('research/'+p.relative_to(ROOT/'research').as_posix(),p.read_bytes())
for name in ['terminal53_copy_receipt.json','storage_recovery.json','prepare_checkpoint.py']:
 p=ROOT/name
 if p.exists():add('root/'+name,p.read_bytes())
source_attempts={}
for a in attempts:source_attempts.setdefault(a['source']['git_blob'],[]).append(a['run'])
transport=[]
for a in accepted:
 r=a['native'];raw=Path(r['object']).read_bytes();packed=zlib.compress(raw,9);enc=base64.b64encode(packed).decode()
 parts=[];name=r['module'].split('.')[-1]
 for i,start in enumerate(range(0,len(enc),120000)):
  key=f'raw_objects/{name}.part{i:03d}.zlib.b64';add(key,enc[start:start+120000]+'\n')
  parts.append({'path':key,**{k:files[key][k] for k in ('git_blob','bytes','sha256')}})
 transport.append({'module':r['module'],'source_git_blob':r['source_git_blob'],'accepted_run':a['run'],
 'source_attempts_total':len(source_attempts[r['source_git_blob']]),'source_attempt_runs':source_attempts[r['source_git_blob']],
 'raw_bytes':len(raw),'raw_sha256':hashlib.sha256(raw).hexdigest(),'compressed_bytes':len(packed),'compressed_sha256':hashlib.sha256(packed).hexdigest(),'encoding':'zlib_then_base64_ordered_chunks','chunks':parts})
add('raw_objects/MANIFEST.json',json.dumps({'schema':'P196_ACCEPTED_ORIGINAL_OBJECT_TRANSPORT_V1','checkpoint':287,'status':'EXACT_ORIGINAL_COPY_ONLY','compiler_invocations_for_export':0,'objects':transport},indent=2)+'\n')
state={'checkpoint':287,'parent_commit':'c87e784c360425381b8badf52d5c4ce8e58358f7','status':'P196_UNRESOLVED','root_modules':accepted,'root_native_attempts':attempts,'clean_root_audits':sum(a['clean_audits'] for a in accepted),'root_native_active':False,'source_attempts':source_attempts,'packets':packet_records,
 'unresolved':['Ordinary196 entry','OriginalN12','Complete W20 construction/cap contradiction','Early source-base to SAME-baseQ76 bridge'],
 'notes':['Four Lean-failed originals and one storage-interrupted original remain rejected.','Old1e2faa/db773 were retired uninvoked; no failure is inferred.','The raw8eb source has two attempts; only the storage-recovery attempt is accepted.','All24 exact reused53 objects came from the retained archive, with no accepted compiler replay.','The fifth49 diagnostic has904 surviving extended valuations; it is not a contradiction or a cap witness.']}
known={a['source']['git_blob'] for a in accepted}
state['root_pending_sources']=[{'path':k,'source':{x:v[x] for x in ('git_blob','bytes','sha256')},'status':'SOURCE_ONLY_IN_THIS_CHECKPOINT','continuation':'Subsequent checkpoint288 owns later originals.'} for k,v in files.items() if k.startswith('root/source/') and v['git_blob'] not in known]
add('STATE.json',json.dumps(state,indent=2)+'\n')
artifacts={'schema':'P196_EXACT_CHECKPOINT_ARTIFACTS_V1','checkpoint':287,'files':{k:{x:v[x] for x in ('git_blob','bytes','sha256')} for k,v in files.items()}}
add('ARTIFACTS.json',json.dumps(artifacts,indent=2)+'\n')
(OUT/'FILES.json').write_text(json.dumps(files))
(OUT/'META.json').write_text(json.dumps({k:{x:v[x] for x in ('git_blob','bytes','sha256')} for k,v in files.items()}))
(OUT/'STATE.json').write_text(json.dumps(state,indent=2)+'\n')
print(json.dumps({'files':len(files),'accepted_modules':len(accepted),'clean_audits':state['clean_root_audits'],'attempts':len(attempts),'packet_directories':len(packet_records),'raw_objects':len(transport),'raw_chunks':sum(len(x['chunks']) for x in transport),'raw_bytes':sum(x['raw_bytes'] for x in transport),'compressed_bytes':sum(x['compressed_bytes'] for x in transport)}))
