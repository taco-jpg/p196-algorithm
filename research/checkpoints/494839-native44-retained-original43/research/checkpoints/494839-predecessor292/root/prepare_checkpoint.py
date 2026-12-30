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
native_dirs=sorted((ROOT/'native').iterdir())
for d in native_dirs:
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
 elif r['status']=='RUNNING':
  e['status']='INCOMPLETE_ORIGINAL_STILL_RUNNING'
 else:
  e['status']='REJECTED_ORIGINAL_RETAINED'
 attempts.append(e)
for p in sorted((ROOT/'source').rglob('*.lean')):
 key='root/source/'+p.relative_to(ROOT/'source').as_posix();data=p.read_bytes()
 if key in files and files[key]['git_blob']!=pin(data)['git_blob']:
  key='root/source_history/'+pin(data)['git_blob']+'/'+p.relative_to(ROOT/'source').as_posix()
 add(key,data)
packets=['runtime_pending/phase57_fourth/packet','runtime_pending/phase69_two/packet','runtime_pending/phase49_five_closed/packet','semantic_pending/phase56_moving_trap/packet','semantic_pending/phase57_fourth_peer/packet','semantic_pending/high13_fifteen_fourteen_column/packet','semantic_pending/high13_fifteen_fourteen_column/measured_value_repair/packet','frontier_pending/phase13_seven_nine_incoming/packet','frontier_pending/phase13_seven_nine_incoming/argument_repair/packet','frontier_pending/phase13_seven_nine_incoming/value_repair/packet']
packet_records=[]
for rel in packets:
 folder=WORK/rel;assert folder.exists(),rel
 count=0
 for p in sorted(folder.rglob('*')):
  if p.is_file():
   add('packets/'+p.relative_to(WORK).as_posix(),p.read_bytes());count+=1
 packet_records.append({'directory':rel,'files':count})
for folder in ['repairs','research']:
 for f in sorted((ROOT/folder).rglob('*')):
  if f.is_file():add('root/'+f.relative_to(ROOT).as_posix(),f.read_bytes())
add('root/prepare_checkpoint.py',Path(__file__).read_bytes())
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
add('raw_objects/MANIFEST.json',json.dumps({'schema':'P196_ACCEPTED_ORIGINAL_OBJECT_TRANSPORT_V1','checkpoint':292,'status':'EXACT_ORIGINAL_COPY_ONLY','compiler_invocations_for_export':0,'objects':transport},indent=2)+'\n')
state={'checkpoint':292,'parent_commit':'c5aac2ed7dd4885f58bc71c79c0380b2a37f84cb','status':'P196_UNRESOLVED','root_modules':accepted,'root_native_attempts':attempts,'clean_root_audits':sum(a['clean_audits'] for a in accepted),'root_native_active':any(a['native']['status']=='RUNNING' for a in attempts),'source_attempts':source_attempts,'packets':packet_records,
 'unresolved':['Ordinary196 entry','OriginalN12','Complete W20 construction/cap contradiction','Early source-base to SAME-baseQ76 bridge'],
 'notes':['The entire actualQ49.third=5 case is excluded under original caps/base, with width internal.','Global actualQ49.third now belongs to6/7/8/9; pair49=[10,6] forces the complete old profile u=v=0,x=6,y=9,a=0.','The entire low13 fifth7/sixth9 arm is excluded under its original low11 entry, without an extra width or sixth17 premise.','The phase57 fourth actual adapter preserves all four original cut4 witnesses, old57 branches and full61/65 profiles.','Original high13 fifth17=15/sixth17=14 now forces seventh17=13 and exact Q21 prefix9,5,13,7,3,9.','Global69/70 second coefficients are correlated with the same actual69cut2; all four69..72cut2 witnesses remain separate.','Three measured proof-engineering failures are retained with exact sources/logs and minimal accepted successors.','The new304-cell fifth53 diagnostic is fully formalized by the accepted finite certificate and actual49 contradiction.','P196 and complete W20 contradiction remain unresolved.','Post-freeze originals belong to checkpoint293.']}

known={a['source']['git_blob'] for a in accepted}
state['root_pending_sources']=[{'path':k,'source':{x:v[x] for x in ('git_blob','bytes','sha256')},'status':'SOURCE_ONLY_IN_THIS_CHECKPOINT','continuation':'Subsequent checkpoint293 owns later originals.'} for k,v in files.items() if k.startswith('root/source/') and v['git_blob'] not in known]
add('STATE.json',json.dumps(state,indent=2)+'\n')
artifacts={'schema':'P196_EXACT_CHECKPOINT_ARTIFACTS_V1','checkpoint':292,'files':{k:{x:v[x] for x in ('git_blob','bytes','sha256')} for k,v in files.items()}}
add('ARTIFACTS.json',json.dumps(artifacts,indent=2)+'\n')
(OUT/'FILES.json').write_text(json.dumps(files))
(OUT/'META.json').write_text(json.dumps({k:{x:v[x] for x in ('git_blob','bytes','sha256')} for k,v in files.items()}))
(OUT/'STATE.json').write_text(json.dumps(state,indent=2)+'\n')
print(json.dumps({'files':len(files),'accepted_modules':len(accepted),'clean_audits':state['clean_root_audits'],'attempts':len(attempts),'packet_directories':len(packet_records),'raw_objects':len(transport),'raw_chunks':sum(len(x['chunks']) for x in transport),'raw_bytes':sum(x['raw_bytes'] for x in transport),'compressed_bytes':sum(x['compressed_bytes'] for x in transport)}))
