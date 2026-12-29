from pathlib import Path
import json,hashlib,re,base64,zlib
ROOT=Path('/workspace/scratch/494839441414/root_pending/checkpoint309')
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
assert len({d.name for d in native_dirs})==len(native_dirs)
for d in native_dirs:
 if not d.is_dir():continue
 receipt_bytes=(d/'RECEIPT.json').read_bytes()
 r=json.loads(receipt_bytes)
 source=(d/'SOURCE.lean.txt').read_bytes();assert pin(source)['git_blob']==r['source_git_blob']
 stdout=(d/'STDOUT.txt').read_text() if (d/'STDOUT.txt').exists() else ''
 audits=len(re.findall(r"^'.*?' (?:depends on axioms:|does not depend on any axioms)",stdout,re.M))
 records={}
 for p in sorted(d.iterdir()):
  if not p.is_file():continue
  if r['status']=='RUNNING' and not (d/'STORAGE_INTERRUPTION.json').exists() and not (d/'CONNECTION_INTERRUPTION.json').exists() and p.name not in ['RECEIPT.json','SOURCE.lean.txt']:continue
  if p.suffix=='.olean':
   b=base64.b64encode(p.read_bytes()).decode()+'\n';key='root/native/'+d.name+'/'+p.name+'.b64'
  else:b=receipt_bytes if p.name=='RECEIPT.json' else p.read_bytes();key='root/native/'+d.name+'/'+p.name
  add(key,b);records[p.name]={k:files[key][k] for k in ('git_blob','bytes','sha256')}
 e={'run':d.name,'module':r['module'],'source':pin(source),'native':r,'records':records,'clean_audits':0}
 if r['status']=='PASS':
  assert r['exit_code']==0 and all(x not in stdout for x in ['sorryAx','Lean.ofReduceBool','Lean.trustCompiler','Lean.trustEval'])
  raw=Path(r['object']).read_bytes();assert len(raw)==r['object_bytes'] and hashlib.sha256(raw).hexdigest()==r['object_sha256']
  for _, names in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",stdout,re.S):
   assert {x.strip() for x in names.split(',') if x.strip()} <= {'propext','Classical.choice','Quot.sound'}
  e.update(status='LEAN_VERIFIED',clean_audits=audits)
  accepted.append(e);add('root/source/'+r['module'].replace('.','/')+'.lean',source)
 elif (d/'STORAGE_INTERRUPTION.json').exists():
  e.update(status='REJECTED_STORAGE_INTERRUPTION',storage=json.loads((d/'STORAGE_INTERRUPTION.json').read_text()))
 elif (d/'CONNECTION_INTERRUPTION.json').exists():
  e.update(status='ORIGINAL_OUTCOME_UNAVAILABLE_AFTER_CONNECTION_LOSS',connection=json.loads((d/'CONNECTION_INTERRUPTION.json').read_text()))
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
packets=json.loads((ROOT/'research/PACKET_DIRECTORIES.json').read_text())
packet_records=[]
for rel in packets:
 folder=WORK/rel;assert folder.exists(),rel
 count=0
 for p in sorted(folder.rglob('*')):
  if p.is_file():
   add('packets/'+p.relative_to(WORK).as_posix(),p.read_bytes());count+=1
 packet_records.append({'directory':rel,'files':count})
large_records=[]
for folder in ['repairs','research']:
 for f in sorted((ROOT/folder).rglob('*')):
  if f.is_file():
   key='root/'+f.relative_to(ROOT).as_posix();data=f.read_bytes()
   if len(data)>160000 and f.suffix=='.json':
    packed=zlib.compress(data,9);transport_key=key+'.zlib.b64';add(transport_key,base64.b64encode(packed).decode()+'\n')
    large_records.append({'original_path':key,'transport_path':transport_key,'encoding':'base64_then_zlib_decode',**pin(data)})
   else:add(key,data)
add('root/LARGE_JSON_TRANSPORT.json',json.dumps(large_records,indent=2)+'\n')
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
 'source_attempts_in_checkpoint':len(source_attempts[r['source_git_blob']]),'source_attempt_runs':source_attempts[r['source_git_blob']],
 'raw_bytes':len(raw),'raw_sha256':hashlib.sha256(raw).hexdigest(),'compressed_bytes':len(packed),'compressed_sha256':hashlib.sha256(packed).hexdigest(),'encoding':'zlib_then_base64_ordered_chunks','chunks':parts})
add('raw_objects/MANIFEST.json',json.dumps({'schema':'P196_ACCEPTED_ORIGINAL_OBJECT_TRANSPORT_V1','checkpoint':309,'status':'EXACT_ORIGINAL_COPY_ONLY','compiler_invocations_for_export':0,'objects':transport},indent=2)+'\n')
state={'checkpoint':309,'parent_commit':'aa06246258da9ea9932848f7b4792fe3653b3741','status':'P196_UNRESOLVED','root_modules':accepted,'root_native_attempts':attempts,'clean_root_audits':sum(a['clean_audits'] for a in accepted),'root_native_active':any(a['native']['status']=='RUNNING' and a['status'] not in ['REJECTED_STORAGE_INTERRUPTION','ORIGINAL_OUTCOME_UNAVAILABLE_AFTER_CONNECTION_LOSS'] for a in attempts),'source_attempts':source_attempts,'packets':packet_records,
 'unresolved':['Ordinary196 entry','OriginalN12','Complete W20 construction/cap contradiction','Early source-base to SAME-baseQ76 bridge'],
 'publication_status':'FROZEN_PENDING_PUBLICATION',
 'notes':['Originalhigh S9 with equal actual56cut7/57cut6 forces width at least10: accepted Runtime e92ddb/0ad2d; the original a15fc proof failure is retained.', 'Accepted generic65[5,13,4] forces actual65fourthzero and actual65/67cut4zero. Full65 witness and independent66 inlet retained:044382/306f17.', 'Accepted original56triple6/fifth15/sixth8 high58 branch is excluded by1c20cf/737fd79, using actual61fifth11/12 to force65third4/fourthpositive against the preceding generic65fourthzero theorem. Remaining low58 branch retains the complete corrected prior, Q61[7,6,4,6], H58cut5zero/H59cut5one/H64cut3zero and actual57sixth9..14.', 'Root accepted65 carry projection e0cc373b and four-seed data a6627e reuse earlier classifiers. The new four equalS9 corner exclusions are NOT accepted yet; original5b26 finite certificate exited -9 after34.143525s with empty logs/no object and unknown cause.', 'The same1024-cell target was partitioned into four256-cell modules. Mode0 original is still running at snapshot; modes1..3 and the aggregate are uninvoked. Actual08786d and equal-five ac26498 attachments are written but uninvoked. Do not promote these pending four-corner or five-tuple claims.', 'New Runtime Ninth e3c457 original failed two definitional-normalization steps; first four audit outputs clean, final proof incomplete. Changed357f PURE and unchangedbedcf Actual are saved uninvoked with exact repair packet.', 'Frontier corrected29 fifth4or9 and33[10,1,2,11] pair eb2f40/6a1277 is source-only here. The old fifth29=8 and whole25sixth6 claims were withdrawn before native and their rejected drafts retained; they must not be adopted.', 'Root replied directly to Exterior530Draft with a static induction-projection correction: first successor uses hprev.2.1, second hprev.2.2. This is not a native-verified all-age theorem.', 'Full original receipts, failed source bytes, seven clean high58 audits and independent511/0 high58 peer review are retained. No accepted provider replay; no numerical observation rerun.', 'P196,ordinary196 entry,OriginalN12,complete W20 closure and early-source-to-SAME-baseQ76 remain open. Every actual W20 endpoint retains capsB, base0/80/160 and the SAME physical rows.']}

state['pending_agent_sources']=json.loads((ROOT/'research/PENDING_SOURCES.json').read_text())
known={a['source']['git_blob'] for a in accepted}
state['root_pending_sources']=[{'path':k,'source':{x:v[x] for x in ('git_blob','bytes','sha256')},'status':'SOURCE_ONLY_IN_THIS_CHECKPOINT','continuation':'Subsequent checkpoint310 owns later outcomes and new originals.'} for k,v in files.items() if k.startswith('root/source/') and v['git_blob'] not in known]
add('STATE.json',json.dumps(state,indent=2)+'\n')
artifacts={'schema':'P196_EXACT_CHECKPOINT_ARTIFACTS_V1','checkpoint':309,'files':{k:{x:v[x] for x in ('git_blob','bytes','sha256')} for k,v in files.items()}}
add('ARTIFACTS.json',json.dumps(artifacts,indent=2)+'\n')
(OUT/'FILES.json').write_text(json.dumps(files))
(OUT/'META.json').write_text(json.dumps({k:{x:v[x] for x in ('git_blob','bytes','sha256')} for k,v in files.items()}))
(OUT/'STATE.json').write_text(json.dumps(state,indent=2)+'\n')
print(json.dumps({'files':len(files),'accepted_modules':len(accepted),'clean_audits':state['clean_root_audits'],'attempts':len(attempts),'packet_directories':len(packet_records),'raw_objects':len(transport),'raw_chunks':sum(len(x['chunks']) for x in transport),'raw_bytes':sum(x['raw_bytes'] for x in transport),'compressed_bytes':sum(x['compressed_bytes'] for x in transport)}))
