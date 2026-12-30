from pathlib import Path
import json,hashlib,re,base64,zlib
ROOT=Path('/workspace/scratch/494839441414/root_pending/checkpoint310')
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
add('raw_objects/MANIFEST.json',json.dumps({'schema':'P196_ACCEPTED_ORIGINAL_OBJECT_TRANSPORT_V1','checkpoint':310,'status':'EXACT_ORIGINAL_COPY_ONLY','compiler_invocations_for_export':0,'objects':transport},indent=2)+'\n')
state={'checkpoint':310,'parent_commit':'94be71a210c1cef69430570b841f46185a9dffe6','status':'P196_UNRESOLVED','root_modules':accepted,'root_native_attempts':attempts,'clean_root_audits':sum(a['clean_audits'] for a in accepted),'root_native_active':any(a['native']['status']=='RUNNING' and a['status'] not in ['REJECTED_STORAGE_INTERRUPTION','ORIGINAL_OUTCOME_UNAVAILABLE_AFTER_CONNECTION_LOSS'] for a in attempts),'source_attempts':source_attempts,'packets':packet_records,
 'unresolved':['Ordinary196 entry','OriginalN12','Complete W20 construction/cap contradiction','Early source-base to SAME-baseQ76 bridge'],
 'publication_status':'FROZEN_PENDING_PUBLICATION',
 'notes':['Fifteen accepted modules,45 complete clean audits. Twenty original outcome records include19 new invocations and the late failed309 mode0 original adopted without replay. Five rejected originals are retained; no compiler remains active at freeze.', 'Root originalhigh S9 with beta56cut7=gamma57cut6 now has exactly the necessary five-tuple cover(v56,u56,beta) in[(3,5,0),(7,4,0),(3,12,1),(7,14,1),(7,16,1)], by accepted2ebd99. The statement does not assert existence of any tuple.', 'Root actual08786 excludes four equalS9 corners(7,3,0,0),(3,11,1,1),(3,10,1,1),(7,18,1,1). Eight actual57-to65 edges keep seven distinct later inlets and bind actual65cut3 through actual65cut5. The full original caps/base/highcaller hypotheses are retained.', 'New four-mode sources03a3/b831/d216/200ea and aggregate1f362 passed. Their literal row equalities are proved from the immediately preceding row, using saved308 data with no numerical replay. The earlier partition2fd443 and cached64590a exited-9 with empty logs/no objects; causes unestablished. Equal-five ac264 failed propositional normalization;3f245 exited-9; explicit37-case2ebd passed without changing public types.', 'Runtime Ninth357f/bedcf passed5+3clean. All actual55/56 ninths,57 eighth and three distinct new inlets remain tied to the original rows. Equal earlier ports and actual56ninth9 force the two new56cut9/57cut8 inlets equal to that earlier bit.', 'Semantic69 PURE8fa passed, but originalActual9e69 never entered because Terminal73IncomingPair had no authenticated native binding. New73 bridgeff208/b825 now derives actual73pair[11,12] from accepted69Two actual72pair[7,13], actual72cut3 and73..76cut2s with fixed74..77 heads. The amended69Actual9322 passed through this verified supplier; old sourceb894 remains source-only.', 'Accepted69third equals1+10*H69cut2+4*H69cut3+2*H71cut3, hence lies in[1,3,5,7,11,13,15,17]. Full original69 pair profile and separate actual69..72cut3s are retained. The73/75 cut2 inlets are one.', 'Frontier corrected29 pair10c310/d512e9 passed12+5clean, including a formal counterexample to its withdrawn Candidate. Fifth29=4or9 gives cut29/30/31=0/0/1 and actual33[10,1,1,10]; fifth29=8 gives cut29=cut31=1, freecut30, and actual33[10,1,2,11]. Five original25 tuples and the entire13 caller remain correlated; no universal25cut6one or fixed33 claim is adopted.', 'Runtime physical width9 c0f6 failed arithmetic proofs; unchangedActualb5b89 remains uninvoked, with the full failed original retained. The proposed whole generic65[5,13,8] exclusion was withdrawn before native after the supplied65[5,13,8,10] witness reaches69third1; its replacement conditional profile is pending.', 'Root continues the remaining five equalS9 source57 prefixes and their65 fourth/carry restrictions. Runtime retains physical/incoming work; Frontier corrected33-to37; Semantic generic65-to69 and low58. P196, ordinary196 entry, OriginalN12, full W20 construction/contradiction and early-source-to-SAME-baseQ76 remain open.']}

state['late_adopted_originals']=1
state['new_native_invocations']=19
state['pending_agent_sources']=json.loads((ROOT/'research/PENDING_SOURCES.json').read_text())
known={a['source']['git_blob'] for a in accepted}
state['root_pending_sources']=[{'path':k,'source':{x:v[x] for x in ('git_blob','bytes','sha256')},'status':'SOURCE_ONLY_IN_THIS_CHECKPOINT','continuation':'Subsequent checkpoint311 owns later outcomes and new originals.'} for k,v in files.items() if k.startswith('root/source/') and v['git_blob'] not in known]
add('STATE.json',json.dumps(state,indent=2)+'\n')
artifacts={'schema':'P196_EXACT_CHECKPOINT_ARTIFACTS_V1','checkpoint':310,'files':{k:{x:v[x] for x in ('git_blob','bytes','sha256')} for k,v in files.items()}}
add('ARTIFACTS.json',json.dumps(artifacts,indent=2)+'\n')
(OUT/'FILES.json').write_text(json.dumps(files))
(OUT/'META.json').write_text(json.dumps({k:{x:v[x] for x in ('git_blob','bytes','sha256')} for k,v in files.items()}))
(OUT/'STATE.json').write_text(json.dumps(state,indent=2)+'\n')
print(json.dumps({'files':len(files),'accepted_modules':len(accepted),'clean_audits':state['clean_root_audits'],'attempts':len(attempts),'packet_directories':len(packet_records),'raw_objects':len(transport),'raw_chunks':sum(len(x['chunks']) for x in transport),'raw_bytes':sum(x['raw_bytes'] for x in transport),'compressed_bytes':sum(x['compressed_bytes'] for x in transport)}))
