from pathlib import Path
import json,hashlib,datetime
R=Path('/workspace/scratch/ab208c869d0b');D=R/'recovery/continuation235';D.mkdir(exist_ok=True)
def B(p):return (R/p).read_bytes()
def J(p):return json.loads(B(p))
def P(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def W(p,v):p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n');return P(p.read_bytes())
E=[];I=[];seen={}
def add(entry,pin):
 path=entry['path'];q={k:pin[k] for k in ['bytes','sha256','git_blob']}
 if path in seen:
  assert seen[path]==q,('different duplicate path',path);return
 seen[path]=q;E.append(entry);I.append(dict(path=path,**q))
def T(path,b):add(dict(path=path,mode='100644',type='blob',content=b.decode()),P(b))
def G(path,pin):add(dict(path=path,mode='100644',type='blob',sha=pin['git_blob']),pin)
mods=[];replays=[]
config=[('odd_seven_corridor','odd_seven_corridor_original_review','REVIEW.json','odd_seven_corridor_native/attempt1'),('remaining12','remaining12_original_review','ORIGINAL_12_REVIEW.json','actual_remaining_native/12/attempt2'),('odd_eight_return','odd_eight_following_original_review','REVIEW.json','odd_eight_following_native/attempt1')]
for label,folder,rn,run in config:
 f='research_cache/'+folder;v=J(f+'/'+rn);rp=J(f+'/REPRODUCTION_RESULT.json');orig=J('research_cache/'+run+'/RESULT.json')
 assert v['status'].startswith('PASS_') and rp['status']=='PASS_WHOLE_REPORT_BYTE_IDENTICAL' and rp['report']==P(B(f+'/'+rn))
 assert orig['status']=='PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION' and orig['module']==v['module']
 assert v['source']['sha256']==orig['source_sha256'] and v['audit']['sha256']==orig['audit_sha256']
 assert len(orig['stages'])==3 and all(x['exit_code']==0 and x['object_sha256']==v['object']['sha256'] for x in orig['stages'])
 assert v['axioms']==orig['axioms'] and all(set(x)<=set(['propext','Classical.choice','Quot.sound']) for x in v['axioms'].values())
 replays.append(dict(label=label,root_executed_command='python3 '+str(R/f/'reproduce_review.py')+' --directory '+str(R/f),result=rp,result_pin=P(B(f+'/REPRODUCTION_RESULT.json'))))
 mods.append(dict(label=label,module=v['module'],source_owner=v['source_owner'],source=v['source'],audit=v['audit'],object=v['object'],full_endpoint_table=v['full_endpoint_table'],full_endpoint_count=orig['full_endpoints'],original=orig,independent_original_review=P(B(f+'/'+rn)),root_replay=P(B(f+'/REPRODUCTION_RESULT.json'))))
A=dict(schema='p196-paired-corridor-three-original-admission-v1',status='ACCEPTED_THREE_COMPLETE_MODULES',p196_status='UNDECIDED',before=232,after=235,modules=mods,root_replays=replays,qualification='Admits OddSevenCorridor, repaired actual13 MirroredInlet, and OddEightNineReturn only. Conditional actual-history conclusions retain all hypotheses and selected-equality arms. No global196 exclusion is claimed.')
ap=W(D/'ROOT_ADMISSION_235.json',A);T('reports/research/Direct196Nongrowth/Continuation235/ROOT_ADMISSION_235.json',(D/'ROOT_ADMISSION_235.json').read_bytes())
W(D/'ROOT_ORIGINAL_REPLAYS.json',replays);T('reports/research/Direct196Nongrowth/Continuation235/ROOT_ORIGINAL_REPLAYS.json',(D/'ROOT_ORIGINAL_REPLAYS.json').read_bytes())
for folder in [x[1] for x in config]+['odd_eight_following_review','actual_mirrored_paired_exit_review','odd_one_ten_corridor_review']:
 f='research_cache/'+folder;m=J(f+'/REPRODUCTION_MANIFEST.json');base='reports/research/Direct196Nongrowth/Continuation235/reviews/'+folder
 for n,q in m['files'].items():
  assert P(B(f+'/'+n))['git_blob']==q['git_blob'];G(base+'/'+n,q)
 G(base+'/REPRODUCTION_MANIFEST.json',P(B(f+'/REPRODUCTION_MANIFEST.json')))
 if (R/f/'evidence_core.py').exists():T(base+'/evidence_core.py',B(f+'/evidence_core.py'))
source_packets=[]
for folder in ['actual_paired_terminal','odd_one_ten_corridor','base_one_stop_return','u7_eleven_base_one_stop']:
 f='research_cache/'+folder;p=J(f+'/SOURCE_PACKET.json');module=p['module'];sn=p.get('source_path',module.split('.')[-1]+'.lean.txt');an=p.get('audit_path','ImportedAudit.lean.txt');base='research/Direct196Nongrowth/'+module.split('.')[-1]+'/source_candidate'
 assert P(B(f+'/'+sn))==p['source'] and P(B(f+'/'+an))==p['audit']
 for n in [sn,an,'ENDPOINTS.json','PROOF.md','CONCLUSION_DELTA.json','AUTHOR_REVIEW.json','PROVENANCE.json','PARENT_REBIND.json','REPRODUCTION.json','build_source.py']:
  if (R/f/n).exists():T(base+'/'+n,B(f+'/'+n))
 pp=P(B(f+'/SOURCE_PACKET.json'));G(base+'/SOURCE_PACKET.json',pp);T('lean/'+module.replace('.','/')+'.lean',B(f+'/'+sn))
 record=dict(module=module,packet=pp,path=base+'/SOURCE_PACKET.json',source=p['source'],audit=p['audit'],status='SOURCE_ONLY_REVIEW_AND_FIRST_ORIGINAL_PENDING')
 if folder=='odd_one_ten_corridor':
  record['status']='SOURCE_ONLY_INDEPENDENT_REVIEW_PASS_FIRST_ORIGINAL_PENDING';record['independent_source_review']=P(B('research_cache/odd_one_ten_corridor_review/REVIEW.json'));record['root_exact_data_replay']=J('research_cache/odd_one_ten_corridor_review/REPRODUCTION_RESULT.json')
 source_packets.append(record)
archive=J('recovery/fourth_original_archive/ARCHIVE_RECEIPT.json');base='reports/research/Direct196Nongrowth/Continuation235/originals';G(base+'/'+archive['filename'],archive)
for n in ['ARCHIVE_RECEIPT.json','LIBRARY_RECEIPT.json']:T(base+'/'+n,B('recovery/fourth_original_archive/'+n))
observations={}
for label,folder in [('odd8','odd_eight_following_native/attempt1'),('eleven_r2','seven_eleven_return_native/attempt2'),('actual13_r0_failure','actual_mirrored_paired_exit_native/attempt1'),('actual13_r1','actual_mirrored_paired_exit_native/attempt2'),('eleven_finite','seven_eleven_finite_corridor_native/attempt1')]:
 f='research_cache/'+folder
 if (R/f/'RESULT.json').exists():
  observations[label]=J(f+'/RESULT.json');T('reports/research/Direct196Nongrowth/Continuation235/observations/'+label+'.json',B(f+'/RESULT.json'))
  if label in ['actual13_r1','eleven_finite']:
   for n in ['RESULT.json','evidence/audit.json','evidence/audit.log']:T(base+'/'+label+'_completion/'+n,B(f+'/'+n))
 else:observations[label]=dict(status='COMPILE_REPLAY_PASS_FULL_AUDIT_ACTIVE',activation=P(B(f+'/ACTIVATION.json')),stages=[J(f+'/evidence/'+n+'.json') for n in ['compile','replay']],completed_stages=2,active_stages=1)
for n in ['RESTORATION.json','ACCEPTED_RECORDS.json']:T('reports/research/Direct196Nongrowth/Continuation235/restorations/paired_terminal/'+n,B('research_cache/paired_terminal_restore/'+n))
T('reports/research/Direct196Nongrowth/Continuation235/LEGACY_SUPPLIER_BINDINGS_341.json',B('recovery/LEGACY_SUPPLIER_BINDINGS_341.json'))
cp='research/checkpoints/serotine91-repeat-zero-incoming-and-mirrored-following-20261224'
for n in ['run_bound_local_original.py','prepare_leaf_original.py','prepare_leaf_original_flexible_paths.py','archive_fourth_originals.py','finalize_paired_terminal_restore.py','build_actual_paired_terminal.py','checkpoint_235.py']:T(cp+'/drivers/'+n,B('recovery/'+n))
S=J('recovery/continuation232/STATE.json');key='continuation235_paired_terminal_and_base_one_sources'
S[key]=dict(status='ACTIVE_RESEARCH_P196_UNDECIDED',previous_head='bd2c9ef36cf34f105516c77aa61bda2a790308e7',accepted_lane_modules=235,root_admission=ap,modules=mods,root_replays=replays,archive=archive,library=J('recovery/fourth_original_archive/LIBRARY_RECEIPT.json'),previous_full_publication=J('recovery/continuation232/PUBLISHED.json'),intermediate_source_publication=J('recovery/actual_paired_r1_source/PUBLISHED.json'),source_candidates=source_packets,observations=observations,accepted_paired_terminal_restoration=J('research_cache/paired_terminal_restore/RESTORATION.json'),legacy_supplier_bindings=P(B('recovery/LEGACY_SUPPLIER_BINDINGS_341.json')),ownership=dict(root='Serotine334',main='organizer301',task='p196-one-low-two-back-odd-seven-eight-successors-r91',fence=1),live_research='Root: actual13 SAME paired terminal six-case attachment. Direct: exact base1 stop return, endpoint room from u0=1, all strict/equality arms. Support: E1/E10 finite corridor strict U4/U5/U6 continuation. Verifier: source and originals. P196 unresolved.',archive_qualification='Fourth archive is immutable and includes two explicitly pending audit snapshots. Any completed audit receipts are published separately without rewriting those snapshots.')
S['current_authority']=key;S['updated_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat();S['accepted']['paired_corridor_three_235']=dict(admission=ap,modules=mods);W(D/'STATE.json',S)
parts=[];s=(D/'STATE.json').read_text();(D/'state_parts').mkdir(exist_ok=True)
for i,k in enumerate(range(0,len(s),220000)):
 b=s[k:k+220000].encode();n=f'STATE235.part{i:03d}.jsonpart';(D/'state_parts'/n).write_bytes(b);p=dict(path=cp+'/state235/'+n,**P(b));parts.append(p);T(p['path'],b)
m=dict(schema='p196-full-continuation-state-manifest-v1',status='FULL_STATE_EXACT_PARTS',whole=P((D/'STATE.json').read_bytes()),authority=key,parts=parts,join='UTF-8 bytes concatenated in listed order without separators',prior_full_checkpoint='5fdba2a85132a78f4d749603b2239e1fc4bb087a');W(D/'STATE_MANIFEST.json',m);T(cp+'/STATE_MANIFEST.json',(D/'STATE_MANIFEST.json').read_bytes())
assert len({x['path'] for x in E})==len(E);W(D/'TREE_INPUT.json',E);W(D/'INVENTORY.json',I)
print(json.dumps(dict(admission=ap,elements=len(E),state=m['whole'],tree_chars=len((D/'TREE_INPUT.json').read_text()),archive=archive['git_blob'])))
