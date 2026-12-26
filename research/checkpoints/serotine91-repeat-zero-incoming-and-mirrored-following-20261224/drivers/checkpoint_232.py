from pathlib import Path
import json,hashlib,datetime
R=Path('/workspace/scratch/ab208c869d0b');D=R/'recovery/continuation232';D.mkdir(exist_ok=True)
def B(p):return (R/p).read_bytes()
def J(p):return json.loads(B(p))
def P(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def W(p,v):p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n');return P(p.read_bytes())
E=[];I=[]
def T(path,b):E.append(dict(path=path,mode='100644',type='blob',content=b.decode()));I.append(dict(path=path,**P(b)))
def G(path,pin):E.append(dict(path=path,mode='100644',type='blob',sha=pin['git_blob']));I.append(dict(path=path,**{k:pin[k] for k in ['bytes','sha256','git_blob']}))
mods=[];rf='research_cache/remaining_original_reviews';replay=J(rf+'/REPRODUCTION_RESULT_06_11.json');assert replay['status']=='PASS_WHOLE_REPORTS_BYTE_IDENTICAL'
for i in range(6,12):
    label=f'remaining{i:02d}';run=f'actual_remaining_native/{i:02d}/attempt'+('2' if i==11 else '1');report=rf+f'/ORIGINAL_{i:02d}_REVIEW.json';v=J(report);result=J('research_cache/'+run+'/RESULT.json');assert v['status'].startswith('PASS_') and result['status']=='PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION' and v['module']==result['module']
    assert v['source']['sha256']==result['source_sha256'] and v['audit']['sha256']==result['audit_sha256']
    assert len(result['stages'])==3 and all(x['exit_code']==0 and x['object_sha256']==v['object']['sha256'] for x in result['stages'])
    assert v['axioms']==result['axioms'] and all(set(x)<=set(['propext','Classical.choice','Quot.sound']) for x in v['axioms'].values())
    mods.append(dict(label=label,module=v['module'],source_owner=v['source_owner'],source=v['source'],audit=v['audit'],object=v['object'],full_endpoint_table=v['full_endpoint_table'],full_endpoint_count=result['full_endpoints'],original=result,independent_original_review=P(B(report)),root_replay=P(B(rf+'/REPRODUCTION_RESULT_06_11.json'))))
A=dict(schema='p196-six-actual-paired-original-admission-v1',status='ACCEPTED_SIX_COMPLETE_MODULES',p196_status='UNDECIDED',before=226,after=232,modules=mods,root_report_replay=replay,qualification='Actual paired Remaining6..11 only. Corrected11 retains full13 premises and all old conclusions. No unconditional entry, discarded history or global196 exclusion.')
ap=W(D/'ROOT_ADMISSION_232.json',A);T('reports/research/Direct196Nongrowth/Continuation232/ROOT_ADMISSION_232.json',(D/'ROOT_ADMISSION_232.json').read_bytes())
m=J(rf+'/REPRODUCTION_MANIFEST_06_11.json');base='reports/research/Direct196Nongrowth/Continuation232/independent_originals'
for n,q in m['files'].items():assert P(B(rf+'/'+n))['git_blob']==q['git_blob'];G(base+'/'+n,q)
G(base+'/REPRODUCTION_MANIFEST_06_11.json',P(B(rf+'/REPRODUCTION_MANIFEST_06_11.json')))
T('reports/research/Direct196Nongrowth/Continuation232/ROOT_REPLAY_FOURTEEN_CORE.json',B('recovery/ROOT_REPLAY_FOURTEEN_CORE.json'))
source_packets=[]
for folder,label in [('actual_mirrored_paired_exit','source_candidate'),('u7_eleven_return_r2','proof_repair_r2'),('u7_eleven_finite_corridor_r1','source_candidate'),('odd_eight_following','source_candidate')]:
    f='research_cache/'+folder;p=J(f+'/SOURCE_PACKET.json');module=p['module'];sn=p.get('source_path',module.split('.')[-1]+'.lean.txt');an=p.get('audit_path','ImportedAudit.lean.txt');base='research/Direct196Nongrowth/'+module.split('.')[-1]+'/'+label
    assert P(B(f+'/'+sn))==p['source'] and P(B(f+'/'+an))==p['audit']
    for n in [sn,an,'ENDPOINTS.json','PROOF.md','REPAIR.json','CONCLUSION_DELTA.json','PROVENANCE.json','PARENT_REBIND.json','REPRODUCTION.json']:
        if (R/f/n).exists():T(base+'/'+n,B(f+'/'+n))
    # Source packets retain all literal fragments, failed originals and data reproduction inputs.
    packetpin=P(B(f+'/SOURCE_PACKET.json'))
    if folder=='actual_mirrored_paired_exit':T(base+'/SOURCE_PACKET.json',B(f+'/SOURCE_PACKET.json'))
    else:G(base+'/SOURCE_PACKET.json',packetpin)
    T('lean/'+module.replace('.','/')+'.lean',B(f+'/'+sn))
    source_packets.append(dict(module=module,packet=packetpin,path=base+'/SOURCE_PACKET.json',source=p['source'],audit=p['audit'],status='SOURCE_ONLY_FIRST_CURRENT_ORIGINAL_PENDING'))
archive=J('recovery/third_original_archive/ARCHIVE_RECEIPT.json');base='reports/research/Direct196Nongrowth/Continuation232/originals';G(base+'/'+archive['filename'],archive)
for n in ['ARCHIVE_RECEIPT.json','LIBRARY_RECEIPT.json']:T(base+'/'+n,B('recovery/third_original_archive/'+n))
observations={}
for label,folder in [('odd7_corridor','odd_seven_corridor_native/attempt1'),('nine_endpoint_corridor','nine_endpoint_corridor_native/attempt1'),('seven_fifteen','seven_fifteen_following_native/attempt1'),('seven_eleven_failure','seven_eleven_return_native/attempt1'),('remaining12_repaired','actual_remaining_native/12/attempt2')]:
    p='research_cache/'+folder+'/RESULT.json';observations[label]=J(p);T('reports/research/Direct196Nongrowth/Continuation232/observations/'+label+'.json',B(p))
for n in ['RESULT.json','evidence/audit.json','evidence/audit.log']:T('reports/research/Direct196Nongrowth/Continuation232/originals/remaining12_attempt2_completion/'+n,B('research_cache/actual_remaining_native/12/attempt2/'+n))
for folder in ['mirrored_seventeen_restoration','seventeen_following_restoration','four_small_following_restoration']:
    for n in ['RESTORATION.json','ORIGINAL_DEPENDENCY_REUSE.json']:T('reports/research/Direct196Nongrowth/Continuation232/restorations/'+folder+'/'+n,B('research_cache/'+folder+'/'+n))
cp='research/checkpoints/serotine91-repeat-zero-incoming-and-mirrored-following-20261224'
for n in ['run_bound_local_original.py','prepare_leaf_original.py','prepare_leaf_original_flexible_paths.py','archive_third_originals.py','build_actual_mirrored_paired_exit.py','checkpoint_232.py']:T(cp+'/drivers/'+n,B('recovery/'+n))
S=J('recovery/continuation226/STATE.json');key='continuation232_actual_paired_and_odd8_sources'
S[key]=dict(status='ACTIVE_RESEARCH_P196_UNDECIDED',previous_head='dd53477502784c0c5254cf55b8e71a9f15a89f30',accepted_lane_modules=232,root_admission=ap,modules=mods,archive=archive,library=J('recovery/third_original_archive/LIBRARY_RECEIPT.json'),previous_full_publication=J('recovery/continuation226/PUBLISHED.json'),source_candidates=source_packets,observations=observations,old_provider_restorations={f:J('research_cache/'+f+'/RESTORATION.json') for f in ['mirrored_seventeen_restoration','seventeen_following_restoration','four_small_following_restoration']},core_independent_data_replay=J('recovery/ROOT_REPLAY_FOURTEEN_CORE.json'),ownership=dict(root='Serotine334',main='organizer301',task='p196-one-low-two-back-odd-seven-eight-successors-r91',fence=1),remaining12_complete_custody='Sealed ZIP66aa0801 preserves exact compile/replay/source/object/activation/full audit source. Completed full audit receipt/log and RESULT are separately published under originals/remaining12_attempt2_completion. No ZIP rewrite.',live_research='Root: exact actual13 paired finite-exit attachment. Direct: whole32 re-entry at base8 with strictly decreasing same-selected distance; other base1 departures remain. Support: Odd8 matched E1/E10 successor, unchanged Q cover and selected equality. Verifier: source APIs and new originals. P196 unresolved.')
S['current_authority']=key;S['updated_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat();S['accepted']['six_more_232']=dict(admission=ap,modules=mods);W(D/'STATE.json',S)
parts=[];s=(D/'STATE.json').read_text();(D/'state_parts').mkdir(exist_ok=True)
for i,k in enumerate(range(0,len(s),220000)):
    b=s[k:k+220000].encode();n=f'STATE232.part{i:03d}.jsonpart';(D/'state_parts'/n).write_bytes(b);p=dict(path=cp+'/state232/'+n,**P(b));parts.append(p);T(p['path'],b)
m=dict(schema='p196-full-continuation-state-manifest-v1',status='FULL_STATE_EXACT_PARTS',whole=P((D/'STATE.json').read_bytes()),authority=key,parts=parts,join='UTF-8 bytes concatenated in listed order without separators',prior_full_checkpoint='dd53477502784c0c5254cf55b8e71a9f15a89f30');W(D/'STATE_MANIFEST.json',m);T(cp+'/STATE_MANIFEST.json',(D/'STATE_MANIFEST.json').read_bytes())
assert len(set(x['path'] for x in E))==len(E)
W(D/'TREE_INPUT.json',E);W(D/'INVENTORY.json',I)
print(json.dumps(dict(admission=ap,elements=len(E),state=m['whole'],tree_chars=len((D/'TREE_INPUT.json').read_text()),archive=archive['git_blob'])))
