from pathlib import Path
import json,hashlib,datetime
R=Path('/workspace/scratch/ab208c869d0b');D=R/'recovery/continuation226';D.mkdir(exist_ok=True)
def B(p):return (R/p).read_bytes()
def J(p):return json.loads(B(p))
def P(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def W(p,v):p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n');return P(p.read_bytes())
E=[];I=[]
def T(path,b):E.append(dict(path=path,mode='100644',type='blob',content=b.decode()));I.append(dict(path=path,**P(b)))
def G(path,pin):E.append(dict(path=path,mode='100644',type='blob',sha=pin['git_blob']));I.append(dict(path=path,**{k:pin[k] for k in ['bytes','sha256','git_blob']}))
mods=[];rf='research_cache/odd_seven_and_seven_four_original_review';replay=J(rf+'/REPLAY_RESULT.json');assert replay['status']=='BYTE_EXACT_PASS'
for label,run in [('odd78','odd_seven_eight_native/attempt1'),('seven4','seven_four_return_native/attempt1')]:
    report=rf+'/REVIEW_'+label+'.json';v=J(report);result=J('research_cache/'+run+'/RESULT.json');assert v['status'].startswith('PASS_') and result['status']=='PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION';assert v['module']==result['module']
    assert v['source']['sha256']==result['source_sha256'] and v['audit']['sha256']==result['audit_sha256']
    assert len(result['stages'])==3 and all(s['exit_code']==0 and s['object_sha256']==v['object']['sha256'] for s in result['stages'])
    assert v['axioms']==result['axioms'] and all(set(x)<=set(['propext','Classical.choice','Quot.sound']) for x in v['axioms'].values())
    mods.append(dict(label=label,module=v['module'],source_owner=v['source_owner'],source=v['source'],audit=v['audit'],object=v['object'],full_endpoint_table=v['full_endpoint_table'],full_endpoint_count=result['full_endpoints'],original=result,independent_original_review=P(B(report)),root_replay=P(B(rf+'/REPLAY_RESULT.json'))))
A=dict(schema='p196-two-additional-complete-original-admission-v1',status='ACCEPTED_TWO_COMPLETE_MODULES',p196_status='UNDECIDED',before=224,after=226,modules=mods,root_report_replay=replay,qualification='Exact OddSevenEight and SevenFourReturn conditional same-history modules. All29/32 selected wrappers retain inherited conclusions and equality. No global196 exclusion or unconditional entry assertion.')
ap=W(D/'ROOT_ADMISSION_226.json',A);T('reports/research/Direct196Nongrowth/Continuation226/ROOT_ADMISSION_226.json',(D/'ROOT_ADMISSION_226.json').read_bytes())
m=J(rf+'/REPRODUCTION_MANIFEST.json');base='reports/research/Direct196Nongrowth/Continuation226/independent_originals'
for n,q in m['artifacts'].items():assert P(B(rf+'/'+n))['git_blob']==q['git_blob'];G(base+'/'+n,q)
G(base+'/REPRODUCTION_MANIFEST.json',P(B(rf+'/REPRODUCTION_MANIFEST.json')))
T('reports/research/Direct196Nongrowth/Continuation226/ROOT_REPLAY_FOURTEEN_CORE.json',B('recovery/ROOT_REPLAY_FOURTEEN_CORE.json'))
source_packets=[]
for folder,label in [('remaining12_delimiter_r1','delimiter_repair_r1'),('u7_fifteen_following_core_r1','physical_core_adapter_r1'),('u7_eleven_return_core_r1','physical_core_adapter_r1'),('odd_seven_corridor','source_candidate'),('nine_corridor_endpoint_extension','source_candidate')]:
    f='research_cache/'+folder;p=J(f+'/SOURCE_PACKET.json');module=p['module'];sn=p.get('source_path',module.split('.')[-1]+'.lean.txt');an=p.get('audit_path','ImportedAudit.lean.txt');base='research/Direct196Nongrowth/'+module.split('.')[-1]+'/'+label
    assert P(B(f+'/'+sn))==p['source'] and P(B(f+'/'+an))==p['audit']
    for n in [sn,an,'ENDPOINTS.json','PROOF.md','REPAIR.json','ADAPTER.json','PROVENANCE.json','CORRIDOR_REUSE_DELTA.json','REPRODUCTION.json']:
        if (R/f/n).exists():T(base+'/'+n,B(f+'/'+n))
    # Source packets retain all literal fragments, failed originals and data reproduction inputs.
    packetpin=P(B(f+'/SOURCE_PACKET.json'))
    if folder=='remaining12_delimiter_r1':T(base+'/SOURCE_PACKET.json',B(f+'/SOURCE_PACKET.json'))
    else:G(base+'/SOURCE_PACKET.json',packetpin)
    T('lean/'+module.replace('.','/')+'.lean',B(f+'/'+sn))
    source_packets.append(dict(module=module,packet=packetpin,path=base+'/SOURCE_PACKET.json',source=p['source'],audit=p['audit'],status='SOURCE_ONLY_FIRST_CURRENT_ORIGINAL_PENDING'))
archive=J('recovery/second_original_archive/ARCHIVE_RECEIPT.json');base='reports/research/Direct196Nongrowth/Continuation226/originals';G(base+'/'+archive['filename'],archive)
for n in ['ARCHIVE_RECEIPT.json','LIBRARY_RECEIPT.json']:T(base+'/'+n,B('recovery/second_original_archive/'+n))
observations={}
for label,folder in [('remaining11_repaired','actual_remaining_native/11/attempt2'),('remaining12_failed','actual_remaining_native/12/attempt1'),('seven_nine_repaired','seven_nine_ten_return_native/attempt2'),('one_low_terminal14','one_low_terminal_rows_native/attempt1'),('nine_endpoint','nine_endpoint_native/attempt1'),('fourteen_physical_core','fourteen_physical_core_native/attempt1')]:
    p='research_cache/'+folder+'/RESULT.json';observations[label]=J(p);T('reports/research/Direct196Nongrowth/Continuation226/observations/'+label+'.json',B(p))
for folder in ['mirrored_seventeen_restoration','seventeen_following_restoration','four_small_following_restoration']:
    for n in ['RESTORATION.json','ORIGINAL_DEPENDENCY_REUSE.json']:T('reports/research/Direct196Nongrowth/Continuation226/restorations/'+folder+'/'+n,B('research_cache/'+folder+'/'+n))
cp='research/checkpoints/serotine91-repeat-zero-incoming-and-mirrored-following-20261224'
for n in ['run_bound_local_original.py','prepare_leaf_original.py','prepare_actual_final_target.py','prepare_remaining12_delimiter.py','archive_second_originals.py','checkpoint_226.py']:T(cp+'/drivers/'+n,B('recovery/'+n))
S=J('recovery/continuation224/STATE.json');key='continuation226_odd78_seven4_and_return_core'
S[key]=dict(status='ACTIVE_RESEARCH_P196_UNDECIDED',previous_head='95447b38fe59547d0e492efc07ea417cce546ca6',accepted_lane_modules=226,root_admission=ap,modules=mods,archive=archive,library=J('recovery/second_original_archive/LIBRARY_RECEIPT.json'),core_source_owner=J('recovery/core_endpoint_sources/PUBLISHED.json'),source_candidates=source_packets,observations=observations,old_provider_restorations={f:J('research_cache/'+f+'/RESTORATION.json') for f in ['mirrored_seventeen_restoration','seventeen_following_restoration','four_small_following_restoration']},core_independent_data_replay=J('recovery/ROOT_REPLAY_FOURTEEN_CORE.json'),ownership=dict(root='Serotine334',main='organizer301',task='p196-one-low-two-back-odd-seven-eight-successors-r91',fence=1),live_research='Direct: compose controlled i+10 return with selected<=E finite corridor, preserving same selected and strict distance decrease. Support: Odd8 successor lower7 point at low101/back010 and matched E1/10. Verifier: exact source and original admission batches. No global closure claimed.')
S['current_authority']=key;S['updated_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat();S['accepted']['two_more_226']=dict(admission=ap,modules=mods);W(D/'STATE.json',S)
parts=[];s=(D/'STATE.json').read_text();(D/'state_parts').mkdir(exist_ok=True)
for i,k in enumerate(range(0,len(s),220000)):
    b=s[k:k+220000].encode();n=f'STATE226.part{i:03d}.jsonpart';(D/'state_parts'/n).write_bytes(b);p=dict(path=cp+'/state226/'+n,**P(b));parts.append(p);T(p['path'],b)
m=dict(schema='p196-full-continuation-state-manifest-v1',status='FULL_STATE_EXACT_PARTS',whole=P((D/'STATE.json').read_bytes()),authority=key,parts=parts,join='UTF-8 bytes concatenated in listed order without separators',prior_full_checkpoint='b5f3d0c751eb982ebaa24cb14e8e4848a0ae6c1a');W(D/'STATE_MANIFEST.json',m);T(cp+'/STATE_MANIFEST.json',(D/'STATE_MANIFEST.json').read_bytes())
assert len(set(x['path'] for x in E))==len(E)
W(D/'TREE_INPUT.json',E);W(D/'INVENTORY.json',I)
print(json.dumps(dict(admission=ap,elements=len(E),state=m['whole'],tree_chars=len((D/'TREE_INPUT.json').read_text()),archive=archive['git_blob'])))
