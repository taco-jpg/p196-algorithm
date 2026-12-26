from pathlib import Path
import json,hashlib,datetime
R=Path('/workspace/scratch/ab208c869d0b');D=R/'recovery/continuation224';D.mkdir(exist_ok=True)
def B(p):return (R/p).read_bytes()
def J(p):return json.loads(B(p))
def P(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def W(p,v):p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n');return P(p.read_bytes())
E=[];I=[]
def T(path,b):E.append(dict(path=path,mode='100644',type='blob',content=b.decode()));I.append(dict(path=path,**P(b)))
def G(path,pin):E.append(dict(path=path,mode='100644',type='blob',sha=pin['git_blob']));I.append(dict(path=path,**pin))
mods=[]
for label,report,run in [(f'remaining{i:02d}',f'research_cache/remaining_original_reviews/ORIGINAL_{i:02d}_REVIEW.json',f'research_cache/actual_remaining_native/{i:02d}/attempt1') for i in range(1,6)]+[('seven_advance','research_cache/seven_r1_original_review/REVIEW.json','research_cache/seven_advance_native/attempt2')]:
    v=J(report);result=J(run+'/RESULT.json');assert v['status'].startswith('PASS_') and result['status']=='PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION';assert v['module']==result['module']
    assert v['source']['sha256']==result['source_sha256'] and v['audit']['sha256']==result['audit_sha256']
    assert len(result['stages'])==3 and all(s['exit_code']==0 and s['object_sha256']==v['object']['sha256'] for s in result['stages'])
    assert v['axioms']==result['axioms'] and all(set(x)<=set(['propext','Classical.choice','Quot.sound']) for x in v['axioms'].values())
    mods.append(dict(label=label,module=v['module'],source_owner=v['source_owner'],source=v['source'],audit=v['audit'],object=v['object'],full_endpoint_table=v['full_endpoint_table'],full_endpoint_count=result['full_endpoints'],original=result,independent_original_review=P(B(report)),prior_failure=v.get('prior_failure'),root_replay='ROOT_REPLAY_SEVEN_AND_REMAINING_01_05.json'))
assert len(set(m['module'] for m in mods))==6
A=dict(schema='p196-six-additional-complete-original-admission-v1',status='ACCEPTED_SIX_COMPLETE_MODULES',p196_status='UNDECIDED',before=218,after=224,modules=mods,root_report_replays=J('recovery/ROOT_REPLAY_SEVEN_AND_REMAINING_01_05.json'),qualification='Five actual paired-prefix modules and SevenAdvanceR1; conditional same-history results only. No global196 exclusion, no unconditional new prefix or original-entry assertion. Prior failed Seven attempt stays immutable.')
ap=W(D/'ROOT_ADMISSION_224.json',A);T('reports/research/Direct196Nongrowth/Continuation224/ROOT_ADMISSION_224.json',(D/'ROOT_ADMISSION_224.json').read_bytes())
for folder,manifests,base in [('research_cache/remaining_original_reviews',['REPRODUCTION.json','REPRODUCTION_04_05.json'],'reports/research/Direct196Nongrowth/ActualPairedRemaining/independent_originals'),('research_cache/seven_r1_original_review',['REPRODUCTION.json'],'reports/research/Direct196Nongrowth/OneLowTwoBackSevenAdvance/original_attempt2_review')]:
    included=set()
    for mf in manifests:
        m=J(folder+'/'+mf)
        for n,p in m['artifacts'].items():
            if n in included:continue
            raw=B(folder+'/'+n);q=P(raw);assert q['git_blob']==p['git_blob'];G(base+'/'+n,q);included.add(n)
        raw=B(folder+'/'+mf);G(base+'/'+mf,P(raw))
T('reports/research/Direct196Nongrowth/Continuation224/ROOT_REPLAY_SEVEN_AND_REMAINING_01_05.json',B('recovery/ROOT_REPLAY_SEVEN_AND_REMAINING_01_05.json'))
archive=J('recovery/new_original_archive/ARCHIVE_RECEIPT.json');base='reports/research/Direct196Nongrowth/Continuation224/originals'
G(base+'/'+archive['filename'],archive)
for n in ['ARCHIVE_RECEIPT.json','LIBRARY_RECEIPT.json']:T(base+'/'+n,B('recovery/new_original_archive/'+n))
for n in ['run_bound_local_original.py','prepare_leaf_original.py','prepare_actual_remaining_target.py','archive_new_originals.py','checkpoint_224.py']:T('research/checkpoints/serotine91-repeat-zero-incoming-and-mirrored-following-20261224/drivers/'+n,B('recovery/'+n))
for i in range(7,12):T('reports/research/Direct196Nongrowth/ActualPairedRemaining/activations/'+f'ACTUAL_REMAINING_{i:02d}_ACTIVATION_1.json',B(f'recovery/ACTUAL_REMAINING_{i:02d}_ACTIVATION_1.json'))
for n in ['SEVEN_ADVANCE_ACTIVATION_2.json','SEVEN_FOUR_RETURN_ACTIVATION_1.json','SEVEN_NINE_TEN_RETURN_ACTIVATION_1.json','ODD_SEVEN_EIGHT_ACTIVATION_1.json']:T('reports/research/Direct196Nongrowth/Continuation224/activations/'+n,B('recovery/'+n))
for i in range(6,12):T('reports/research/Direct196Nongrowth/ActualPairedRemaining/observations/'+f'RESULT_{i:02d}_ATTEMPT1.json',B(f'research_cache/actual_remaining_native/{i:02d}/attempt1/RESULT.json'))
for label,folder in [('SevenAdvance','seven_advance_native/attempt2'),('SevenFourReturn','seven_four_return_native/attempt1'),('SevenNineTenReturn','seven_nine_ten_return_native/attempt1'),('OddSevenEight','odd_seven_eight_native/attempt1')]:
    p=R/'research_cache'/folder
    for f in sorted(p.rglob('*')):
        if f.is_file() and 'work' not in f.relative_to(p).parts:T('reports/research/Direct196Nongrowth/Continuation224/'+label+'/'+f.relative_to(p).as_posix(),f.read_bytes())
for n in ['RESTORATION.json','ORIGINAL_DEPENDENCY_REUSE.json']:T('reports/research/Direct196Nongrowth/Continuation224/P13OriginalRestoration/'+n,B('research_cache/p13_restored_original/'+n))
repair=J('research_cache/remaining11_delimiter_r1/SOURCE_PACKET.json');base='research/Direct196Nongrowth/ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredExit/delimiter_repair_r1'
for n in [repair['source_path'],repair['audit_path'],'ENDPOINTS.json','REPAIR.json']:T(base+'/'+n,B('research_cache/remaining11_delimiter_r1/'+n))
G(base+'/SOURCE_PACKET.json',P(B('research_cache/remaining11_delimiter_r1/SOURCE_PACKET.json')))
T('lean/'+repair['module'].replace('.','/')+'.lean',B('research_cache/remaining11_delimiter_r1/'+repair['source_path']))
r2=J('research_cache/u7_nine_ten_return_r2/SOURCE_PACKET.json');base2='research/Direct196Nongrowth/OneLowTwoBackSevenNineTenReturn/source_candidate_r2'
for n in [r2['source_path'],r2['audit_path'],'ENDPOINTS.json','PROOF.md']:T(base2+'/'+n,B('research_cache/u7_nine_ten_return_r2/'+n))
G(base2+'/SOURCE_PACKET.json',P(B('research_cache/u7_nine_ten_return_r2/SOURCE_PACKET.json')))
T('lean/'+r2['module'].replace('.','/')+'.lean',B('research_cache/u7_nine_ten_return_r2/'+r2['source_path']))
S=J('recovery/six_admission_218/STATE.json');key='continuation224_seven_and_paired_prefix5'
S[key]=dict(status='ACTIVE_RESEARCH_P196_UNDECIDED',previous_head='426ecec485787424d2f81f9426798db2107ea9a8',accepted_lane_modules=224,root_admission=ap,modules=mods,archive=archive,library=J('recovery/new_original_archive/LIBRARY_RECEIPT.json'),source_owners=[J('recovery/seven_r1_source/PUBLISHED.json'),J('recovery/new_successor_sources/PUBLISHED.json')],remaining_results=[J(f'research_cache/actual_remaining_native/{i:02d}/attempt1/RESULT.json') for i in range(1,12)],remaining11_repair=dict(packet=P(B('research_cache/remaining11_delimiter_r1/SOURCE_PACKET.json')),status='SOURCE_ONLY_PENDING_FIRST_REPAIRED_ORIGINAL',semantics='One semicolon added to source and matching full audit; no expression/binder/proof change.'),remaining12_status='UNATTEMPTED_DEPENDS_ON_REPAIRED11',new_leaf_results={n:J('research_cache/'+p+'/RESULT.json') for n,p in [('seven_four_return','seven_four_return_native/attempt1'),('seven_nine_ten_return','seven_nine_ten_return_native/attempt1'),('odd_seven_eight','odd_seven_eight_native/attempt1')]},odd_original_custody='Actual full text receipts published here; new object remains locally complete pending next binary custody addition, not included in earlier sealed ZIP.',seven_nine_repair=dict(packet=P(B('research_cache/u7_nine_ten_return_r2/SOURCE_PACKET.json')),status='SOURCE_ONLY_PENDING_REPAIRED_ORIGINAL',change='Typed Q s exit goal then explicit hSEqual rewrite; all full4/types unchanged.'),ownership=dict(root='Serotine334',main='organizer301',task='p196-one-low-two-back-odd-seven-eight-successors-r91',fence=1),live_research='Support: Odd7→small-following→paired-nine finite bridge, unresolvedU3/011/011 explicit. Direct: Seven strictU11 projected return-to-inlet. Verifier: Odd new points/originals, remaining original evidence. P196 unresolved.')
S['current_authority']=key;S['updated_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat();S['accepted']['six_more_224']=dict(admission=ap,modules=mods);W(D/'STATE.json',S)
cp='research/checkpoints/serotine91-repeat-zero-incoming-and-mirrored-following-20261224';parts=[];s=(D/'STATE.json').read_text();(D/'state_parts').mkdir(exist_ok=True)
for i,k in enumerate(range(0,len(s),220000)):
    b=s[k:k+220000].encode();n=f'STATE224.part{i:03d}.jsonpart';(D/'state_parts'/n).write_bytes(b);p=dict(path=cp+'/state224/'+n,**P(b));parts.append(p);T(p['path'],b)
m=dict(schema='p196-full-continuation-state-manifest-v1',status='FULL_STATE_EXACT_PARTS',whole=P((D/'STATE.json').read_bytes()),authority=key,parts=parts,join='UTF-8 bytes concatenated in listed order without separators',prior_full_checkpoint='06cf7a07503a4f07f730bb0a8c1ed949ff87e466');W(D/'STATE_MANIFEST.json',m);T(cp+'/STATE_MANIFEST.json',(D/'STATE_MANIFEST.json').read_bytes());W(D/'TREE_INPUT.json',E);W(D/'INVENTORY.json',I)
print(json.dumps(dict(admission=ap,elements=len(E),state=m['whole'],tree_chars=len((D/'TREE_INPUT.json').read_text()),archive=archive['git_blob'])))
