from pathlib import Path
import hashlib,json,re,zipfile,datetime,shutil

ROOT=Path(__file__).resolve().parent
SRC=ROOT/'lean/P196/X07AdaptiveZeros/CoupledRegularR304'
OUT=ROOT/'checkpoint2'
OUT.mkdir(exist_ok=True)
PREFIX='P196.X07AdaptiveZeros.CoupledRegularR304'
NS='X07AdaptiveZeros.CoupledRegularR304'
REMOTE='calculation/x07_adaptive_collision'
ARCHIVE=REMOTE+'/verification/regular_r304_checkpoint2/regular_r304_local_evidence.zip'

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def dump(p,x):
    p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')

files=sorted(SRC.rglob('*.lean'))
assert len(files)==30
reg=[]
for p in files:
    rel=p.relative_to(SRC)
    module=PREFIX+'.'+str(rel.with_suffix('')).replace('/','.')
    ends=[NS+'.'+n for n in re.findall(r'^#print axioms (\S+)',p.read_text(),re.M)]
    obj=p.with_suffix('.olean')
    assert obj.is_file(),module
    receipts=[]
    for kind in ['verification','compile_only']:
        folder=ROOT/kind/module.replace('.','_')
        receipts.extend(sorted(folder.glob('attempt_*/receipt.json')))
    assert receipts,module
    matched=[]
    for receipt in receipts:
        d=json.loads(receipt.read_text())
        if d.get('source_sha256')==sha(p):
            matched.append((receipt,d))
    assert matched,module
    receipt,d=matched[-1]
    compiled=d.get('compile_succeeded') or any(s.get('step')=='compile' and s.get('exit_code')==0 for s in d.get('steps',[]))
    assert compiled,module
    if module.endswith('.Chunk5'):
        note=json.loads((ROOT/'chunk5_interruption.json').read_text())
        assert sha(receipt)==note['original_receipt_sha256']
        assert sha(p)==note['source_sha256'] and sha(obj)==note['compiled_olean_sha256']
        status='LOCAL_COMPILE_PASS_STANDALONE_REPLAY_INTERRUPTED_NO_ACCEPTANCE'
    else:
        assert d['compiled_olean_sha256']==sha(obj),module
        if d.get('passed'):
            assert {s['step'] for s in d['steps']}=={'compile','official_kernel_replay','axiom_audit'}
            assert all(s['exit_code']==0 for s in d['steps'])
            assert d['requested_endpoints']==ends and d['audited_endpoints']==ends
            status='LOCAL_COMPILE_REPLAY_AUDIT_PASS_FULL_GATE_PENDING'
        else:
            assert d.get('compile_succeeded') is True,module
            status='LOCAL_COMPILE_PASS_FULL_GATE_PENDING'
    reg.append({'module':module,'path':REMOTE+'/drafts/X07AdaptiveZeros/CoupledRegularR304/'+str(rel),'source_sha256':sha(p),'compiled_olean_sha256':sha(obj),'endpoints':ends,'status':status,'evidence_archive':ARCHIVE,'original_receipt_member':str(receipt.relative_to(ROOT)),'original_receipt_sha256':sha(receipt)})
assert sum(len(x['endpoints']) for x in reg)==49
assert sum(x['status']=='LOCAL_COMPILE_REPLAY_AUDIT_PASS_FULL_GATE_PENDING' for x in reg)==5
assert len({e for x in reg for e in x['endpoints']})==49
assert PREFIX+'.TraceAssembly' not in [x['module'][:len(PREFIX+'.TraceAssembly')] for x in reg if x['module']!=PREFIX+'.TraceAssembly']
dump(OUT/'regular_r304_registration.json',reg)

state={'schema':'p196-local-source-checkpoint-v1','status':'ALL_30_MODULES_COMPILE_PASS_COHERENT_REPLAY_GATE_PENDING','module_count':30,'public_endpoint_count':49,'input':{'commit':'eb65e8cc8802b2bbb9df17edad55d55442a9a030','path':REMOTE+'/regular_scale_r304_h489_point.json','sha256':'b8d6b7aba4c0870919304b4be84bd40e6582afcc9b87bb2deb243bb0375bf544','recorded_rows':491,'checked_transitions':490},'accepted_base':{'source_commit':'382f1bf50591255c270ca3459772246766924b08','run_id':51593849522,'artifact_id':17772266038,'zip_sha256':'09de842e78c14fff3289a16fbad40d414f4bf56b687664167b98e815885ef319','closure_policy':'Archive contains all 30 new source/object pairs and exact original local receipts/logs. Existing 265-module accepted129 source/object closure is bounded by its immutable artifact; it is not duplicated or rebuilt.'},'new_verified_dependencies':json.loads((ROOT/'new_verified_dependency_imports.json').read_text()),'dependency_checkpoint':'5f293741f344d35b0d46ab90bd278cdbbf8ccb64','verification':{'compiled_modules':30,'fresh_replay_and_separate_endpoint_audit_modules':[PREFIX+'.TraceChecks.Chunk'+str(i) for i in range(5)],'compile_only_or_interrupted_modules':25,'interrupted_replay':PREFIX+'.TraceChecks.Chunk5','original_receipts_modified':False,'native_ledger_created_or_modified':False,'full_repository_gate':False,'limits':{'address_space_bytes':8589934592,'cpu_seconds_per_command':1200,'wall_seconds_per_command':1200}},'mathematical_statement':{'endpoint':NS+'.fixed_tables_actual_regular_scale_lower_bound','hypotheses':['K allowance : Nat','allowance + 2 = 7 * K','X07AdaptiveZeros.CoupledRegularStepBarrier.ActualRegularLiveBudget (3*K) allowance (X07AdaptiveZeros.CoupledPhysicalScaleNecessity.scaledClockPotential K)'],'conclusion':'44 <= K','actual_witness':{'r':304,'phase_offset':16,'h':489,'source_width':821,'successor_width':822,'source_gap':[256,258],'successor_gap':[257,258],'old_potential':'2*K+85','next_potential':'8*K+168','necessary_inequality':'87 <= 2*K'},'scope':'Necessary fixed-table scale on actual regular-family live histories. No sufficiency or P196 resolution claimed.'},'proof_repairs':[{'file':'Barrier.lean','original_source_sha256':'382f25e90eaaac46485dd5b2b7a791733aeb90fbea962a35673ee02a19a4fa68','final_source_sha256':'2211969d1644568c785e0ec2cb9d266b9a892ab33f16b45850282ad63f00a876','change':'After rewriting terminal_rows.1, explicitly close 821 <= 821 with Nat.le_refl 821. No statement change.','failed_receipt':'compile_only/P196_X07AdaptiveZeros_CoupledRegularR304_Barrier/attempt_0001/receipt.json','failed_source':'failed_sources/Barrier_attempt_0001.lean'}]}
dump(OUT/'state.json',state)
shutil.copyfile('/dev/shm/p196_regular_scale_5c8c/accepted129_recovery_receipt.json',OUT/'accepted129_recovery_receipt.json')

members={}
for p in files:
    members[str(p.relative_to(ROOT))]=p
    members[str(p.with_suffix('.olean').relative_to(ROOT))]=p.with_suffix('.olean')
for folder in ['compile_only','verification','failed_sources']:
    for p in (ROOT/folder).rglob('*'):
        if p.is_file():members[str(p.relative_to(ROOT))]=p
for name in ['compile_only.py','verify_module.py','package_checkpoint.py','trace_chunk_registration.json','chunk5_interruption.json','new_verified_dependency_imports.json']:
    members[name]=ROOT/name
for name in ['regular_r304_registration.json','state.json','accepted129_recovery_receipt.json']:
    members['checkpoint/'+name]=OUT/name
# These original files are evidence, not synthesized acceptance or ledger entries.
manifest={'schema':'p196-r304-recovery-archive-v1','files':{n:{'sha256':sha(p),'bytes':p.stat().st_size} for n,p in sorted(members.items())},'native_ledger_entries_created_or_modified':False,'accepted_base':state['accepted_base']}
dump(OUT/'manifest.json',manifest)
archive=OUT/'regular_r304_local_evidence.zip'
with zipfile.ZipFile(archive,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for name,p in sorted(members.items()):
        assert sha(p)==manifest['files'][name]['sha256']
        z.write(p,name)
    z.write(OUT/'manifest.json','manifest.json')
with zipfile.ZipFile(archive) as z:
    assert len(z.namelist())==len(members)+1==len(set(z.namelist()))
    for name,m in manifest['files'].items():
        b=z.read(name)
        assert len(b)==m['bytes'] and hashlib.sha256(b).hexdigest()==m['sha256'],name
summary={'archive':str(archive),'archive_sha256':sha(archive),'archive_bytes':archive.stat().st_size,'archive_entries':len(members)+1,'manifest_sha256':sha(OUT/'manifest.json'),'registration_sha256':sha(OUT/'regular_r304_registration.json'),'state_sha256':sha(OUT/'state.json'),'modules':30,'endpoints':49,'all_archive_bytes_rechecked':True,'new_lean_invocations':0}
dump(OUT/'pack_receipt.json',summary)
print(json.dumps(summary))
