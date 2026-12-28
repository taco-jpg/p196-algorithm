from pathlib import Path
import ast, gzip, json, hashlib, shutil

P=Path(__file__).resolve().parent
def fp(b):
    if isinstance(b,str): b=b.encode()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def save(n,x): P.joinpath(n).write_text(json.dumps(x,indent=2)+'\n')
items=[
 ('return_kernel','MatchedNineZeroTwoStep','/workspace/scratch/audit-matched-nine-zero-two-step-0001'),
 ('future_one','OneZeroLowFutureExclusions','/workspace/scratch/audit-one-zero-low-future-exclusions-0001'),
 ('actual_return36','SeventeenOneU26OneZero35Transitions36','/home/agent/audit-seventeen-one-u26-one-zero35-transitions36-0001')]
texts=[];bins=[];receipts=[];stages=[];types={};deps={}
for key,module,dn in items:
    d=Path(dn);(P/key).mkdir(exist_ok=True)
    r=json.loads((d/'LEAN_VERIFICATION.json').read_text())
    s=(d/(module+'.lean')).read_bytes();a=(d/(module+'Audit.lean')).read_bytes()
    assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
    assert r['source']==fp(s) and r['audit']==fp(a)
    assert len(r['stages'])==3 and all(x['returncode']==0 and not x['timed_out'] and x['dependency_objects_unchanged'] for x in r['stages'])
    assert r['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864}
    raw=(d/(module+'.olean')).read_bytes();assert fp(raw)==r['object']
    z=gzip.compress(raw,compresslevel=9,mtime=0);assert gzip.decompress(z)==raw
    carrier=key+'/'+module+'.olean.gz';(P/carrier).write_bytes(z)
    bins.append({'path':carrier,**fp(z),'raw':fp(raw)})
    for q in sorted(d.rglob('*')):
        if q.is_file() and q.suffix in ['.lean','.py','.json','.log','.txt']:
            n=key+'/'+str(q.relative_to(d));dest=P/n;dest.parent.mkdir(parents=True,exist_ok=True)
            shutil.copy2(q,dest);texts.append(n)
    failed=[]
    for f in sorted(d.glob('failed_attempt*')):
        j=json.loads((f/'LEAN_VERIFICATION.json').read_text())
        assert j['status']=='FAILED' and len(j['stages'])==1
        assert fp((f/j['stages'][0]['log']).read_bytes())['sha256']==j['stages'][0]['log_sha256']
        failed.append({'directory':key+'/'+f.name,'source':fp((f/(module+'.lean')).read_bytes()),'audit':fp((f/(module+'Audit.lean')).read_bytes()),'stages':j['stages']})
        stages.extend(dict(t,component=key,attempt=f.name,kind='failed_full_compile') for t in j['stages'])
    for t in r['stages']:
        assert fp((d/t['log']).read_bytes())['sha256']==t['log_sha256']
        assert t['object']==r['object']
        assert t['resource_evidence']=={'affinity':[0],'cpu':[60,60],'memory':[8589934592,8589934592],'stack':[67108864,67108864]}
    stages.extend(dict(t,component=key,attempt='successful',kind='checked_current_stage') for t in r['stages'])
    receipts.append({'component':key,'module':module,'source':{'path':key+'/'+module+'.lean',**fp(s)},'literal_audit':{'path':key+'/'+module+'Audit.lean',**fp(a)},'new_object':r['object'],'carrier':carrier,'axioms':r['axioms'],'limits':r['limits'],'stages':r['stages'],'failed_attempts':failed,'full_original_consumer_compiled':False})
    types[key]=json.loads((d/'PUBLIC_TYPES.json').read_text());dd={}
    for n in ast.parse((d/'verify_three_stages.py').read_text()).body:
        if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='dependency_objects':dd=ast.literal_eval(n.value)
    assert all(fp(Path(k).read_bytes())['sha256']==v for k,v in dd.items());deps[key]=dd
assert len(stages)==12
supplier=Path('/workspace/scratch/root64-uniform-nine-phase-transitions/UniformNinePhaseTransitions.lean')
supplier_bytes=supplier.read_bytes();supplier_text=supplier_bytes.decode()
kernel=(P/'return_kernel/MatchedNineZeroTwoStep.lean').read_text()
span=kernel[kernel.index('private theorem base_nine_transfer_scalar'):kernel.index('private theorem nine_high_one')]
assert span.rstrip() in supplier_text
(P/'reference').mkdir(exist_ok=True)
(P/'reference/UniformNinePhaseTransitions.lean.txt').write_bytes(supplier_bytes)
texts.append('reference/UniformNinePhaseTransitions.lean.txt')
copy={'source':fp(supplier_bytes),'source_file':'reference/UniformNinePhaseTransitions.lean.txt','whole_private_span':span,'span':fp(span),'body_exact_from_checked_supplier':True}
save('SOURCE_SCOPE.json',{
 'schema':1,'status':'CHECKED_CONDITIONAL_ACTUAL_NINE_ZERO_RETURN_OR_EXIT36',
 'generic_return':'At an arbitrary index, SAME matched-base0/P=9 and the stated incoming low/reflected frame, plus an explicit next U=9, give Qnext=0 or1. Zero returns to matched base0/P=9/U=9 with the following Q at most1; one exits through A=9/P=8/U=18 and eight correlated incoming rows.',
 'generic_future':'Actual growing q and its nongrowing B/C rows with digit-small D: current q=B=1 and low q/B/C all zero exclude next q values2,7,11,16. No U/P ancestor premise is used.',
 'actual_guards':['U26=1','U27=9','U28=12','U29=9','U31=9','P31=16','U32=6','Q32=9','U33=9','U35=9'],
 'actual_result':'The original SAME witnesses force P35=9, matched A35 base9, V>=37/L>=39 and Q35 in0/1. Q35=0 forces V>=38/L>=40, matched A36 base0, P36=9, U/T/R36=9/9/0, Q36<=1 and the exact zero-low future; if Q36=1, Q37 excludes2,7,11,16. Q35=1 forces A36=9, P36=8, U36=18 and exactly six correlated rows after excluding Q36=7/11.',
 'same_original_witnesses':True,'unconditional_U35_nine':False,'unconditional_nine_propagation':False,'whole_U26_one_branch_exclusion':False,
 'exit_reflected_P37_zero_asserted':False,'realizability_claim':False,'full_original_consumer_unchanged':'7c1a23a693efdad11ccfd6cdf89511c6a726f5b9','global_admission':False,'P196':'UNDECIDED'})
save('COMPONENT_RECEIPTS.json',{'schema':1,'status':'THREE_COMPONENTS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT_PASS','components':receipts,'successful_stage_repetitions':0,'historical_stage_repetitions':0,'original_acquisitions':0,'global_native_gate_invocations':0})
save('PUBLIC_TYPES.json',{'schema':1,'complete_component_public_types':types,'same_history_preserved':True,'literal_audit_complete':True})
save('ATTEMPT_ACCOUNTING.json',{'schema':1,'actual_processes':len(stages),'successful_current_stages':sum(s['kind']=='checked_current_stage' for s in stages),'failed_full_compile_processes':sum(s['kind']=='failed_full_compile' for s in stages),'stages':stages,'total_seconds':sum(s['seconds'] for s in stages),'successful_current_stage_repetitions':0,'historical_imported_stages_repeated':0,'original_acquisitions':0,'compact_decoder_invocations':0,'global_native_gate_invocations':0})
save('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip','mtime':0,'carriers':bins,'all_local_roundtrips_exact':True,'raw_objects_published':False})
save('DEPENDENCY_BINDINGS.json',{'schema':1,'objects':deps,'all_objects_pinned_pre_and_post':True,'current_nine_zero_frame34':{'commit':'5d55cc88cbeb00fb4ee873bb615e5f737dd742dd','readback':'35e947141895ce17ffb24d09ec6b937bd916d94b'},'current_complementary_ports':{'commit':'d66f8d4235759e2cc26c81ce31e27aef351e6931','readback':'a093126950c0e8f8313ad17cfacdb8e16fb14df4'},'checked_private_copy':copy,'generic_parent_api_repeated':False})
save('SCOPE_PHASE_HISTORY.json',{'schema':1,'preparation_labels':'All component-local UNCOMPILED_PREPARATION scope descriptions remain exact historical preparation states. Current actual three-stage receipts establish only the displayed isolated results.','failed_kernel':'One failed compile reported only an unused hRh binder. The exact hRh to _hRh alpha rename preserves hypotheses and proof body; a separate inherited runner axiom-group expectation was corrected before that guard was reached. No failed guard execution is claimed.','failed_future':'One pre-source builder boundary error preceded every Lean process. The first actual compile then failed at addition association; the single private rw normalization preserves the public type and literal audit.','failed_actual':'The full workspace caused a zero-byte preparation file before any Lean process; exact source generation moved to /home/agent. One subsequent compile failed to synthesize closed Rows6 cases; one explicit private-definition unfolding fixes that tactic. Full public proof/type/audit remained unchanged.','excluded_claims':['No failed diagnostic sorryAx is admitted.','No unconditional U35=9 or infinite propagation is established.','The Q35=1 exit does not assert reflected P37=0.','No global proof, native gate, original provider, decoder or old successful-stage execution occurred.']})
(P/'README.md').write_text('''# Checked conditional nine-zero return and exit at column36

Three isolated components preserve the exact SAME A/P/U history. The generic matched-base0 kernel handles an explicit following U=9: a zero Q returns to a matched-base0 nine frame two columns later; a one Q exits through A=9, P=8 and U=18. A separate actual-future lemma excludes next Q values 2, 7, 11 and 16 from the q=B=1, zero-low-carry frame. Their column35 application gives the complete conditional return at36 and six correlated exit rows.

The U35=9 guard is retained. The return does not prove unconditional propagation, and the exit does not assert a zero reflected P37 carry. The full original consumer remains frozen and P196 remains undecided. Every current isolated component passed compilation, official replay and complete imported literal audit under 60 CPU/60 wall seconds, one CPU, 8 GiB memory and 64 MiB stack. All three failed compile attempts, preparatory errors, exact source/tactic corrections and actual costs are retained. No successful or imported stage was repeated.
''')
texts+=['prepare_publication.py','SOURCE_SCOPE.json','COMPONENT_RECEIPTS.json','PUBLIC_TYPES.json','ATTEMPT_ACCOUNTING.json','OBJECT_ENCODING.json','DEPENDENCY_BINDINGS.json','SCOPE_PHASE_HISTORY.json','README.md']
assert len(texts)==len(set(texts))
save('SOURCE_PACKET_MANIFEST.json',{'schema':1,'text_files':[{'path':n,**fp((P/n).read_bytes())} for n in texts],'binary_files':[{k:v for k,v in b.items() if k!='raw'} for b in bins],'self_omitted':True})
texts.append('SOURCE_PACKET_MANIFEST.json');save('PUBLICATION_TEXT_FILES.json',texts)
print(json.dumps({'texts':len(texts),'text_bytes':sum((P/n).stat().st_size for n in texts),'binaries':len(bins),'processes':len(stages),'seconds':sum(s['seconds'] for s in stages)}))
