from pathlib import Path
import ast, gzip, json, hashlib, shutil

P=Path(__file__).resolve().parent
def fp(b):
    if isinstance(b,str): b=b.encode()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def save(n,x): P.joinpath(n).write_text(json.dumps(x,indent=2)+'\n')
items=[
 ('future_zero_two_step','ComplementaryFutureZeroTwoStep','audit-complementary-future-zero-two-step-0001'),
 ('nine_zero_frame34','SeventeenOneU26OneNineZeroFrame34','audit-seventeen-one-u26-one-nine-zero-frame34-0001')]
texts=[]; bins=[]; receipts=[]; stages=[]; types={}; deps={}
for key,module,dn in items:
    d=Path('/workspace/scratch')/dn
    (P/key).mkdir(exist_ok=True)
    r=json.loads((d/'LEAN_VERIFICATION.json').read_text())
    s=(d/(module+'.lean')).read_text();a=(d/(module+'Audit.lean')).read_text()
    assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
    assert r['source']==fp(s) and r['audit']==fp(a)
    assert len(r['stages'])==3 and all(x['returncode']==0 and not x['timed_out'] and x['dependency_objects_unchanged'] for x in r['stages'])
    raw=(d/(module+'.olean')).read_bytes();assert fp(raw)==r['object']
    z=gzip.compress(raw,compresslevel=9,mtime=0);assert gzip.decompress(z)==raw
    carrier=key+'/'+module+'.olean.gz';(P/carrier).write_bytes(z)
    bins.append({'path':carrier,**fp(z),'raw':fp(raw)})
    for q in sorted(d.rglob('*')):
        if q.is_file() and q.suffix in ['.lean','.py','.json','.log']:
            n=key+'/'+str(q.relative_to(d));dest=P/n;dest.parent.mkdir(parents=True,exist_ok=True)
            shutil.copy2(q,dest);texts.append(n)
    failed=[]
    for f in sorted(d.glob('failed_attempt*')):
        j=json.loads((f/'LEAN_VERIFICATION.json').read_text())
        assert j['status']=='FAILED' and len(j['stages'])==1
        failed.append({'directory':key+'/'+f.name,'source':fp((f/(module+'.lean')).read_bytes()),'audit':fp((f/(module+'Audit.lean')).read_bytes()),'stages':j['stages']})
        stages.extend(dict(t,component=key,attempt=f.name,kind='failed_full_compile') for t in j['stages'])
    stages.extend(dict(t,component=key,attempt='successful',kind='checked_current_stage') for t in r['stages'])
    receipts.append({'component':key,'module':module,'source':{'path':key+'/'+module+'.lean',**fp(s)},'literal_audit':{'path':key+'/'+module+'Audit.lean',**fp(a)},'new_object':r['object'],'carrier':carrier,'axioms':r['axioms'],'limits':r['limits'],'stages':r['stages'],'failed_attempts':failed,'full_original_consumer_compiled':False})
    types[key]=json.loads((d/'PUBLIC_TYPES.json').read_text());dd={}
    for n in ast.parse((d/'verify_three_stages.py').read_text()).body:
        if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='dependency_objects':dd=ast.literal_eval(n.value)
    assert all(fp(Path(k).read_bytes())['sha256']==v for k,v in dd.items());deps[key]=dd
supplier=Path('/workspace/scratch/root64-uniform-nine-phase-transitions/UniformNinePhaseTransitions.lean')
supplier_bytes=supplier.read_bytes()
copy=json.loads((P/'nine_zero_frame34/CHECKED_PRIVATE_COPY.json').read_text())
assert fp(supplier_bytes)['sha256']==copy['source_sha256']
assert copy['whole_private_span'] in supplier_bytes.decode()
assert copy['whole_private_span'] in (P/'nine_zero_frame34/SeventeenOneU26OneNineZeroFrame34.lean').read_text()
(P/'reference').mkdir(exist_ok=True)
(P/'reference/UniformNinePhaseTransitions.lean.txt').write_bytes(supplier_bytes)
texts.append('reference/UniformNinePhaseTransitions.lean.txt')
save('SOURCE_SCOPE.json',{
 'schema':1,'status':'CHECKED_CONDITIONAL_ACTUAL_NINE_ZERO_FRAME34',
 'generic_future':'Actual growing q, its two nongrowing future rows, and a digit-small third future row: qi=9, lowqi=1, reflectedqi=0, Bi=9, lowBi=0, lowCi=1 imply q(i+1) is not2; q(i+1)=1 excludes q(i+2)=1; q(i+1)=7 restricts q(i+2) to2 or11.',
 'actual_guards':['U26=1','U27=9','U28=12','U29=9','U31=9','P31=16','U32=6','Q32=9','U33=9'],
 'actual_result':'The unchanged SAME A/P/U history forces Q33=1, P33=P34=9, matched A33 base9 and A34 base0, V>=36 and L>=38. U34/T34/R34/Q34=9/9/0/0, low U/T/R35=0/1/0, reflected U/T/R35=1/1/0. The actual future has lowQ34=reflectedQ34=0, B34=1, lowB34=1, lowC34=0.',
 'same_original_witnesses':True,'unconditional_nine_propagation':False,'whole_U26_one_branch_exclusion':False,
 'realizability_claim':False,'full_original_consumer_unchanged':'7c1a23a693efdad11ccfd6cdf89511c6a726f5b9',
 'global_admission':False,'P196':'UNDECIDED'})
save('COMPONENT_RECEIPTS.json',{'schema':1,'status':'TWO_COMPONENTS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT_PASS','components':receipts,'successful_stage_repetitions':0,'historical_stage_repetitions':0,'original_acquisitions':0,'global_native_gate_invocations':0})
save('PUBLIC_TYPES.json',{'schema':1,'complete_component_public_types':types,'same_history_preserved':True,'literal_audit_complete':True})
save('ATTEMPT_ACCOUNTING.json',{'schema':1,'actual_processes':len(stages),'successful_current_stages':sum(s['kind']=='checked_current_stage' for s in stages),'failed_full_compile_processes':sum(s['kind']=='failed_full_compile' for s in stages),'stages':stages,'total_seconds':sum(s['seconds'] for s in stages),'successful_current_stage_repetitions':0,'historical_imported_stages_repeated':0,'original_acquisitions':0,'compact_decoder_invocations':0,'global_native_gate_invocations':0})
save('OBJECT_ENCODING.json',{'schema':1,'encoding':'gzip','mtime':0,'carriers':bins,'all_local_roundtrips_exact':True,'raw_objects_published':False})
save('DEPENDENCY_BINDINGS.json',{'schema':1,'objects':deps,'all_objects_pinned_pre_and_post':True,'current_three_rows32':{'commit':'d66f8d4235759e2cc26c81ce31e27aef351e6931','readback':'a093126950c0e8f8313ad17cfacdb8e16fb14df4'},'previous_conditional_convergence':{'commit':'70b215a6e9cbea71716d1f46552d29d154a1203d','readback':'85b281ab63e1f3b31807748d09e25322ce696748'},'checked_private_copy':copy,'generic_parent_api_repeated':False})
save('SCOPE_PHASE_HISTORY.json',{'schema':1,'preparation_labels':'Component-local UNCOMPILED_PREPARATION descriptions remain exact historical states; current actual three-stage receipts establish the isolated results.','failed_compile':'The first actual-history compile returned1 after15.312761588000285seconds. It had an unavailable Eq.le projection and unresolved definitionally equal B/C aliases and carry indices; its complete source, log and receipt remain retained. Five exact proof normalization groups recover the full failed source by inverse; the public type and literal audit remain unchanged. The failed sorryAx diagnostic is not admitted.','current_scope':'This is a conditional actual history frame, not whole-branch exclusion, realizability, or unconditional propagation. All inputs are the existing same witnesses and the stated selected rows.'})
(P/'README.md').write_text('''# Checked conditional actual nine-zero frame at column34

The generic future theorem gives a two-step obstruction for the zero reflected-carry polarity. Its application to the existing SAME A/P/U history selects Q33=1, then forces Q34=0 and the exact U/T/R/Q34 row9/9/0/0. Both original ancestor witnesses are preserved: P33=P34=9, A33 has matched base9, and A34 has matched base0. The width grows internally to V>=36 and L>=38. The actual future B34=1 and its low carries are included for the next continuation.

These conclusions retain all displayed branch guards, including U33=9. They do not assert that the branch is impossible or that the frame propagates without further work. Both isolated components passed compilation, official replay and full imported literal audit under60 CPU/60 wall seconds, one CPU,8GiB address space and64MiB stack. The failed first actual-history compilation and its exact normalization-only correction are retained. Successful and imported stages were not repeated. The full original consumer is unchanged; P196 remains undecided.
''')
texts+=['prepare_publication.py','SOURCE_SCOPE.json','COMPONENT_RECEIPTS.json','PUBLIC_TYPES.json','ATTEMPT_ACCOUNTING.json','OBJECT_ENCODING.json','DEPENDENCY_BINDINGS.json','SCOPE_PHASE_HISTORY.json','README.md']
assert len(texts)==len(set(texts))
save('SOURCE_PACKET_MANIFEST.json',{'schema':1,'text_files':[{'path':n,**fp((P/n).read_bytes())} for n in texts],'binary_files':[{k:v for k,v in b.items() if k!='raw'} for b in bins],'self_omitted':True})
texts.append('SOURCE_PACKET_MANIFEST.json');save('PUBLICATION_TEXT_FILES.json',texts)
print(json.dumps({'texts':len(texts),'text_bytes':sum((P/n).stat().st_size for n in texts),'binaries':len(bins),'processes':len(stages),'seconds':sum(s['seconds'] for s in stages)}))
