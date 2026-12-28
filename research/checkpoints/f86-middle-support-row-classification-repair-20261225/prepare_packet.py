import base64, gzip, hashlib, json, pathlib, re, shutil

root=pathlib.Path(__file__).resolve().parent
packet=root/'packet';packet.mkdir(exist_ok=False)
progress=pathlib.Path('/workspace/scratch/cap-middle-declaration-progress-0001/packet')
prior=pathlib.Path('/workspace/scratch/cap-middle-future-scalar-repair-0002/packet')
diagnostic=pathlib.Path('/workspace/scratch/root64-middle-local-diagnostic102')
name='OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport.lean.txt'
source_root='research/checkpoints/f86-middle-support-row-classification-repair-20261225'
def fp(b):
    if isinstance(b,str):b=b.encode()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def put(path,value):
    p=packet/path;p.parent.mkdir(parents=True,exist_ok=True)
    b=(json.dumps(value,indent=2)+'\n').encode() if isinstance(value,dict) else value.encode() if isinstance(value,str) else value
    with p.open('xb') as f:f.write(b)
    return fp(b)
def copy(path,src):return put(path,pathlib.Path(src).read_bytes())
baseline=(progress/'history/R98_FAILED_SOURCE.lean.txt').read_text()
old=(root/'ORIGINAL_DECLARATION.lean.txt').read_text();new=(root/'REPAIRED_DECLARATION.lean.txt').read_text()
assert baseline.count(old)==1
current=baseline.replace(old,new,1)
assert current.replace(new,old,1)==baseline
instrumented=(progress/'draft'/name).read_text();assert instrumented.count(old)==1
instrumented_new=instrumented.replace(old,new,1)
report=json.loads((root/'LEAN_VERIFICATION.json').read_text())
assert report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT'
assert all(s['returncode']==0 and not s['timed_out'] for s in report['stages'])
copy('history/R98_FAILED_SOURCE.lean.txt',progress/'history/R98_FAILED_SOURCE.lean.txt')
copy('history/R98_FULL_TYPE_AUDIT.lean.txt',progress/'draft/FullTypeAudit.lean.txt')
copy('history/R98_FAILED_RUN.json',progress/'history/R98_FAILED_RUN.json')
copy('history/R98_COMPILE.log',progress/'history/R98_COMPILE.log')
copy('history/DIAGNOSTIC_SOURCE.lean.txt',progress/'draft'/name)
copy('history/INSTRUMENTATION_DELTA.json',progress/'INSTRUMENTATION_DELTA.json')
copy('history/PRIOR_PUBLIC_TYPES.json',prior/'PUBLIC_TYPES.json')
put('draft/'+name,current)
copy('draft/FullTypeAudit.lean.txt',progress/'draft/FullTypeAudit.lean.txt')
put('diagnostic/'+name,instrumented_new)
for p in ['RUN.json','ORIGINAL_STDOUT_STDERR.log']:copy('diagnostic_history/'+p,diagnostic/'progress'/p)
for p in ['PROGRESS_AUTHORIZATION.json','LOCAL_DIAGNOSTIC_FAILURE.json']:copy('diagnostic_history/'+p,diagnostic/p)
for p in sorted((root/'references').iterdir()):copy('references/'+p.name,p)
for p in sorted((root/'history').rglob('*')):
    if p.is_file():copy('history/preexecution/'+str(p.relative_to(root/'history')),p)
for p in ['MiddleRowSupportIsolated.lean','MiddleRowSupportIsolatedAudit.lean','EXACT_ROW_DEFINITION.lean.txt','ORIGINAL_DECLARATION.lean.txt','REPAIRED_DECLARATION.lean.txt','LEAN_VERIFICATION.json','compile.log','official_replay.log','imported_audit.log','compile.resource.json','official_replay.resource.json','imported_audit.resource.json','verify_new_component.py','PREEXECUTION_BINDINGS.json']:
    copy('component/'+p,root/p)
object_bytes=(root/'MiddleRowSupportIsolated.olean').read_bytes()
assert fp(object_bytes)==report['object']
compressed=gzip.compress(object_bytes,mtime=0)
encoded=base64.b64encode(compressed)+b'\n'
put('component/MiddleRowSupportIsolated.olean.gz.base64.txt',encoded)
put('component/OBJECT_ENCODING.json',{'schema':1,'status':'SAVED_CHECKED_ISOLATED_OBJECT','format':'gzip then base64 with one final LF','object':fp(object_bytes),'gzip':fp(compressed),'base64_text':fp(encoded),'original_component_result':'LEAN_VERIFICATION.json','new_full_module_object':None})
omega=pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean/Lean/Elab/Tactic/Omega.olean')
put('component/IMPORT_BINDING.json',{'schema':1,'module':'Lean.Elab.Tactic.Omega','path':str(omega),'object':fp(omega.read_bytes()),'capture':'Post-execution physical hash, separately bound to the existing read-only runtime. The driver records compiler/checker/source/audit and same output object before/after stages; this file does not invent an earlier import hash capture.','full5145_runtime_restoration_claim':False,'project_imports':[]})
delta={'schema':1,'status':'EXACT_ONE_PRIVATE_PROOF_BODY_REPLACEMENT','declaration_index':46,'declaration':'middle_row_support','baseline':fp(baseline),'current':fp(current),'before_text':old,'after_text':new,'before':fp(old),'after':fp(new),'header':fp(old.split(':= by',1)[0]),'forward_inverse_exact':True,'diagnostic_baseline':fp(instrumented),'diagnostic_current':fp(instrumented_new),'same_single_replacement_in_marked_variant':True,'unchanged_markers':50,'replacement_component':'component/MiddleRowSupportIsolated.lean','full_consumer_compiled':False}
put('EXACT_PRIVATE_PROOF_DELTA.json',delta)
def spans(s):
    ms=list(re.finditer(r'^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)',s,re.M))
    return [(m.group(1),s[m.start():ms[i+1].start() if i+1<len(ms) else s.index('#print axioms',m.start())]) for i,m in enumerate(ms)]
old_spans=spans(baseline);new_spans=spans(current);assert len(old_spans)==len(new_spans)==49
bindings=[]
for i,((n,a),(m,b)) in enumerate(zip(old_spans,new_spans),1):
    assert n==m and a.split(':=',1)[0]==b.split(':=',1)[0]
    assert (a!=b) if n=='middle_row_support' else (a==b)
    bindings.append({'index':i,'name':n,'before':fp(a),'after':fp(b),'header_unchanged':True,'body_changed':n=='middle_row_support'})
put('DECLARATION_BINDINGS.json',{'schema':1,'count':49,'unchanged_headers':49,'unchanged_other_complete_declarations':48,'declarations':bindings,'span_rule':'Declaration keyword through the exact separator before the next declaration; final declaration through the LF preceding #print axioms.'})
types=json.loads((prior/'PUBLIC_TYPES.json').read_text());types['source']=fp(current)
put('PUBLIC_TYPES.json',types)
put('COMPONENT_TO_SOURCE_BINDING.json',{'schema':1,'current_source':fp(current),'component_source':report['source'],'component_expanded_literal_audit':report['audit'],'private_header_exact':True,'whole_replacement_exact':fp(new),'row_definition_exact':fp((root/'EXACT_ROW_DEFINITION.lean.txt').read_bytes()),'exposure':'The component retains the exact private header/body and uses a separate public wrapper with the same arguments. Its imported audit expands all nine literal rows. No wrapper or new declaration is inserted in the full consumer.','checked_object':report['object'],'axioms':report['axioms'],'full_consumer_compiled':False})
scope={'schema':1,'status':'SOURCE_ONLY_PRIVATE_ROW_CLASSIFICATION_REPAIR_WITH_CHECKED_ISOLATED_COMPONENT','author':'cap_continuation under Root64 explicit declaration46 repair assignment','source':fp(current),'audit':types['audit'],'diagnostic_source':fp(instrumented_new),'scope':{'new_modules':1,'full_endpoints':1,'original_binders':17,'original_premises':14,'original_conclusion_implications':5,'additional_public_premises':0},'private_proof_changed':'middle_row_support only','unchanged_headers':49,'unchanged_other_complete_declarations':48,'public_proof_changed':False,'entire_public_suffix_unchanged':True,'literal_audit_unchanged':True,'same_witnesses_preserved':True,'prior_middle_future_scalar_repair_preserved':True,'diagnostic_markers_unchanged':50,'full_consumer_compiled':False,'native_acceptance':False,'new_full_module_object':None,'control_approval':False,'current_global_pool_change':0,'full_native_or_provider_calls':0,'old_scalar_or_native_reruns':0,'component_attempts':1,'component_processes':3,'component_status':report['status'],'component_limits':report['limits'],'existing_full_native_limits_unchanged':{'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864},'external_kill_cause':None,'R98_failing_declaration':None,'measurement_qualification':'The local diagnostic identifies declaration46 as active before SIGKILL. The isolated replacement passed all three stages; no full-module speedup or full-source success is claimed.','new_branch':None,'new_native_run':None,'new_original_ledger':{'ART':0,'LOG':0,'decoder':0,'success_verifier':0},'P196':'UNDECIDED'}
put('SOURCE_SCOPE.json',scope)
put('PROVENANCE.json',{'schema':1,'source_root':source_root,'exact_baseline':{'source_commit':'fd85cae74af3213bac48facd8d774a18b9191a06','source_root':'research/checkpoints/f86-middle-support-future-scalar-isolation-repair-20261225','genuine_review':'94063a84f6564f7b8c3f5fead6376d9707c04f81','genuine_readback':'a2790139868caff420665c9a4cfc5ca695358506','actual_failed_head':'eb40bc5c72ad3c1cac889a08aad61c91279681c3','actual_failed_custody':'879947394237d44ce884b52fbab95eaa5b18892e','old_originals':'ART1 LOG0 decoder0 verifier0 CLOSED'},'diagnostic_preparation':{'candidate':'f8a5e69ffc5c98978a787eb67f153726b194b86c','readback':'9e407a491a8deaab969dc16c110577f0b20f891e','source':fp(instrumented),'actual_root_authority':'4c9d0c42ddf9cd42d4e3094ade305a1fcfbbe806','actual_saved_run_file':'diagnostic_history/RUN.json','actual_saved_log_file':'diagnostic_history/ORIGINAL_STDOUT_STDERR.log','provider_calls':0,'full5145_runtime_equivalence':False},'prior_genuine_receipts':{'review':fp((root/'references/PRIOR_GENUINE_SOURCE_REVIEW.json').read_bytes()),'readback':fp((root/'references/PRIOR_GENUINE_SOURCE_READBACK.json').read_bytes())},'independent_current_review':None,'publication_parent':'9e407a491a8deaab969dc16c110577f0b20f891e','source_only':True,'historical_records_are_not_current_acceptance':True})
copy('CHECK_REPAIR_DATA.py',root/'CHECK_REPAIR_DATA.py')
copy('build_component.py',root/'build_component.py')
copy('prepare_packet.py',root/'prepare_packet.py')
put('README.md','# Declaration 46 closed row classification\n\nThe exact private `middle_row_support` type and all nine correlated rows are retained. Four small bound proofs discard unrelated hypotheses. The existing finite split then substitutes all determined variables and closes by simplification. The new standalone component passed compile, official replay, and a fully expanded literal audit on its first Lean attempt under 60-second limits.\n\nThe complete original consumer is SOURCE_ONLY. One private proof body changes; all 49 headers, all 48 other complete declarations, the whole public proof/type and the 17/14/five literal audit remain exact. The optional diagnostic source retains every existing physical marker command. No full native execution, provider request, branch action, resource increase or new acceptance is performed.\n\nThe saved local diagnostic stopped with declaration46 active and SIGKILL; its kill cause and the earlier R98 failing declaration are not established. The earlier scalar repair and all failed histories are retained. The preexecution 956-versus-957-byte fragment-boundary assertion and local one-LF receipt materialization corrections are preserved separately; neither started a Lean process.\n\nRun only pure DATA verification with `python3 CHECK_REPAIR_DATA.py PACKET NEW_REPORT.json`. The saved stage driver is evidence, not authorization to repeat it.\n')
recipe_rows=[{'path':str(p.relative_to(packet)),**fp(p.read_bytes())} for p in sorted(packet.rglob('*')) if p.is_file()]
put('AUTHOR_DATA_INPUT_RECIPE.json',{'schema':1,'entrypoint':'python3 CHECK_REPAIR_DATA.py PACKET NEW_REPORT.json','inputs':recipe_rows,'input_count':len(recipe_rows),'execution_scope':'Pure current source, saved-log, resource and object-carrier DATA only. No Lean, official checker, native controller, provider, or old suite invocation.'})
print(json.dumps({'root':str(packet),'source':fp(current),'audit':types['audit'],'diagnostic_source':fp(instrumented_new),'input_count':len(recipe_rows),'source_root':source_root},indent=2))
