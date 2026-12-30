import ast,copy,difflib,hashlib,json,pathlib,re,shutil,subprocess,time

W=pathlib.Path('/workspace/scratch/494839441414')
B=W/'root_third65_resume2_preparation'
S=W/'frontier_third79_reopening_preparation'
O=W/'semantic_third79_controls'
OUT=W/'root_third79_reopening_execution'
NODE='/opt/codex/runtimes/codex-primary-runtime/dependencies/node/bin/node'
O.mkdir(parents=True,exist_ok=True)
def pin_bytes(x):return {'git_blob':hashlib.sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest(),'bytes':len(x),'sha256':hashlib.sha256(x).hexdigest()}
def pin(p):return pin_bytes(p.read_bytes())
def write(n,v):
 p=O/n;p.parent.mkdir(parents=True,exist_ok=True)
 p.write_text(v if isinstance(v,str) else json.dumps(v,indent=2,ensure_ascii=False)+'\n');return pin(p)
def load(p):return json.loads(p.read_text())
def cp(p,n):
 q=O/n;q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q);return pin(q)
def exact(p,expected):
 q=pin(p);assert q==expected,(str(p),q,expected);return q
checks=[]
def check(k,v,evidence=None):
 checks.append({'name':k,'pass':bool(v),'evidence':evidence})
 if not v:raise AssertionError(k)

old_binding=load(B/'DRIVER_BINDINGS.json');boundary=load(S/'BOUNDARY.json');sourcepin=boundary['program']
check('current_source_pin',sourcepin['git_blob']=='6721c3a5b54b5625da6b2fcb1b53e114ae7cacc1')
exact(S/'reopen_third_column_through79.js',sourcepin)
check('all_fourteen_inputs',len(boundary['inputs'])==14)
check('original_twelve_input_records_unchanged',boundary['inputs'][:12]==old_binding['inputs'])
check('algorithm_limits_exact',boundary['algorithm_limits']==old_binding['algorithm_limits'])
check('output_not_created',not OUT.exists())
check('frozen_output_contract',boundary['future_output_root']==str(OUT))
check('physical_terminal_table_readonly',boundary['inputs'][-2]['pin']['git_blob']=='87fdda6fbeb1a099f25bee6136ca2c890f34ff43')
for n in ['BOUNDARY.json','reopen_third_column_through79.js','HANDOFF.json','INDEX.json','MANIFEST.json','COMPLETE_API.json','SOURCE_INVERSE.json','AUTHOR_COMPARISON.json','SOURCE_ARGUMENT.md','REFERENCE_PINS.json','PUBLICATION.json']:
 cp(S/n,n if n in ['BOUNDARY.json','reopen_third_column_through79.js'] else 'source_packet/'+n)
for n in ['resume_third_column_to65.js','driver/run_terminal_once.cjs','monitor_once.py','DRIVER_BINDINGS.json','BOUNDARY.json','HANDOFF.json','FILE_INDEX.json','MANIFEST.json','WORKER_INVERSE.json','MONITOR_INVERSE.json','BINDINGS_INVERSE.json','BOUNDARY_INVERSE.json','FULL_BOUND_CONTROL_PREFLIGHT.json','AUTHOR_COMPARISON.json']:
 cp(B/n,'baseline/'+n)

write('HISTORY_REFERENCES.json',{'schema':'p196-third79-original-control-and-source-history-v1','prior_control_index':{'pin':pin(B/'FILE_INDEX.json'),'complete_record':load(B/'FILE_INDEX.json')},'prior_control_handoff':{'pin':pin(B/'HANDOFF.json'),'complete_record':load(B/'HANDOFF.json')},'source_author_index':{'pin':pin(S/'INDEX.json'),'complete_record':load(S/'INDEX.json')},'qualification':'All original records and their logical raw input transport qualifications are preserved. These historical input references are not newly created raw Git blobs. No old source or input file was changed.'})

operations=[]
def replace(text,old,new,label,count=1):
 check('replacement_count_'+label,text.count(old)==count)
 operations.append({'label':label,'old':old,'new':new,'count':count})
 return text.replace(old,new)
old_worker=(B/'driver/run_terminal_once.cjs').read_text();worker=old_worker
worker=replace(worker,str(B),str(O),'worker_source_root')
worker=replace(worker,str(W/'root_third65_resume2_execution'),str(OUT),'worker_output_root')
old_bp=json.dumps(old_binding['boundary_pin'],separators=(',',':'));new_bp=json.dumps(pin(O/'BOUNDARY.json'),separators=(',',':'))
worker=replace(worker,old_bp,new_bp,'worker_boundary_pin')
worker=replace(worker,json.dumps(old_binding['source_pin'],separators=(',',':')),json.dumps(sourcepin,separators=(',',':')),'worker_source_pin')
worker=replace(worker,'resume_third_column_to65.js','reopen_third_column_through79.js','worker_source_filename')
worker=replace(worker,"Object.keys(values).length===12,'all twelve exact raw arguments'","Object.keys(values).length===14,'all fourteen exact raw arguments'",'worker_input_count')
old_roles="['flat','leftRows','firstBase','firstDelta','twoBase','twoDelta','thirdBase','thirdDelta','lateBase','projection','resume0','resume1']"
new_roles="['flat','leftRows','firstBase','firstDelta','twoBase','twoDelta','thirdBase','thirdDelta','lateBase','projection','resume0','resume1','terminal79','terminalJoin']"
worker=replace(worker,old_roles,new_roles,'worker_argument_roles')
worker=replace(worker,'P196.third65-resume-','P196.third79-reopening-','worker_receipt_namespace',5)
worker=replace(worker,'source_phase_interval:[22,65]','source_phase_interval:boundary.source_phase_interval,computed_state_interval:boundary.computed_state_interval,terminal_table_interval:boundary.terminal_table_interval','worker_exact_intervals')
worker=replace(worker,'return resumeThirdColumnTo65;','return reopenThirdColumnThrough79;','worker_entry_name')
worker=replace(worker,'[values.resume0,values.resume1],limits);','[values.resume0,values.resume1],values.terminal79,values.terminalJoin,limits);','worker_exact_call')
worker=replace(worker,'P196.sparse-third-column-resume-through65.v1','P196.sparse-third-column-reopening-through79.v1','worker_result_schema')
old_q='Computational only. This distinct continuation imports both ordered completed partial horizon65 snapshots and resumes the latest exact interrupted candidate. Any reduction concerns the exact original136 saved contexts with width15. Prior completed candidates are not replayed. Positive truncated continuations are not caps. Completed negative memos require finite certificates and same-row actual transport. No55/56/57 profile premise or whole P196 decision is asserted.'
new_q='Computational only. This stronger-endpoint query imports both ordered free65 partial snapshots and the complete audited65-through79 table plus exact saved join. All old completed negatives remain reusable; old positive state labels only order alternatives, while12 complete decision witnesses in the45 terminal set are retained. The149 invalidated chosen positives and108 previous unknown decisions remain unresolved before this call. SAME original phase21 assignments and c22,c23,c24 are preserved. The recurrence runs only22..65 and consumes the saved terminal79 predicate; no terminal census or incoming enumeration is repeated. Necessary width15 prefix paths are not caps. No55/56/57 profile premise, outgoing79 edge or whole P196 decision is asserted.'
worker=replace(worker,old_q,new_q,'worker_qualification')
worker_ops=operations.copy();operations.clear();wp=write('driver/run_terminal_once.cjs',worker)

binding=copy.deepcopy(old_binding)
binding.update({'schema':'P196.third79-reopening-driver-bindings.v1','ready':False,'worker_path':str(O/'driver/run_terminal_once.cjs'),'worker_pin':wp,'source_path':str(O/'reopen_third_column_through79.js'),'source_pin':sourcepin,'boundary_path':str(O/'BOUNDARY.json'),'boundary_pin':pin(O/'BOUNDARY.json'),'output_root':str(OUT),'source_review':None,'inputs':boundary['inputs'],'source_review_status':'PENDING_PARENT_INDEPENDENT_SOURCE_API_REVIEW','control_review_status':'PENDING_PARENT_INDEPENDENT_FULL_CONTROL_REVIEW','prior_source_review_history':old_binding['source_review']})
bp=write('DRIVER_BINDINGS.json',binding)
old_monitor=(B/'monitor_once.py').read_text();monitor=old_monitor
monitor=replace(monitor,str(W/'root_third65_resume2_execution'),str(OUT),'monitor_output_root')
monitor=replace(monitor,json.dumps(pin(B/'DRIVER_BINDINGS.json'),separators=(',',':')),json.dumps(bp,separators=(',',':')),'monitor_bindings_pin')
monitor=replace(monitor,'P196.third65-resume-','P196.third79-reopening-','monitor_receipt_namespace',5)
needle="    # Exclusive directory creation is the outer no-retry latch. An old output\n"
gate="    exact(HERE/'DRIVER_BINDINGS.json',BINDINGS_PIN)\n    pending_binding=json.loads((HERE/'DRIVER_BINDINGS.json').read_text())\n    if pending_binding.get('ready') is not True:\n        raise SystemExit('Inert preparation: independent source and control reviews must be bound before invocation.')\n    source_review=pending_binding.get('source_review')\n    if not isinstance(source_review,str) or not re.fullmatch(r'[0-9a-f]{40}',source_review) or source_review=='0'*40:\n        raise SystemExit('A real immutable parent source-review pin is required.')\n"
monitor=replace(monitor,needle,gate+needle,'monitor_inert_gate_before_latch')
monitor_ops=operations.copy();operations.clear();mp=write('monitor_once.py',monitor)

def inverse(label,before,after,ops):
 reconstructed=after
 for op in reversed(ops):
  check(label+'_inverse_region_'+op['label'],reconstructed.count(op['new'])==op['count'])
  reconstructed=reconstructed.replace(op['new'],op['old'])
 check(label+'_whole_inverse',reconstructed==before)
 return write(label+'_INVERSE.json',{'schema':'p196-third79-whole-source-inverse-v1','before':pin_bytes(before.encode()),'after':pin_bytes(after.encode()),'operations':ops,'whole_inverse_pass':True,'subject_or_query_invocations':0})
wi=inverse('WORKER',old_worker,worker,worker_ops);mi=inverse('MONITOR',old_monitor,monitor,monitor_ops)
binding_ops=[]
for k in sorted(set(old_binding)|set(binding)):
 if old_binding.get(k)!=binding.get(k) or (k in old_binding)!=(k in binding):binding_ops.append({'field':k,'had_before':k in old_binding,'before':old_binding.get(k),'after':binding.get(k)})
recovered=copy.deepcopy(binding)
for op in binding_ops:
 if op['had_before']:recovered[op['field']]=op['before']
 else:del recovered[op['field']]
check('binding_whole_inverse',recovered==old_binding)
bi=write('BINDINGS_INVERSE.json',{'schema':'p196-third79-binding-whole-inverse-v1','before':pin(B/'DRIVER_BINDINGS.json'),'after':bp,'operations':binding_ops,'whole_inverse_pass':True})
inputs=[]
for item in boundary['inputs']:
 p=pathlib.Path(item['path']);q=exact(p,item['pin']);value=json.loads(p.read_text());selected=value if item['json_field'] is None else value[item['json_field']]
 inputs.append({'argument':item['argument'],'path':str(p),'json_field':item['json_field'],'pin':q,'selected_field_type':type(selected).__name__,'whole_file_pin_pass':True})
 check('input_pin_'+item['argument'],q==item['pin'])
check('all14_exact_arguments',len(inputs)==14 and len({x['argument'] for x in inputs})==14)
check('frozen_math_source_unchanged',pin(O/'reopen_third_column_through79.js')==sourcepin)
check('frozen_boundary_unchanged',pin(O/'BOUNDARY.json')==pin(S/'BOUNDARY.json'))
check('host_limits_unchanged',binding['limits']==old_binding['limits'])
check('algorithm_limits_unchanged',binding['algorithm_limits']==old_binding['algorithm_limits'])
check('worker_single_query_call',worker.count('const result=query(')==1)
check('inert_gate_before_output_latch',monitor.index("pending_binding.get('ready')")<monitor.index('OUT.mkdir('))
check('inert_gate_has_no_unknown_source_peer',binding['ready'] is False and binding['source_review'] is None)
check('monitor_unchanged_automatic_retry_false',monitor.count("'retry_allowed':False")==old_monitor.count("'retry_allowed':False"))
check('worker_full_raw_before_receipt',worker.index("save('RESULT_DATA.json.partial',full)")<worker.index("const receipt=save('EXECUTION_RECEIPT.json'"))
check('old_history_qualifications_exact',boundary['prior_host_qualifications']==load(B/'BOUNDARY.json')['ordered_history_host_qualifications'])
def pyblocks(t):
 a=ast.parse(t);ls=t.splitlines(keepends=True);return {n.name:''.join(ls[n.lineno-1:n.end_lineno]) for n in a.body if isinstance(n,ast.FunctionDef)}
before_blocks=pyblocks(old_monitor);after_blocks=pyblocks(monitor)
helper_records=[]
for n in before_blocks:
 same=before_blocks[n]==after_blocks[n]
 helper_records.append({'name':n,'before':before_blocks[n],'after':after_blocks[n],'unchanged':same})
 if n!='main':check('monitor_helper_exact_'+n,same)
js_helper_names=['pin','assert','exact','save']
worker_helpers=[]
for i,n in enumerate(js_helper_names):
 start=old_worker.index('function '+n+'(');end=old_worker.index('function '+js_helper_names[i+1]+'(',start) if i+1<len(js_helper_names) else old_worker.index('let entered=',start)
 old=old_worker[start:end];start2=worker.index('function '+n+'(');new=worker[start2:start2+len(old)];check('worker_helper_exact_'+n,old==new);worker_helpers.append({'name':n,'full':old,'unchanged':True})
parse=[]
for name in ['driver/run_terminal_once.cjs','reopen_third_column_through79.js']:
 command=[NODE,'--check',str(O/name)];st=time.monotonic();r=subprocess.run(command,capture_output=True,text=True,timeout=20)
 parse.append({'path':name,'command':command,'returncode':r.returncode,'stdout':r.stdout,'stderr':r.stderr,'elapsed_seconds':time.monotonic()-st,'mode':'SYNTAX_ONLY_NO_EVALUATION'})
 check('syntax_only_'+name,r.returncode==0)
check('output_still_absent',not OUT.exists())
auth=write('INPUT_AUTHENTICATION.json',{'schema':'p196-third79-control-preparation-input-authentication-v1','inputs':inputs,'source':sourcepin,'source_body_invocations':0,'query_invocations':0,'input_files_modified':0})
pf=write('PREFLIGHT.json',{'schema':'p196-third79-static-control-preflight-v1','node_syntax_only':parse,'python_AST_only':{'path':'monitor_once.py','functions':list(after_blocks),'parsed':True},'monitor_invocations':0,'worker_invocations':0,'query_invocations':0,'fixture_invocations':0,'output_created':False,'Node_version_calls':0,'Lean_invocations':0})
comparison=write('AUTHOR_COMPARISON.json',{'schema':'p196-third79-control-author-comparison-v1','checks':checks,'count':len(checks),'monitor_blocks':helper_records,'worker_helpers':worker_helpers,'worker_regions':len(worker_ops),'monitor_regions':len(monitor_ops),'binding_fields':len(binding_ops),'source_changed':False,'boundary_changed':False,'actions':{'query':0,'worker':0,'monitor':0,'fixture':0,'Lean':0}})
manifest=write('MANIFEST.json',{'schema':'p196-third79-inert-control-manifest-v1','status':'INERT_SOURCE_AND_CONTROL_REVIEW_PENDING_NOT_INVOKED','source':sourcepin,'boundary':pin(O/'BOUNDARY.json'),'worker':wp,'monitor':mp,'bindings':bp,'inverses':{'worker':wi,'monitor':mi,'bindings':bi},'input_authentication':auth,'preflight':pf,'author_comparison':comparison,'baseline':{'resume2_handoff':pin(B/'HANDOFF.json'),'resume2_index':pin(B/'FILE_INDEX.json'),'status':'PREPARED_NOT_INVOKED_SUPERSEDED','inherited_closed_previous_control_peer':'38302357a171d5af9d6abf96c56be250fe7f3a60'},'source_packet':{'handoff':pin(S/'HANDOFF.json'),'index':pin(S/'INDEX.json')},'complete_history_references':pin(O/'HISTORY_REFERENCES.json'),'input_count':14,'call_mapping':boundary['call_mapping'],'limits':binding['limits'],'algorithm_limits':binding['algorithm_limits'],'ready':False,'source_review':None,'driver_review':'PENDING_PARENT_FULL_REVIEW_AND_REQUIRED_CLI_PIN','future_output_root':str(OUT),'history_qualifications':boundary['prior_host_qualifications'],'qualification':'No source, monitor, worker body, fixture, query or native invocation. Node syntax checking and Python AST parsing do not execute the controls or mathematical source. Parent owns independent complete review and any sole future invocation.'})
files=[{'path':str(p.relative_to(O)),**pin(p)} for p in sorted(O.rglob('*')) if p.is_file() and str(p.relative_to(O)) not in ['INDEX.json','HANDOFF.json','PUBLICATION.json','LOCAL_PINS.json']]
index=write('INDEX.json',{'schema':'p196-third79-inert-control-index-v1','files':files,'count':len(files),'input_raw_identities_are_readonly_external_references':True})
handoff=write('HANDOFF.json',{'schema':'p196-third79-inert-control-handoff-v1','status':'INERT_READY_FOR_PARENT_INDEPENDENT_REVIEW_NOT_INVOKED','manifest':manifest,'index':index,'source':sourcepin,'boundary':pin(O/'BOUNDARY.json'),'worker':wp,'monitor':mp,'bindings':bp,'inverses':{'worker':wi,'monitor':mi,'bindings':bi},'comparison':comparison,'preflight':pf,'inputs':auth,'checks':len(checks),'input_count':14,'worker_regions':len(worker_ops),'monitor_regions':len(monitor_ops),'binding_fields':len(binding_ops),'limits':binding['limits'],'algorithm_limits':binding['algorithm_limits'],'ready':False,'local_root':str(O),'future_output':str(OUT),'required_next_step':'Parent full source/API and controls peer, real source/driver review binding and ready-only activation before any sole invocation. Frontier owns separate mocked recovery2 fixtures.','invocations':{'query':0,'worker':0,'monitor':0,'fixtures':0,'Lean':0}})
write('LOCAL_PINS.json',{'root':str(O),'files':files+[{'path':'INDEX.json',**index},{'path':'HANDOFF.json',**handoff}],'manifest':manifest,'index':index,'handoff':handoff,'worker':wp,'monitor':mp,'bindings':bp})
print(json.dumps({'checks':len(checks),'worker':wp,'monitor':mp,'bindings':bp,'manifest':manifest,'index':index,'handoff':handoff}))
