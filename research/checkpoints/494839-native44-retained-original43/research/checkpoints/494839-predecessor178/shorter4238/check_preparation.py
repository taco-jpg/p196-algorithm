"""Static preparation only: full byte identities, source intervals, controls, and fixed input pins.
Does not import the extractor or worker, evaluate a transition, run a query, or invoke Lean.
"""
import ast,hashlib,json,pathlib,re
R=pathlib.Path(__file__).resolve().parent;P=R.parent
def pin(raw):
 if isinstance(raw,str):raw=raw.encode()
 return {'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
def read(name):return (R/name).read_text()
def dump(name,value):(R/name).write_text(json.dumps(value,indent=2)+'\n')
checks=[]
def ck(name,condition,details=None):
 checks.append({'name':name,'pass':bool(condition),'details':details})
 if not condition:raise ValueError(name)
source=read('extract_shorter_providers.js');worker=read('extract_worker.js');monitor=read('run_once.py')
B=json.loads(read('EXTRACTION_BINDINGS.json'));A=json.loads(read('ACTIVATION.template.json'));inverse=json.loads(read('WHOLE_PREDECESSOR_INVERSE.json'))
old=(P/'extract_saved_earlier_negatives.js').read_text()
ck('source_pin',pin(source)==B['source']['pin'])
for name,expected in B['control_pins'].items():ck('control_pin.'+name,pin(read(name))==expected)
for x in B['inputs']:ck('input_pin.'+x['name'],pin(pathlib.Path(x['path']).read_bytes())==x['pin'])
ck('exact_fifteen_inputs',len(B['inputs'])==15 and len({x['name'] for x in B['inputs']})==15)
ck('inert_template',A['ready'] is False and A['independent_peer'] is None and A['bindings']==pin(read('EXTRACTION_BINDINGS.json')))
ck('no_activation_or_attempt',not (R/'ACTIVATION.json').exists() and not (R/'extraction_attempt01').exists())
ck('whole_predecessor_inverse',inverse['operation']['replace_complete_current_text']==source and inverse['operation']['with_exact_predecessor_text']==old and inverse['old_source']==pin(old) and inverse['current_source']==pin(source))
prefix=old[:old.index(' const levels=[1,2,3]')]
prefix=prefix.replace('function extractPreimage171EarlierClosure(I)','function extractSelected16ShorterClosure(I)').replace('const {flat,leftRows,oneBase,oneDelta,twoBase,twoDelta,thirdBase,sparse,priorMid,priorLast,priorMixed,priorThird}=I;','const {flat,leftRows,oneBase,oneDelta,twoBase,twoDelta,thirdBase,sparse,priorMid,priorLast,priorMixed,priorThird,priorEarlier,initialRequests,free65Requests}=I;').replace('// Saved-negative certificate extraction only. No feasibility or forced-history routine.','// Fixed-data shorter-provider closure preparation. No new feasibility decision or query replay.')
ck('complete_inherited_memo_and_prior_forest_region',source.startswith(prefix),{'old_region_pin':pin(old[:old.index(' const levels=[1,2,3]')]),'current_region_pin':pin(prefix)})
old_start=old.index(' const norm=');old_end=old.index(' function priorRef(',old_start)
new_start=source.index(' const norm=');new_end=source.index(' function unforcedOrigin(',new_start)
ck('whole_norm_low_linked_region_unchanged',old[old_start:old_end]==source[new_start:new_end])
for token in ['counts.new_one_states+counts.new_two_states+counts.new_three_states+forcedCounts.one_states+forcedCounts.two_states+forcedCounts.three_states','counts.reconstructed_carries+forcedCounts.reconstructed_carries']:
 ck('complete_aggregate_limit.'+token,token in source)
ck('both_generation_entry_guards',source.count('ck(totalStates()<limits.max_new_states,')==2 and source.count('ck(totalLinks()<limits.max_reconstructed_carries,')==2)
ck('both_inlet_loops',source.count('for(let eta=0;eta<2;eta++)')==2)
ck('unforced_negative_before_expansion',source.index('ck(origin!==null,"state absent')<source.index('const index=l.nodes.length;l.keys.set(key,index);l.nodes.push({old_index:i,extras:xs.slice(),row:',source.index('function add(')))
ck('forced_negative_before_expansion',source.index('ck(origin!==null,"forced state absent')<source.index('const index=l.nodes.length;l.keys.set(key,index);l.nodes.push({old_index:i,extras:xs.slice(),row:',source.index('function forced(')))
ck('same_required_bit_and_suffix','u.old_carry!==(code&1)' in source and 'forced(layer,t+1,e.target,u.next_extras,code>>1)' in source)
ck('explicit_absence_implications',source.count('SAVED_BASE_EDGE_ABSENT_FINITE_REJECTION_REQUIRED')==2)
ck('phase53_not_assumed_dead','ck(t<53,"no unproved dead phase53 endpoint")' in source)
ck('same_full_input_prefix','same(st.prefix,base.concat(st.extras))' in source)
ck('free65_saved_row_identity','same(r.complete_saved_row,row)' in source)
ck('omitted_initial_remains_separate','The 2740 omitted initial triples remain separate unclassified obligations' in source)
ck('no_late_inputs',not any(x['name'] in ['resume0','resume1','lateBase','oldLateLevels','selectedLateDelta'] for x in B['inputs']))
ck('no_feasibility_function',re.search(r'function\s+(?:future|search|solve|classify)\s*\(',source) is None)
ck('worker_pins_source_before_require',worker.index('exact(b.source.path,b.source.pin)')<worker.index('require(b.source.path)'))
ck('worker_pins_all_inputs','exact(r.path,r.pin)' in worker)
ck('worker_full_result_limit','if(raw.length>b.limits.result_bytes)' in worker)
ck('worker_preserves_failure','FAILURE.json' in worker and 'process.exitCode=1' in worker)
ast.parse(monitor);ck('python_AST_only',True)
ck('activation_guard_before_exclusive_latch',monitor.index("A['ready'] is True")<monitor.index('OUT.mkdir(exist_ok=False)'))
ck('control_pins_before_latch',monitor.index("for name,expected in B['control_pins'].items()")<monitor.index('OUT.mkdir(exist_ok=False)'))
ck('fixed_output_latch',str(R/'extraction_attempt01')==B['output_dir'] and "OUT=ROOT/'extraction_attempt01'" in monitor)
ck('resource_limits_exact',B['limits']=={'wall_seconds':60,'rss_bytes':2147483648,'node_old_space_mib':1536,'result_bytes':134217728,'max_new_states':250000,'max_reconstructed_carries':500000})
ck('post_exit_wall_signal_rss_qualified',all(x in monitor for x in ['WALL_LIMIT_OBSERVED_AFTER_EXIT','RSS_UNOBSERVABLE','signal_number is not None and kill is None']))
ck('failed_result_not_adopted',"ok=rc==0 and kill is None and 'RESULT_DATA.json' in artifacts and 'FAILURE.json' not in artifacts" in monitor)
ck('child_tree_bounded','start_new_session=True' in monitor and 'os.killpg(p.pid,signal.SIGKILL)' in monitor)
ck('readme_scope_consistent',B['scope']['distinct_projected_provider_keys']==4238 and sum(B['scope']['families'].values())==4238)
functions=re.findall(r'^ function (\w+)\(',source,re.M)
report={'schema':'p196-selected16-shorter-preparation-static-v1','status':'STATIC_PREPARATION_CHECKS_PASS_EXTRACTOR_NOT_INVOKED','checks':checks,'counts':{'checks':len(checks),'source_functions':len(functions),'input_files':15,'function_invocations':0,'query_calls':0,'Lean_invocations':0},'source_functions':functions,'full_sources':{n:{'pin':pin(read(n)),'text':read(n)} for n in ['extract_shorter_providers.js','extract_worker.js','run_once.py']},'historical_source':{'pin':pin(old),'text':old},'invocation_policy':'Only a subsequent exact independent peer and root release may create the fixed activation. No extraction has occurred.'}
dump('AUTHOR_STATIC_COMPARISON.json',report)
print(json.dumps({'checks':len(checks),'status':report['status'],'comparison':pin(read('AUTHOR_STATIC_COMPARISON.json'))}))
