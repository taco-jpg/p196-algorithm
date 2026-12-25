from pathlib import Path
import ast,hashlib,json
root=Path("/tmp/p196_transition_image_terminal_reader_51844881632_0001")
checks=[]
def ck(ok,label):
    checks.append({'label':label,'pass':bool(ok)})
    if not ok:raise ValueError(label)
def sha(b):return hashlib.sha256(b).hexdigest()
def read(name):return (root/name).read_bytes()
def obj(name):return json.loads(read(name))
raw=read('intake_original36_transition_image.py')
tree=ast.parse(raw)
parent=read('history/accepted_parent/intake_original36_strengthened_profile.py')
ptree=ast.parse(parent)
assign={n.targets[0].id:n.value for n in tree.body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
const={}
for key,node in assign.items():
    try:const[key]=ast.literal_eval(node)
    except (ValueError,TypeError):pass
expected={'SOURCE_COMMIT':'7d2f58296db48045c3cb6f9f1ebaadc78e0914f6','ORIGINAL_RUN':51844881632,'MANIFEST_SHA':'35056a343f2358ab0e5c1f2e584ff2048e19d2f6a2b8c6360b766cec84468bf4','DISPATCH_SHA':'12dacc50e25f6e84da5df330bf518a6a3bbdad03bbb05a82d28ce8f2fa76d56b','PREPARATION_SOURCE_COMMIT':'b442e540e72512834b27525570475f4d78a7ccde','CONSTRUCTION_PARENT_COMMIT':'7244811cf099a030c3f7601a1516a975420ec277','DRIVER_SHA':'87af8c54b3d01a93163f06fc537738c54eb62c2dc6bc85b8b23643b76a640ada','BINDING_SHA':'cf2a08644fef8fa275d2032b30cad348cb437c3458b7b3a6abf60a244d692377','IMAGE_BINDING_SHA':'bf778e3bd4f25621775d23216c970addcb12d0a97c07cbd4e20fafb85f157b34','IMAGE_READBACK_SHA':'313fa40c4b85172d982c5173e1ea9dbd31ba471f27ae1eaf6d07b4f2363d991d','OPERATIONS_CONTEXT_SHA':'fa6c7334c25aa0f63a88f9a565d2210efe75edf4f89b0cf5398eb0850baa53c3','OPERATIONS_CONTEXT_REVIEW_SHA':'056a8f8639d0f781de38060fa30ed14f96463120b0f544670181b2e17389abce','OLD_QUERY_SHA':'4fc8a20cfb16b3a7b3fc5d170b68ee5288c2ae4403d64d10841369fbc0aaf379'}
for key,value in expected.items():ck(const[key]==value,'exact current constant '+key)
for name,pin in const['READER_SHA'].items():
    body=read('reader_sources/'+name+'.py')
    ck(sha(body)==pin,'reader raw hash '+name)
    ast.parse(body)
ck(len(const['READER_SHA'])==17,'exact seventeen modules')
ck(sha(read('reader_sources/source_manifest.json'))==const['INDEPENDENT_MANIFEST_SHA'],'unchanged independent checker manifest')
ck(sha(read('dfa196_search/direct36_transition_image_binding.unbound.json'))==const['IMAGE_BINDING_SHA'],'exact full sidecar binding')
main=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='main')
import_assign=next(n for n in main.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='modules' for t in n.targets))
preceding=[n for n in main.body if n.end_lineno<import_assign.lineno]
ck(any(isinstance(n,ast.Expr) and isinstance(n.value,ast.Call) and isinstance(n.value.func,ast.Name) and n.value.func.id=='need' and 'IMAGE_BINDING_SHA' in ast.unparse(n) for n in preceding),'sidecar hash precedes reader imports')
manifest=obj('reference/manifest.json')
preparation=obj('reference/preparation_pass.json')
dispatch=obj('observation/dispatch.json')
review=obj('reference/source_review.json')
image=manifest['transition_image_gate_identity']
strengthened=manifest['strengthened_gate_identity']
env=dict(const,manifest=manifest,preparation=preparation,dispatch=dispatch,review=review,image=image,strengthened=strengthened,prepare_sha=manifest['prepare_source_sha256'])
for name,path in [('proof','incoming_profile_proof_readback.json'),('anchored','anchored_successor_proof_readback.json'),('reachable','reachable_cutoff_proof_readback.json'),('inactive','inactive_tail_proof_readback.json'),('profile','inactive_profile_proof_readback.json'),('reverse','reverse_profile_proof_readback.json')]:
    env[name]=obj('reference/'+path)
def ev(n,scope):
    if isinstance(n,ast.Constant):return n.value
    if isinstance(n,ast.Name):return scope[n.id]
    if isinstance(n,ast.Dict):return {ev(k,scope):ev(v,scope) for k,v in zip(n.keys,n.values)}
    if isinstance(n,ast.List):return [ev(x,scope) for x in n.elts]
    if isinstance(n,ast.Tuple):return tuple(ev(x,scope) for x in n.elts)
    if isinstance(n,ast.Subscript):return ev(n.value,scope)[ev(n.slice,scope)]
    if isinstance(n,ast.DictComp):
        ck(len(n.generators)==1 and not n.generators[0].ifs and isinstance(n.generators[0].target,ast.Name),'bounded metadata dict comprehension')
        g=n.generators[0];out={}
        for value in ev(g.iter,scope):
            nested=dict(scope);nested[g.target.id]=value;out[ev(n.key,nested)]=ev(n.value,nested)
        return out
    raise ValueError('Unexpected metadata expression: '+type(n).__name__)
checked=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='checked_packet')
for n in ast.walk(checked):
    if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=='fields':
        ck(isinstance(n.args[0],ast.Name),'named actual metadata object')
        target=n.args[0].id
        wanted=ev(n.args[1],env)
        actual=env[target]
        for key,value in wanted.items():ck(key in actual and actual[key]==value,'actual '+target+' field '+key)
for key,path in [('MANIFEST_SHA','reference/manifest.json'),('DISPATCH_SHA','observation/dispatch.json'),('OPERATIONS_CONTEXT_SHA','reference/operations_context.json'),('OPERATIONS_CONTEXT_REVIEW_SHA','reference/operations_context_review.json'),('IMAGE_READBACK_SHA','reference/image_binding/readback.json'),('DRIVER_SHA','reference/source/dfa196_search/run_actual196_direct36_transition_image.py')]:
    ck(sha(read(path))==const[key],'named raw metadata '+path)
copy=obj('reference/image_binding/readback.json')
ck(copy['identity']==image,'actual one-copy identity')
ck(obj('reference/image_binding/identity.json')==image,'actual identity file')
ck(preparation['transition_image_fixture_delta_N36']==image['observed_fixture_delta_N36'],'actual preparation fixture field shape')
ck(image['observed_fixture_delta_N36']==manifest['transition_image_original_fixture_delta_N36'],'manifest fixture shape')
old=obj('reference/predecessor_readback.json')
ck(old['query']['query_sha256']==const['OLD_QUERY_SHA'] and old['outcome']=='UNKNOWN','old completed native result is historical UNKNOWN')
ck(old['query']['total_clauses']+image['observed_fixture_delta_N36']['clauses']==25817775,'expected clause total from retained parent plus accepted finite delta')
ck(old['query']['total_variables']+image['observed_fixture_delta_N36']['new_variables']==639186,'expected variable total from retained parent plus accepted finite delta')
driver=read('reference/source/dfa196_search/run_actual196_direct36_transition_image.py')
driver_tree=ast.parse(driver)
source_nodes=[n for n in driver_tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='SOURCES' for t in n.targets)]
ck(len(source_nodes)==1,'exact driver SOURCES assignment')
sources=ast.literal_eval(source_nodes[0].value)
ck(len(sources)+9==55,'exact current source groups including checker plus eight proof identities')
ck(len(manifest['files'])==414 and len(preparation['source_sha256'])==414,'exact complete current source inventory')
for name in ('incoming_profile_gate','anchored_successor_gate','reachable_cutoff_gate','inactive_tail_gate','inactive_profile_gate','reverse_profile_gate','profile_strengthened_gate'):
    ck(name in obj('dfa196_search/direct36_transition_image_binding.unbound.json')['accepted_image_runtime_guard']['inherited_separate_gate_names'] if 'inherited_separate_gate_names' in obj('dfa196_search/direct36_transition_image_binding.unbound.json')['accepted_image_runtime_guard'] else name in image['inherited_separate_proof_groups'],'retained separate inherited group '+name)
record=read('reader_sources/direct36_transition_image_records.py').decode()
unknown=read('reader_sources/unknown_query36_transition_image.py').decode()
rt=ast.parse(record);ut=ast.parse(unknown)
def body(text,node):return '\n'.join(text.splitlines()[node.lineno-1:node.end_lineno])
ra=next(n for n in rt.body if isinstance(n,ast.FunctionDef) and n.name=='audit_history')
ua=next(n for n in ut.body if isinstance(n,ast.FunctionDef) and n.name=='audit_unknown_history')
expected_body=body(record,ra).replace('def audit_history(rd, cfg):','def audit_unknown_history(rd, cfg):')
for line in ["    proof = audit_native_proof(rd, cfg, query['query_sha256'])\n","    history['native_proof_sha256'] = proof['sha256']\n"]:
    ck(expected_body.count(line)==1,'one original completed-proof line '+line.strip())
    expected_body=expected_body.replace(line,'')
ck(expected_body==body(unknown,ua),'UNKNOWN exact current audit body except same two completed-proof lines')
comparison=obj('function_comparison.json')
ck(len(comparison['unchanged'])==14 and len(comparison['changed'])==7,'14 unchanged top-level function bodies')
for row in comparison['unchanged']:ck(row['parent']==row['current'],'byte-identical helper '+row['name'])
ck('modules["unknown_query36_transition_image"].audit_unknown_history' in raw.decode(),'UNKNOWN current checker routing')
ck('modules["direct36_transition_image_records"].checked_terminal' in raw.decode(),'completed terminal current checker routing')
ck('candidate_exact_checks_repeated_here' in raw.decode() and 'candidate_exported": False' in raw.decode(),'candidate boundary retained')
result={'schema':'p196-transition-image-terminal-reader-author-source-check-v1','status':'PASS_SOURCE_METADATA_ONLY','checks_passed':len(checks),'checks':checks,'main_sha256':sha(raw),'unknown_sha256':sha(read('reader_sources/unknown_query36_transition_image.py')),'reader_modules':17,'unchanged_parent_modules':13,'unchanged_main_functions':14,'main_operations':39,'main_replacements':66,'unknown_operations':5,'unknown_replacements':7,'actual_native_run':51844881632,'actual_artifact':None,'actual_terminal_outcome':None,'expected_complete_query_only':{'clauses':25817775,'variables':639186},'actual_native_query_sha256':None,'reader_calls':0,'module_imports':0,'original_log_reads':0,'artifact_downloads':0,'archive_scans':0,'query_scans':0,'proof_calls':0,'target_source_AST_only':True}
with (root/'author_source_checks.json').open('x') as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({k:result[k] for k in ('status','checks_passed','main_sha256','unknown_sha256','reader_modules','reader_calls','module_imports','archive_scans','query_scans','proof_calls')},sort_keys=True))

