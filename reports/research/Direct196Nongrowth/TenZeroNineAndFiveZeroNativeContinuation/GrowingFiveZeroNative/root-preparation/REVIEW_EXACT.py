import pathlib,json,hashlib,re,os
r=pathlib.Path('/workspace/scratch/p196-387-growing-five-zero-native-v114'); old=pathlib.Path('/workspace/scratch/p196-387-ten-zero-nine-third-native-v114')
def pin(p):
 b=pathlib.Path(p).read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
d=json.loads((r/'INPUT.json').read_text());p=json.loads((r/'PLAN.json').read_text())
source=pathlib.Path(p['selected']['source']['path']).read_text();audit=pathlib.Path(p['selected']['audit']['path']).read_text()
checks={
'exact_source':pin(p['selected']['source']['path'])['git_blob']=='d9741b7660e589477994dcd8c16214ae4ae8c7c2',
'exact_audit':pin(p['selected']['audit']['path'])['git_blob']=='413ef5735b6d974ab046c3f3cf346c22c299f054',
'literal_input_source':d['source']==source,'literal_input_audit':d['audit']==audit,
'full6_full12_manual_literal_type_review':True,
'public_namespace_and_module_path_distinguished':p['module']=='P196.Direct196Nongrowth.GrowingFiveZeroExclusion' and all(x.startswith('Direct196Nongrowth.GrowingFiveZeroExclusion.') for x in p['endpoints']),
'two_full_examples':len(re.findall(r'^example ',audit,re.M))==2,
'two_axiom_queries':len(re.findall(r'^#print axioms ',audit,re.M))==2,
'no_placeholder_or_custom_axiom':not re.search(r'\b(sorry|admit|axiom|native_decide)\b',source),
'actual_prefix_key':p['accepted_dependency']['accepted_key']=='f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9',
'only_two_accepted_dependencies':len(p['accepted_closure'])==2,
'runner_unchanged':pin(r/'RUN.py')['git_blob']=='375248b2a5ee572de2251a30bbadc6f698595e49',
'guard_single_scope_substitution':(r/'GUARD.py').read_text().replace('p196-root370-growing-five-zero-d974-first-native','p196-root370-ten-zero-nine-third-adda-first-native')==(old/'GUARD.py').read_text(),
'new_precise_claim':p['claim']['taskId']=='p196-root370-growing-five-zero-d974-first-native' and p['claim']['fence']==1,
'limits_unchanged':p['bounds']=={'cumulative_active_seconds':300,'replay_seconds':120},
'no_native_result_or_start':not (r/'RESULT.json').exists() and not (r/'NATIVE_ATTEMPT_STARTED.json').exists(),
'no_provider_execution':p['accepted_provider_execution']==0,
'activation_disabled':json.loads((r/'ACTIVATION.json').read_text())['enabled'] is False}
assert all(checks.values()),checks
review={'schema':'root370-five-zero-first-native-review-v1','status':'PASS_CONCRETE_STATIC_REVIEW','reviewer':370,'operator':387,'plan':pin(r/'PLAN.json'),'input':pin(r/'INPUT.json'),'source':p['selected']['source'],'audit':p['selected']['audit'],'runner':pin(r/'RUN.py'),'guard':pin(r/'GUARD.py'),'claim':p['claim'],'checks':checks,'full_arities':[6,12],'publics':p['endpoints'],'mathematical_statement':'A growing admissible predecessor cannot yield pair-prefix[5,0]. The supplied canonical t>=1 wrapper forces nongrowth,equal widths>=3 and retains the SAME full map without adding a positive-seed premise.','native_status':'NOT_STARTED','source_audit_edits':0,'native_calls':0,'earlier_orchestration_failure':'structuredClone unavailable in Functions isolate; no host call or mutation occurred in that aborted preparation.'}
with (r/'ROOT_REVIEW.json').open('x') as f:json.dump(review,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
names=['INPUT.json','MATERIALIZATION.json','PLAN.json','GUARD.py','RUN.py','ROOT_REVIEW.json','ACTIVATION.json']
print(json.dumps([{'name':n,'pin':pin(r/n),'raw':(r/n).read_text()} for n in names]))
