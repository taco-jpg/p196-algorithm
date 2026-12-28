from pathlib import Path
import hashlib,json

B=Path(__file__).resolve().parent
P=B/'packet'
OLD=Path('/workspace/scratch/uniform-original17-same-witness-high100-source-0001')
OLD_RUN=Path('/workspace/scratch/uniform-original17-high100-first-native-preparation-0001')
FIVE=Path('/workspace/scratch/audit-five-rows49-mod-normalization-retry-native-0001')
FACTOR=Path('/workspace/scratch/uniform-high100-literal-factoring-proposal-0001')

def pin(body):
    b=body.encode() if isinstance(body,str) else body
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}

def save(name,body):
    p=P/name;p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists() and p.read_text()!=body:raise ValueError('Conflicting existing packet file: '+name)
    p.write_text(body)

def savej(name,value):save(name,json.dumps(value,indent=2,ensure_ascii=False)+'\n')

auth=json.loads((B/'AUTHENTICATED_INPUT_BODIES.json').read_text())
desc=json.loads((FIVE/'CHECKED_PUBLICATION_COMPLETE.json').read_text())
raw=json.loads(auth['supplier']['raw_commit']['body'])
assert raw['sha']==desc['candidate']['commit']
assert raw['tree']['sha']==desc['candidate']['tree']
assert [x['sha'] for x in raw['parents']]==[desc['candidate']['parent']]
for key,path in [('source','source/SeventeenOneU26OneReturn40FiveRows49.lean'),('audit','source/SeventeenOneU26OneReturn40FiveRows49Audit.lean'),('receipt','LEAN_VERIFICATION.json'),('scope','CURRENT_CHECKED_SCOPE.json')]:
    assert auth['supplier'][key]['body']==(FIVE/'checked_packet'/path).read_text()
assert pin(auth['supplier']['source']['body'])==desc['source']
assert pin(auth['supplier']['audit']['body'])==desc['audit']
assert pin(auth['supplier']['readback']['body'])=={k:desc['readback_file'][k] for k in ['bytes','sha256','git_blob_sha1','mode']}
for key,name in [('receipt','FIVE_ROWS49_NATIVE_RECEIPT.json'),('scope','FIVE_ROWS49_CURRENT_CHECKED_SCOPE.json'),('readback','FIVE_ROWS49_CHECKED_READBACK.json'),('raw_commit','FIVE_ROWS49_RAW_COMMIT.json')]:
    save('reference/'+name,auth['supplier'][key]['body'])
save('reference/FIVE_ROWS49_CHECKED_PUBLICATION.json',(FIVE/'CHECKED_PUBLICATION_COMPLETE.json').read_text())
save('reference/FIVE_ROWS49_PUBLICATION_SCOPE.json',(FIVE/'checked_packet/source_candidate/SOURCE_SCOPE.json').read_text())
save('reference/FIVE_ROWS49_CURRENT_SOURCE_DELTA.json',(FIVE/'checked_packet/source_candidate/SOURCE_DELTA.json').read_text())
save('reference/HIGH100_SOURCE_PUBLICATION.json',(OLD/'PUBLICATION_COMPLETE.json').read_text())
save('reference/HIGH100_SOURCE_READBACK.json',(OLD/'readback/SOURCE_READBACK.json').read_text())
save('reference/HIGH100_GENUINE_SOURCE_REVIEW.json',(OLD_RUN/'CURRENT_GENUINE_REVIEW.json').read_text())
save('reference/HIGH100_FIRST_NATIVE_RECEIPT.json',(OLD_RUN/'LEAN_VERIFICATION.json').read_text())
closed=json.loads((Path('/workspace/scratch/uniform-high100-audit-only-continuation-0001')/'FIRST_ATTEMPT_AUTHENTICATED_BODIES.json').read_text())
assert (OLD_RUN/'LEAN_VERIFICATION.json').read_text()==closed['files']['LEAN_VERIFICATION.json']
save('reference/HIGH100_ROOT_CLOSED_REVIEW.json',closed['files']['ROOT_CLOSED_REVIEW.json'])
save('reference/HIGH100_FIRST_ATTEMPT_PUBLICATION.json',(Path('/workspace/scratch/uniform-high100-audit-only-continuation-0001')/'FIRST_ATTEMPT_PUBLICATION_BINDINGS.json').read_text())
save('reference/PARENT_AUDIT_FACTORING_DELTA.json',(FACTOR/'packet/AUDIT_FACTORING_DELTA.json').read_text())
save('reference/PARENT_AUDIT_FACTORING_PUBLICATION.json',(FACTOR/'PUBLICATION_COMPLETE.json').read_text())
save('reference/PARENT_AUDIT_FACTORING_READBACK.json',(FACTOR/'readback/SOURCE_READBACK.json').read_text())
save('reference/HIGH100_INPUT_BINDINGS.json',(OLD_RUN/'INPUT_BINDINGS.json').read_text())
save('reference/FIVE_ROWS49_INPUT_BINDINGS.json',(FIVE/'INPUT_BINDINGS.json').read_text())
save('reference/PARENT_PREDECESSOR_SOURCE.lean.txt',(OLD/'packet/reference/PARENT_SOURCE.lean.txt').read_text())

parent_inputs=json.loads((OLD_RUN/'INPUT_BINDINGS.json').read_text())
five_inputs=json.loads((FIVE/'INPUT_BINDINGS.json').read_text())
parent_receipt=json.loads(closed['files']['LEAN_VERIFICATION.json'])
rows={};overlap=[];conflicts=[]
def insert(row,origin):
    name=row['module'];binding=row['binding'];path=row['path']
    if name in rows:
        if rows[name]['binding']!=binding:conflicts.append({'module':name,'left':rows[name]['binding'],'right':binding})
        overlap.append(name);rows[name]['origins'].append(origin)
    else:rows[name]={'module':name,'path':path,'binding':binding,'origins':[origin]}
for row in parent_inputs['objects']:insert(row,'High100 first-attempt exact input map')
insert({'module':parent_inputs['module'],'path':str(OLD_RUN/'objects'/(parent_inputs['module'].replace('.','/')+'.olean')),'binding':parent_receipt['generated_objects'][parent_inputs['module']]},'High100 compile/replay passed; original literal audit timed out; no full parent acceptance inferred')
for row in five_inputs['objects']:insert(row,'FiveRows49 checked input map')
insert({'module':desc['object']['module'],'path':desc['object']['path'],
    'binding':{k:desc['object'][k] for k in ['bytes','sha256','git_blob_sha1','mode']}},
    'FiveRows49 exact closed three-stage object d836e22d')
assert not conflicts,conflicts
assert len(parent_inputs['objects'])==235 and len(five_inputs['objects'])==94
savej('EXACT_OBJECT_DEPENDENCY_UNION.json',{'schema':1,'status':'SOURCE_ONLY_DECLARED_DEPENDENCY_UNION','objects':[rows[k] for k in sorted(rows)],'parent_inputs':235,'supplier_inputs':94,'overlap_rows':len(overlap),'overlapping_modules':sorted(set(overlap)),'conflicts':conflicts,'object_count':len(rows),'parent_result_status':'COMPILE_AND_OFFICIAL_REPLAY_PASS_LITERAL_AUDIT_PENDING_AT_INTAKE','supplier_result_status':'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','binary_materialization_performed':False,'new_source_compiled':False,'global_pool_admission':False,'new_resource_allowance':False})

claims=json.loads(Path('/workspace/scratch/root468-current-claims165.json').read_text())
claim=next(x['task'] for x in claims if x['task']['taskId']=='p196-f86-original17-two-checked-exit-successors-attachment')
assert claim['agentNumber']==468 and claim['fence']==4 and claim['owner']=='bowen'
savej('ACTUAL_SOURCE_CLAIM.json',{'schema':1,'task':claim,'frozen_source':'/workspace/scratch/root468-current-claims165.json','status_scope':'Frozen issuance/renewal snapshot; live lease management remains Root-owned. This source-only continuation is explicitly delegated in the same lane.','new_native_permission':False})
savej('DUPLICATION_CHECK.json',{'schema':1,'scope':'Bounded current default-branch code search, retained local source names, Root claim snapshot and peer lane confirmation; no global absence claim.','repository':'taco-jpg/p196-algorithm','queries':auth['searches'],'local_matching_original17_wrapper_paths':[],'local_supplier_paths_present':True,'peer_confirmation':auth['peer_overlap_confirmation'],'claimed_task':claim['taskId'],'claim_fence':4,'source_owner':'Root468 / bowen; delegated uniform_gluing source assembly','overlap_identified':False})
savej('CURRENT_SOURCE_AUTHORITY.json',{'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','parent':{'source_commit':'8b56448b42b6eeef71ac52a61311c21d59e08fdc','source_root':'research/checkpoints/f86-original-seventeen-same-witness-six-high100-source','source_readback':'2da6000f189aa3821f8d6cfd4e59afd0a1d97820','genuine_source_review':'5c642f9f7e1ad2d9ee4ab77243bae723fbda249f','genuine_source_readback':'ed698a0dae53523327a59f57ed3b1e7fd5ef5bfe','first_native_evidence':'664b0e85c030da3ab7753b12b7e76967f3d847e4','closed_session':62968,'compile':'PASS','official_replay':'PASS','original_literal_audit':'TIMEOUT','full_native_acceptance':False,'object':parent_receipt['generated_objects'][parent_inputs['module']]},'parent_literal_audit':{'factoring_proposal':'5d6f67619c485bb8d7b81d54f7937c8b09c8f3d3','readback':'08fa2142e67b5cdbe3b346aa6ef40aa8f10c485b','exact_reverse_to_original':True,'current_native_result_not_inferred':True},'supplier':{'checked':desc['candidate'],'readback':desc['readback'],'current_source':desc['current_source'],'current_review':desc['current_source_review'],'source':desc['source'],'audit':desc['audit'],'object':desc['object'],'closed_session':desc['session'],'stages':desc['stages']},'original17_input_count':17,'premise_count':14,'outer_implications':5,'actual_supplier_arguments':50,'returned_supplier_guards':12,'new_public_premises':[],'same_a_p_V_W_hExisting':True,'supplier_authorship':'Audit; this new original17 wrapper is authored in uniform_gluing. Prior High100 wrapper and several transitive suppliers were authored/reviewed in uniform_gluing.','new_native_executions':0,'global_pool_admission':False,'P196':'UNDECIDED'})
savej('RESOURCE_AND_STATUS_BOUNDARY.json',{'schema':1,'source_only':True,'new_native_permission':False,'new_resource_allowance':False,'parent_shared_ceiling_seconds':'1200','parent_consumed_at_intake':'1105.710400911997596','parent_residual_at_intake':'94.289599088002404','budget_reset':False,'pending_one_audit_execution_owned_by':'Root','pending_execution_directory_not_modified':True,'mathematical_scope':'Retain the entire High100 result on the same witnesses, append the checked FiveRows49 necessary restriction under all original conclusion guards. No retained-row realizability or whole-branch closure claim.'})
for name in ['BUILD_EXECUTION_RECEIPT.json','BUILD_STDOUT.txt','BUILD_STDERR.txt']:
    save('history/'+name,(B/name).read_text())
save('COMPLETE_METADATA.py',Path(__file__).read_text())
savej('BOUNDED_SUPPLIER_READS.json',{'schema':1,'files':{k:{'url':v['url'],'binding':pin(v['body']),'whole_local_text_equal':True if k in ['source','audit','receipt','scope'] else None} for k,v in auth['supplier'].items()},'actual_commit_tree_parent_verified':True,'readback_identity_exact':True,'native_or_historical_checker_executed':False})
print(json.dumps({'packet_files':len([p for p in P.rglob('*') if p.is_file()]),'object_union':len(rows),'overlap_rows':len(overlap),'conflicts':conflicts,'native_executions':0}))
