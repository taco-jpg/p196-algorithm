"""Prepare inert intake metadata; never execute the generated validator."""
from pathlib import Path
import ast,copy,hashlib,json,os
R=Path('/workspace/scratch/p196_d64b_recovery_20261223/remote_progress')
O=R/'entry_frozen107_repair02';I=O/'intake';P=I/'payload';S=O/'canonical_success';T=I/'templates/sharp85'
SOURCE='3eee301b33595e894c9ebb76736f4eae4fd0ded2';TREE='c02688b279914d63678d03a1e6fd4042b530592a'
PARENT='839e1e8b8e6553df235cbec4e5fd69c9c6cc24d6';BASE='4b779566c5a046b3fef404575b0ef4d80cf79dd1'
RUN,JOB,ARTIFACT=51815796411,160191058714,17860402983
CP='research/checkpoints/d64b-closing-prefix86-general85-extended-gates'
IP='research/checkpoints/d64b-closing-prefix86-general85-extended-artifact-validation'
WP='.github/workflows/research-d64b-closing-prefix86-phases7273.yml'
BRANCH='research/d64b-closing-prefix86-general85-extended-intake'
def pin(b):
 if isinstance(b,str):b=b.encode()
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def raw(p):return p.read_text()
def read(p):return json.loads(p.read_text())
def encode(x):return json.dumps(x,indent=2,ensure_ascii=False)+'\n'
def save(p,b):
 if isinstance(b,str):b=b.encode()
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,str(p)
 else:
  with p.open('xb') as f:assert f.write(b)==len(b);f.flush();os.fsync(f.fileno())
assert not any((I/x).exists() for x in ['original_artifact.zip','exact_artifact','local_validation_intent.json','validation_execution.json','validated_gate.json'])
m=read(P/CP/'manifest.json');report=read(S/'canonical_report.json');receipt=read(S/'source_bound_receipt.json');delivery=read(S/'delivery.json')
assert pin((P/CP/'manifest.json').read_bytes())['sha256']=='f2221d11425c58b5f2cd4accc4dd3fc9877f7aff74392deee363c05ab3fd7ffc'
assert m['base_commit']==BASE and m['expected_branch_parent']==PARENT
assert delivery['commit']['sha']==SOURCE and delivery['commit']['tree']['sha']==TREE
assert [x['sha'] for x in delivery['commit']['parents']]==[PARENT]
run=delivery['run'];job=next(x for x in delivery['jobs']['jobs'] if x['id']==JOB);artifact=next(x for x in delivery['artifacts']['artifacts'] if x['id']==ARTIFACT)
assert run['id']==RUN and run['head_sha']==SOURCE and run['run_attempt']==1 and run['status']=='completed' and run['conclusion']=='success'
assert job['run_id']==RUN and job['conclusion']=='success' and job['status']=='completed'
assert artifact['size_in_bytes']==10289291 and artifact['digest']=='sha256:9c48a7ed0b48673dd3b69ec77224ce59e4b1739cbdad6eb6b370be9b57a60e6f'
assert report['source_commit']==receipt['source_commit']==SOURCE and report['base']==receipt['base_commit']==BASE
assert receipt['verification_sha256']==pin((S/'canonical_report.json').read_bytes())['sha256']
assert report['status']=='passed' and report['mode']=='changed' and not report['errors']
assert receipt['status']=='VERIFIED_CHANGED_ONLY' and not receipt['errors']
assert len(m['modules'])==107 and len(m['baseline_modules'])==95 and len(m['new_modules'])==12 and len(m['required_fresh_modules'])==5
assert set(report['requested_build_modules'])==set(receipt['requested_build_modules'])==set(m['new_modules'])
replay=report['phases']['kernel_replay']
assert (replay['module_count'],replay['requested_replay_count'],replay['accepted_unchanged_count'],replay['incomplete_count'])==(12,5,7,0)
endpoints=[e for row in m['registry_fragments'].values() for e in row['entry']['endpoints']]
assert len(endpoints)==len(set(endpoints))==report['phases']['axioms']['endpoint_entries_checked']==16
assert len(m['required_final_endpoints'])==5
assert all(report['source_modules_sha256'][name]==row['sha256'] for name,row in m['modules'].items())
for row in m['modules'].values():assert pin((P/row['path']).read_bytes())=={k:row[k] for k in ['bytes','sha256','git_blob']}
assert 'With the provided path, there will be 128 files uploaded' in raw(S/'original_job.log')
original_controls={name:raw(T/name) for name in ['validate_artifact.py','run_validation.py','remote_intake.py','workflow.yml','input_contract.json']}
expected_templates={'validate_artifact.py':'ba799bc79e68c955dc71c9d188cff620faeb7431ef001e05ac580a20090e6401','run_validation.py':'05fe03bedf0f3949c24ec4aa4634d5f207fc32ed03f30574cc04030c07768fd8','remote_intake.py':'40666935a6ada9155ae819c69604c0fb3567a6c15f096f5cb7a058b5bc894e73','workflow.yml':'87e39c3b58b292e0ed4fb45e48b1dbdcef085439d8710b101a4769ed6585ffe6','input_contract.json':'d26839a5d13cd2195621e7b80a0a665c3d06fe8acffa23326b3f3f99624d124f'}
for name,b in original_controls.items():assert pin(b)['sha256']==expected_templates[name]
ledger={}
def replace(name,s,a,b,count=1):
 assert a!=b and s.count(a)==count,(name,a,s.count(a),count)
 ledger.setdefault(name,[]).append(dict(before=a,after=b,occurrences=count));return s.replace(a,b)
def line(s,prefix):
 rows=[x for x in s.splitlines() if x.startswith(prefix)];assert len(rows)==1,prefix;return rows[0]
def inverse(name,s):
 for x in reversed(ledger[name]):
  assert s.count(x['after'])==x['occurrences'],(name,x['after'],s.count(x['after']))
  s=s.replace(x['after'],x['before'])
 assert s==original_controls[name],name
v=original_controls['validate_artifact.py'];n='validate_artifact.py'
edits=[
 ('d64b-closing-prefix86-sharp-prefix85-gates','d64b-closing-prefix86-general85-extended-gates',2),
 ('8b5ac61dd8c41c7edc62de7895b68842ca9a430bbab07b3eb7cf2a9031a7ea26',pin((P/CP/'manifest.json').read_bytes())['sha256'],1),
 ('9ea0ef21fa11cf99e5a06822cdd07d44a4858cb4',BASE,1),
 ('f5d7dec0f398618a5cf0e5491c8e3fdd54ab0efe',PARENT,2),
 (line(v,'EXPECTED_ENDPOINTS='),'EXPECTED_ENDPOINTS='+json.dumps(endpoints,separators=(',',':')),1),
 (line(v,'EXPECTED_FINALS='),'EXPECTED_FINALS='+json.dumps(m['required_final_endpoints'],separators=(',',':')),1),
 ('a5c0e61884c74f4685b9ddc8d39300de9fa2ae017f0ace8458f2c1a4126ca99e',pin((P/WP).read_bytes())['sha256'],1),
 ('5a590c5ed9bddacb08b8cb02580a415441e8f91fe174ea73ba7c4cd9e44016db',pin((S/'canonical_report.json').read_bytes())['sha256'],1),
 ('f5464a52186ff6086a242e23dcbd5fed7902da15172af5ab3106d0be8b430852',pin((S/'source_bound_receipt.json').read_bytes())['sha256'],1),
 ("p['closure_modules']==len(m['modules'])==95 and p['existing_baseline_modules']==93","p['closure_modules']==len(m['modules'])==107 and p['existing_baseline_modules']==95",1),
 ("new=set(m['new_modules']);assert len(new)==2","new=set(m['new_modules']);assert len(new)==12",1),
 ("build['selected_module_count']==2","build['selected_module_count']==12",1),
 ("replay['module_count']==2","replay['module_count']==12",1),
 ("replay['accepted_unchanged_count']==0 and replay['requested_replay_count']==2","replay['accepted_unchanged_count']==7 and replay['requested_replay_count']==5",1),
 ("required_fresh=={'P196.N228ClosingPrefix86.Phase73Sharp','P196.N228ClosingPrefix85.Core'}","required_fresh=={"+','.join(repr(x) for x in m['required_fresh_modules'])+'}',1),
 ("fresh_modules==required_fresh and len(unchanged_modules)==0","fresh_modules==required_fresh and len(unchanged_modules)==7",1),
 ("len(endpoints)==r['phases']['axioms']['endpoint_entries_checked']==8","len(endpoints)==r['phases']['axioms']['endpoint_entries_checked']==16",1),
 ('[axioms] 8 endpoints checked','[axioms] 16 endpoints checked',1),
 ("'new_modules_built':2,'genuinely_new_math_modules':2,'shared_uncompiled_dependency_modules':0,'previously_checked_dependency_modules':0","'new_modules_built':12,'genuinely_new_math_modules':5,'shared_uncompiled_dependency_modules':0,'previously_checked_dependency_modules':7",1),
 ("'endpoints_audited':8","'endpoints_audited':16",1),
 ("'closure_source_byte_bindings_checked':95","'closure_source_byte_bindings_checked':107",1),
 ("'modules':2,'endpoints':8","'modules':12,'endpoints':16",1)]
old_scope=json.loads(original_controls['input_contract.json'])['scope']
edits.append((json.dumps(old_scope,separators=(',',':')),json.dumps(m['scope'],separators=(',',':')),1))
for a,b,c in edits:v=replace(n,v,a,b,c)
inverse(n,v);ast.parse(v);validator_pin=pin(v)
inputs={'original_artifact.zip':artifact['digest'].split(':',1)[1],'delivery.json':pin((S/'delivery.json').read_bytes())['sha256'],'payload/'+IP+'/validate_artifact.py':validator_pin['sha256'],'payload/'+CP+'/manifest.json':pin((P/CP/'manifest.json').read_bytes())['sha256'],'exact_artifact/verification.json':pin((S/'canonical_report.json').read_bytes())['sha256'],'exact_artifact/source_bound_receipt.json':pin((S/'source_bound_receipt.json').read_bytes())['sha256']}
l=original_controls['run_validation.py'];n='run_validation.py'
l=replace(n,l,'d64b-closing-prefix86-sharp-prefix85-artifact-validation','d64b-closing-prefix86-general85-extended-artifact-validation',2)
l=replace(n,l,line(l,'INPUTS = '),'INPUTS = '+json.dumps(inputs,separators=(',',':')))
for a,b,c in [('10121166',str(artifact['size_in_bytes']),1),('4b779566c5a046b3fef404575b0ef4d80cf79dd1',SOURCE,2),('51792902000',str(RUN),2),('160118175158',str(JOB),2),('17851681193',str(ARTIFACT),2)]:l=replace(n,l,a,b,c)
inverse(n,l);ast.parse(l)
payload={p.relative_to(P).as_posix():pin(p.read_bytes()) for p in P.rglob('*') if p.is_file()};assert len(payload)==189
ancillary=['catalog-check.log','catalog-write.log','catalog.patch','changed_diff.paths0','changed_diff.returncode','changed_diff.stderr','changed_untracked.paths0','changed_untracked.returncode','changed_untracked.stderr','generated-catalog.tar.gz','preflight.json','references-check.log','source_bound_receipt.json','verification.json','verification.log','verification_exit_code.txt']
receipt_names=[x['path'] for x in receipt['files']]
assert len(receipt_names)==len(set(receipt_names))==112 and not(set(receipt_names)&set(ancillary))
expected_names=sorted(receipt_names+ancillary);assert len(expected_names)==128
outcome=dict(schema='p196-frozen107-repair02-canonical-outcome-v1',status='CANONICAL_SUCCESS_FIRST_INTAKE_PENDING',source_commit=SOURCE,source_tree=TREE,immediate_parent=PARENT,canonical_base=BASE,run_id=RUN,job_id=JOB,artifact=artifact,report=pin((S/'canonical_report.json').read_bytes()),receipt=pin((S/'source_bound_receipt.json').read_bytes()),delivery=pin((S/'delivery.json').read_bytes()),full_original_job_log=pin((S/'original_job.log').read_bytes()),manifest=pin((P/CP/'manifest.json').read_bytes()),source_closure=pin((P/CP/'source_closure.json').read_bytes()),canonical_controls_review=pin((O/'activation/independent_final_controls_review.json').read_bytes()),counts=dict(closure=107,baseline=95,selected=12,fresh=5,reuse=7,audits=16,finals=5),required_fresh_modules=m['required_fresh_modules'],required_final_endpoints=m['required_final_endpoints'],all_audited_endpoints=endpoints,scope=m['scope'],expected_original_members=128,expected_receipt_files=112,archive_names_basis='112 exact receipt paths plus 16 unchanged workflow outputs; actual upload log states 128 files. Original archive is not yet transported or inventoried.',original_job_log_fetches=1,original_archive_transfers=0,owner_validator_invocations=0,compiler_reruns=0,original_queries=0,P196_status='UNRESOLVED')
contract=copy.deepcopy(json.loads(original_controls['input_contract.json']))
contract.update(schema='p196-frozen107-repair02-first-intake-input-contract-v1',canonical_source=SOURCE,canonical_tree=TREE,immediate_parent=PARENT,canonical_base=BASE,canonical_run=RUN,canonical_job=JOB,canonical_artifact=ARTIFACT,archive_bytes=artifact['size_in_bytes'],archive_sha256=artifact['digest'].split(':',1)[1],payload_files=payload,unchanged_tools_git_blobs=m['unchanged_tools_git_blobs'],unchanged_lean_inputs_git_blobs=m['unchanged_lean_inputs_git_blobs'],expected_closure_modules=107,expected_baseline_modules=95,expected_selected_modules=12,expected_fresh_replays=5,expected_unchanged_replays=7,expected_endpoint_audits=16,required_final_endpoints=m['required_final_endpoints'],required_fresh_modules=m['required_fresh_modules'],required_pre_replay_ledger=next(x for x in receipt['files'] if x['path']=='kernel-replay-before.json'),expected_archive_member_count=128,expected_archive_members=expected_names,expected_receipt_file_count=112,archive_member_count_basis=outcome['archive_names_basis'],expected_selected_modules_sorted=sorted(m['new_modules']),validator=validator_pin,launcher=pin(l),delivery=outcome['delivery'],input_pins=inputs,scope=m['scope'],canonical_controls_review=outcome['canonical_controls_review'])
save(I/'validate_artifact.py',v);save(I/'run_validator_once.py',l);save(I/'input_contract.json',encode(contract));save(S/'canonical_outcome.json',encode(outcome));save(I/'source_transformations.json',encode(ledger))
for name,rel in [('delivery.json','delivery.json'),('canonical_report.json','canonical_report.json'),('source_bound_receipt.json','canonical_receipt.json')]:save(I/rel,(S/name).read_bytes())
record=dict(schema='p196-frozen107-inert-intake-source-preparation-v1',status='PREPARED_UNEXECUTED',source_commit=SOURCE,validator=pin(v),launcher=pin(l),input_contract=pin(encode(contract)),canonical_outcome=pin(encode(outcome)),transformations=pin(encode(ledger)),template_controls={k:pin(v) for k,v in original_controls.items()},exact_inverse_edit_counts={k:len(v) for k,v in ledger.items()},source_materialization=pin((I/'physical_materialization_complete.json').read_bytes()),counts=outcome['counts'],original_archive_transfers=0,owner_validator_invocations=0,Lean_invocations=0,original_queries=0)
save(I/'source_preparation.json',encode(record))
print(encode(record))
