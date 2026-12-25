"""Specialize the accepted remote intake transport; metadata preparation only."""
from pathlib import Path
import ast,hashlib,json,os
R=Path('/workspace/scratch/p196_d64b_recovery_20261223/remote_progress');O=R/'entry_frozen107_repair02';I=O/'intake';T=I/'templates/sharp85';P=I/'payload';C=I/'context_payload';S=O/'canonical_success'
IP='research/checkpoints/d64b-closing-prefix86-general85-extended-artifact-validation'
CP='research/checkpoints/d64b-closing-prefix86-general85-extended-gates'
BRANCH='research/d64b-closing-prefix86-general85-extended-intake'
def pin(b):
 if isinstance(b,str):b=b.encode()
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def read(p):return json.loads(p.read_text())
def enc(x):return json.dumps(x,indent=2,ensure_ascii=False)+'\n'
def save(p,b):
 if isinstance(b,str):b=b.encode()
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,str(p)
 else:
  with p.open('xb') as f:assert f.write(b)==len(b);f.flush();os.fsync(f.fileno())
contract=read(I/'input_contract.json');outcome=read(S/'canonical_outcome.json');m=read(P/CP/'manifest.json')
original={n:(T/n).read_text() for n in ['remote_intake.py','workflow.yml']};ledger={}
def rep(n,s,a,b,count=1):
 assert a!=b and s.count(a)==count,(n,a,s.count(a),count)
 ledger.setdefault(n,[]).append(dict(before=a,after=b,occurrences=count));return s.replace(a,b)
def inverse(n,s):
 for x in reversed(ledger[n]):
  assert s.count(x['after'])==x['occurrences'],(n,x['after'],s.count(x['after']))
  s=s.replace(x['after'],x['before'])
 assert s==original[n]
t=original['remote_intake.py'];n='remote_intake.py'
edits=[
 ('Prefix86 Sharp+85','Frozen107 repair02',1),
 ('d64b-closing-prefix86-sharp-prefix85','d64b-closing-prefix86-general85-extended',4),
 ('p196-prefix86-sharp85','p196-frozen107-repair02',3),
 ('4b779566c5a046b3fef404575b0ef4d80cf79dd1',contract['canonical_source'],1),
 ('ea2fab45f76bd949a56c58ff38fb219b7aff561c',contract['canonical_tree'],1),
 ('51792902000',str(contract['canonical_run']),1),('160118175158',str(contract['canonical_job']),1),('17851681193',str(contract['canonical_artifact']),1),
 ('10121166',str(contract['archive_bytes']),1),('f091767854003697bf3d3b01c7569263b10168694c97b6f153864bd1b4a3f7f9',contract['archive_sha256'],1),
 ('5a590c5ed9bddacb08b8cb02580a415441e8f91fe174ea73ba7c4cd9e44016db',outcome['report']['sha256'],1),
 ('f5464a52186ff6086a242e23dcbd5fed7902da15172af5ab3106d0be8b430852',outcome['receipt']['sha256'],1),
 ('d26839a5d13cd2195621e7b80a0a665c3d06fe8acffa23326b3f3f99624d124f',pin((I/'input_contract.json').read_bytes())['sha256'],1),
 ('ba799bc79e68c955dc71c9d188cff620faeb7431ef001e05ac580a20090e6401',contract['validator']['sha256'],1),
 ('05fe03bedf0f3949c24ec4aa4634d5f207fc32ed03f30574cc04030c07768fd8',contract['launcher']['sha256'],1),
 ('cd0d3eca4ebe1d5580e8bfa475219913aa058865bad7b236667a26e6e31d7ee0',contract['delivery']['sha256'],1),
 ('== (95, 93, 2, 2, 0, 8)','== (107, 95, 12, 5, 7, 16)',1),
 ("contract['expected_archive_member_count'] == 86","contract['expected_archive_member_count'] == 128",1),
 ("contract['expected_receipt_file_count'] == 70","contract['expected_receipt_file_count'] == 112",1),
 ("gate['fresh_official_replays'] == 2 and gate['accepted_unchanged_official_replays'] == 0","gate['fresh_official_replays'] == 5 and gate['accepted_unchanged_official_replays'] == 7",1),
 ("gate['endpoints_audited'] == 8 and gate['closure_source_byte_bindings_checked'] == 95","gate['endpoints_audited'] == 16 and gate['closure_source_byte_bindings_checked'] == 107",1),
 ("len(gate['accepted_unchanged_selected_modules']) == 0","len(gate['accepted_unchanged_selected_modules']) == 7",1)]
for a,b,c in edits:t=rep(n,t,a,b,c)
a=t.index('required = {\n');b=t.index('\nuncompressed_bytes = 0',a)
required={'preflight.json','verification.json','source_bound_receipt.json','verification_exit_code.txt','kernel-replay-ok.json','kernel-replay-before.json','control/manifest.json','control/source_closure.json'}
required.update('source/'+p for p in m['registry_fragments'])
for module in m['new_modules']:required.update(['lake_traces/'+module+'.trace','source/'+m['modules'][module]['path']])
assert len(required)==33
t=rep(n,t,t[a:b],'required = {\n'+''.join('    '+json.dumps(x)+',\n' for x in sorted(required))+'}')
inverse(n,t);ast.parse(t)
head=read(R/'dedup_and_closure_recovered_20261225/head1816_repair03/completed/final_context/final_controls_packet.json')
mapping=head['git_mapping_context_rebind']['record']['copied_block'];assert pin(mapping['content'])=={k:mapping[k] for k in ['bytes','sha256','git_blob']}
assert mapping['content'] in head['workflow']['content'] and mapping['content'] in head['git_mapping_context_rebind']['accepted_canonical_workflow']['content']
w=original['workflow.yml'];n='workflow.yml'
w=rep(n,w,'d64b-closing-prefix86-sharp-prefix85','d64b-closing-prefix86-general85-extended',6)
w=rep(n,w,'40666935a6ada9155ae819c69604c0fb3567a6c15f096f5cb7a058b5bc894e73',pin(t)['sha256'])
anchor='      - name: Run the reviewed exact-artifact Python intake once\n'
w=rep(n,w,anchor,mapping['content']+anchor)
inverse(n,w)
assert 'resource.setrlimit(resource.RLIMIT_AS, (512 * 1024**2, 512 * 1024**2))' in t and 'resource.setrlimit(resource.RLIMIT_CPU, (60, 60))' in t
assert 'timeout-minutes: 15' in w and 'fetch-depth: 2' in w and 'contents: read' in w and 'actions: read' in w
mapping_record=dict(schema='p196-frozen107-first-intake-git-mapping-step-v1',status='EXACT_ACCEPTED_CONTEXT_STEP_COPIED_UNEXECUTED',reason='The Head1816 lane observed Git packed-file address-space mapping failure and accepted this exact bounded mapping setup. Preserve the Frozen107 inherited 512 MiB transport limit while bounding Git mappings before that process starts.',copied_block=mapping,accepted_canonical_workflow={k:head['git_mapping_context_rebind']['accepted_canonical_workflow'][k] for k in ['path','bytes','sha256','git_blob']},accepted_head_intake_context=pin((R/'dedup_and_closure_recovered_20261225/head1816_repair03/completed/final_context/final_controls_packet.json').read_bytes()),accepted_head_intake_actual_peer=pin((R/'dedup_and_closure_recovered_20261225/head1816_repair03/completed/independent_actual_artifact_review.json').read_bytes()),validator_and_launcher_unchanged=True,resource_limits_unchanged=True)
save(I/'run_intake.py',t);save(I/'intake_workflow.yml',w);save(I/'context_transformations.json',enc(ledger));save(I/'git_mapping_context_binding.json',enc(mapping_record))
files={'.github/workflows/research-d64b-closing-prefix86-general85-extended-intake.yml':w,IP+'/run_intake.py':t}
for name in ['validate_artifact.py','run_validator_once.py','input_contract.json','delivery.json','canonical_report.json','canonical_receipt.json','source_controls_packet.json','source_preparation.json','source_transformations.json','prepare_source_controls.py','prepare_remote_context.py','context_transformations.json','git_mapping_context_binding.json']:
 files[IP+'/'+name]=(I/name).read_text()
files[IP+'/canonical_outcome.json']=(S/'canonical_outcome.json').read_text()
files[IP+'/canonical_final_controls_review.json']=(O/'activation/independent_final_controls_review.json').read_text()
files[IP+'/canonical_activation_receipt.json']=(O/'activation/activation_receipt.json').read_text()
files[IP+'/canonical_log_fetch_intent.json']=(S/'original_log_fetch_intent.json').read_text()
for name in ['validate_artifact.py','run_validation.py','remote_intake.py','workflow.yml','input_contract.json']:
 files[IP+'/templates/'+name+'.txt']=(T/name).read_text()
for name in ['gate','execution','peer','frozen','publication']:
 files[IP+'/template_acceptance/'+name+'.json']=(P/CP/'accepted_parent'/(name+'.json')).read_text()
files[IP+'/template_acceptance/final_context_peer.json']=(R/'recovered_host_git_objects/efc3ec5f752694e1ef971e706e600e39acbbe826.txt').read_text()
for path,body in files.items():save(C/path,body)
preparation=dict(schema='p196-frozen107-first-intake-remote-context-preparation-v1',status='INERT_PREPARED_NO_CANDIDATE_OR_REF',source_commit=contract['canonical_source'],source_tree=contract['canonical_tree'],branch=BRANCH,control_path=IP,transport=pin(t),workflow=pin(w),input_contract=pin((I/'input_contract.json').read_bytes()),validator=contract['validator'],launcher=contract['launcher'],context_transformations=pin(enc(ledger)),exact_inverse_edit_counts={k:len(v) for k,v in ledger.items()},git_mapping_context=pin(enc(mapping_record)),prepared_files={k:pin(v) for k,v in files.items()},new_file_count=len(files),all_inherited_files_unchanged=True,counts=outcome['counts'],expected_archive_members=128,expected_receipt_files=112,required_exact_emitted_artifact_members=sorted(required),original_archive_transfers=0,owner_validator_invocations=0,compiler_invocations=0,predicate_evaluations=0,original_queries=0,ref_mutations=0,final_remote_context_approved=False,P196_status='UNRESOLVED')
save(I/'remote_context_preparation.json',enc(preparation))
print(enc({k:v for k,v in preparation.items() if k not in ['prepared_files','required_exact_emitted_artifact_members']}))
