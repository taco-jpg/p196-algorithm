from pathlib import Path
import hashlib,json,re,zipfile
r=Path('evidence/hosted_v2_run_51672746052')
s=r/'snapshot'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p):return json.loads(Path(p).read_text())
A=read(s/'gate/hosted_full_gate_acceptance.json')
assert sha(s/'gate/hosted_full_gate_acceptance.json')=='d5b02b707c4f9793cbf4f69164f93b4cc7f281b8d99da6bd70a9d9e2615f9267'
assert A['status']=='FULL_GATE_PASS' and A['github_run_id']=='51672746052'
assert A['github_sha']=='dad91ef97b7d25f8e33ed56c49b45cba83eff277'
assert A['accepted_stage_count']==13 and A['accepted_audit_groups']==11
assert A['old_proofs_rebuilt']==A['old_proofs_replayed']==0
source=s/'new-module/P196/NeutralNineCap/EightBulkCompleteWidthContinuationV2.lean.txt'
obj=s/'new-module/P196/NeutralNineCap/EightBulkCompleteWidthContinuationV2.olean'
assert sha(source)==A['source_sha256']=='8626d8b0e7a87785c296d6db490a3744e2234644b5ba4a5e6853efe4d90b14e5'
assert sha(obj)==A['object_sha256']=='3573a339cc568f81de912a74345b4aa589ab30db3c18223859088a57c58c611a'
manifest=read(s/'artifact_manifest.json')
for x in manifest['files']:
 p=s/x['snapshot'];assert p.stat().st_size==x['bytes'] and sha(p)==x['sha256'],x['snapshot']
with zipfile.ZipFile(r/'verified_acceptance_carrier.zip') as z:
 names=z.namelist();assert len(names)==221 and len(set(names))==221
 for name in names:assert z.read(name)==(s/name).read_bytes(),name
assert sha(r/'verified_acceptance_carrier.zip')=='5b976148778194278ca99226bee44ceac9cc34016817b7704fb2bd1841d4da0c'
source_review=s/'gate/history/45183374aac4-root_cumulative_source_repair_review.json'
assert sha(source_review)=='45183374aac47239268a7cae13bdd4171681b057d7497d42df8ca2b85073d360'
review=read(source_review);assert review['repaired_source_sha256']==A['source_sha256']
assert review['statement_headers_unchanged']==31 and review['printed_endpoint_inventory_unchanged']==31
assert not re.search(r'\b(?:sorry|admit|sorryAx)\b|(?m:^\s*axiom\b)',source.read_text())
stages=['compile','replay']+[f'audit-group{i:02}' for i in range(11)]
assert set(A['receipts'])==set(stages)
allowed={'propext','Classical.choice','Quot.sound'}
imported={};pids=[];elapsed=0;records=[]
for i,stage in enumerate(stages):
 d=s/'gate/attempts'/stage/'attempt001'
 f=read(d/'final.json');c=read(d/'completion.json')
 obs=read(s/'gate/invocations'/f'attempt{i+1:03}'/f'observed-stage-{i:02}.json')
 assert sha(d/'final.json')==A['receipts'][stage]['sha256']
 assert c['stage_receipt']['sha256']==sha(d/'final.json')
 o=obs['stage_completions'][0]
 assert o['completion_receipt']['sha256']==sha(d/'completion.json')
 assert o['stage_receipt']['sha256']==sha(d/'final.json')
 assert f['status']==c['status']=='PASS' and f['returncode']==0
 assert f['execution_error'] is None and f['verification_errors']==[] and not f['timed_out']
 assert f['native_processes_started']==1 and f['stage']==c['stage']==stage
 assert f['source_before_sha256']==f['source_after_sha256']==A['source_sha256']
 assert f['object_sha256']==c['object_sha256']==A['object_sha256']
 if stage!='compile':assert f['object_before_sha256']==f['object_after_sha256']==A['object_sha256']
 assert f['completed_monotonic']<=c['validation_finished_monotonic']<=c['completed_monotonic']<=o['observed_monotonic']<=f['stage_deadline_monotonic']
 for key in ['inputs.before.json','inputs.after.json']:
  assert sha(d/key)==A['input_snapshot_sha256']
 assert sha(d/'native.log')==f['log_sha256']
 if stage!='replay':assert '-DwarningAsError=true' in f['command'] and '-j1' in f['command']
 else:assert f['command'][-1]==A['module'] and f['command'][0].endswith('/lean4checker')
 if stage.startswith('audit-'):
  txt=(d/'native.log').read_text()
  matches={}
  for m in re.finditer(r"'([^']+)' depends on axioms: \[([^]]*)\]|'([^']+)' does not depend on any axioms",txt):
   name=m[1] or m[3];matches[name]=[a.strip() for a in (m[2] or '').split(',') if a.strip()]
  assert matches==f['axioms'] and set(matches)==set(f['symbols'])
  assert all(set(v)<=allowed for v in matches.values())
  assert not set(imported)&set(matches);imported.update(matches)
 pids.append(f['child_pid']);elapsed+=f['elapsed_seconds']
 records.append({'stage':stage,'receipt_sha256':sha(d/'final.json'),'command':f['command'],'returncode':0})
assert len(set(pids))==13
assert set(imported)==set(A['endpoints']) and len(imported)==31
assert imported==read(r/'actual_receipt_intake.json')['imported_axioms']
report={'schema':'p196-root-v2-actual-binding-review-v1','status':'PASS_ACTUAL_SOURCE_OBJECT_RECEIPTS_AND31_IMPORTED_AXIOMS',
'reviewer':'researcher24/root','run_id':51672746052,'activation_commit':A['github_sha'],
'acceptance_sha256':sha(s/'gate/hosted_full_gate_acceptance.json'),'source_sha256':sha(source),
'object_sha256':sha(obj),'carrier_sha256':sha(r/'verified_acceptance_carrier.zip'),
'actual_protocol_intake_sha256':sha(r/'actual_receipt_intake.json'),
'exact_snapshot_leaves':221,'manifest_file_hashes_checked':len(manifest['files']),
'source_headers_bound_to_prior_review':31,'imported_endpoint_count':31,'actual_stages':13,
'actual_native_seconds':elapsed,'new_native_processes_during_review':0,'old_proof_rebuilds_or_replays':0,
'allowed_axioms':sorted(allowed),'actual_commands':records,
'type_binding':'Exact accepted source8626 retains31 already independently reviewed statements; actual imported groups print their axioms. No additional explicit-type compilation is claimed.',
'excluded_scopes':['successor6','physical2','forced3','third-coefficient3','global304*k exclusion','original196 verdict'],
'P196':'UNRESOLVED'}
out=r/'root_actual_binding_review.json';out.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':report['status'],'sha256':sha(out),'bytes':out.stat().st_size,'native_seconds':elapsed}))
