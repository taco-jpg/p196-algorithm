from pathlib import Path,PurePosixPath
import hashlib,json,zipfile
P=Path('/tmp/p196_accepted394_intake_preparation');S=P/'staging';F=P/'frozen';F.mkdir(exist_ok=True)
R=Path('/tmp/p196_completion26_terminal_51719063285');O=R/'extracted_metadata'
V=Path('/workspace/scratch/ffba608bf883/provenance')
H=lambda b:hashlib.sha256(b).hexdigest()
E=lambda x:(json.dumps(x,sort_keys=True,indent=2)+'\n').encode()
def put(path,raw):
 path.parent.mkdir(parents=True,exist_ok=True)
 if path.exists():
  assert path.read_bytes()==raw,str(path)
  return
 with path.open('xb') as f:f.write(raw)
def pin(raw):return {'bytes':len(raw),'sha256':H(raw)}
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
central=json.loads((R/'original_zip_members.json').read_bytes());M={r['path']:r for r in central['members']};assert len(M)==4850
identity=json.loads((R/'original_zip_custody.json').read_bytes())
assert identity['status']=='ORIGINAL_ZIP_SHA_SIZE_CRC_PASS' and identity['sha256']=='7a7ce9998893df61c511721ef9e531fbd815ccd9e0b836e7cdd63fcbb7ec7ba0'
A=zipfile.ZipFile(R/'P196_Completion26_Original_51719063285.zip')
def original(member):
 assert not member.endswith(('.olean','.ilean','.pyc')),'Object bytes are excluded from metadata generation'
 b=(O/member).read_bytes();q=M[member]
 assert len(b)==q['bytes'] and A.read(member)==b,member
 return b
prior={}
for p in sorted((O/'published_intake').rglob('*')):
 if p.is_file() and '__pycache__' not in p.parts and p.suffix!='.pyc':
  rel=p.relative_to(O/'published_intake').as_posix();b=original('published_intake/'+rel);put(F/'prior380'/rel,b);prior[rel]=pin(b)
assert len(prior)==449 and prior['intake_reuse380.py']['sha256']=='468469450d665c557e869afe54c48735b7eecca97a3c67f339421d0a8cd79490'
supp={};records=[];packet=json.loads((S/'supplemental31.json').read_bytes());repo_prefix='research/checkpoints/ffba-left-tail-verified52/'
assert packet['file_count']==len(packet['records'])==31 and packet['status']=='ALL31_EXACT_GIT_READBACKS_PRESERVED_ORIGINAL_ZIP_MEMBERSHIP_PENDING'
for rec in packet['records']:
 b=rec['text'].encode();assert ('exact' not in rec or rec['exact'] is True) and pin(b)=={'bytes':rec['bytes'],'sha256':rec['sha256']} and blob(b)==rec['git_blob_sha']
 assert rec['path'].startswith(repo_prefix);rel=rec['path'][len(repo_prefix):]
 put(F/'supplemental_git_evidence'/rel,b);supp['supplemental_git_evidence/'+rel]=pin(b)
 records.append({k:rec[k] for k in ['path','sha256','bytes','git_blob_sha','commit','evidence_origin']}|{'relative_path':rel,'byte_binding':'EXACT_IMMUTABLE_GIT_READBACK_SEPARATE_FROM_ORIGINAL_ZIP'})
origin={'schema':'p196-completion26-supplemental-git-activation-evidence/v1','status':'EXACT_GIT_EVIDENCE_SEPARATE_FROM_ORIGINAL_ARTIFACT',
 'original_artifact_id':17822782833,'original_artifact_sha256':identity['sha256'],'records_count':31,'records':records,'original_artifact_members_modified':False}
put(F/'supplemental_git_evidence/origin.json',E(origin));supp['supplemental_git_evidence/origin.json']=pin(E(origin))
gate_raw=original('new_target_gate/receipt.json');gate=json.loads(gate_raw);plan=json.loads(original('plan.json'));rows=plan['new_targets']
assert len(rows)==28 and gate['new_objects_checked']==14 and gate['endpoint_audits_checked']==24
def member(path):return PurePosixPath(path).relative_to(PurePosixPath(plan['work'])).as_posix()
new=[]
for row,rec in zip(rows,gate['targets']):
 assert row['module']==rec['module']
 if rec['status']!='PASSED':continue
 receipt_member=member(rec['builder_receipt']);receipt=original(receipt_member);assert H(receipt)==rec['builder_receipt_sha256'];built=json.loads(receipt)
 assert built['passed'] is True and built['source_sha256']==row['source_sha256']
 audit=rec['imported_endpoint_audit'];assert audit['exit_code']==0 and H(original(member(audit['log'])))==audit['log_sha256']
 new.append({**{k:row[k] for k in ['module','source_sha256','source_utf8_bytes','imports','endpoints']},'object_sha256':rec['object_sha256'],
  'receipt_member':receipt_member,'receipt_sha256':rec['builder_receipt_sha256'],'imported_audit_source_member':member(audit['command'][-1]),
  'imported_audit_log_member':member(audit['log']),'imported_audit_log_sha256':audit['log_sha256']})
assert len(new)==14 and sum(len(r['endpoints']) for r in new)==24
priorcore=json.loads((F/'prior380/accepted380_core.json').read_bytes());fields=['module','source_sha256','object_sha256','imports']
pairs=priorcore['pairs']+[{k:r[k] for k in fields} for r in new]
expected=json.loads((V/'completion26_root_terminal/accepted394_expected_pairs.json').read_bytes())
assert pairs==expected and len(pairs)==394
core={'schema':'p196-accepted394-source-object-core/v1','pairs':pairs,'original_artifact':17822782833,'original_artifact_sha256':identity['sha256'],
 'original_gate_receipt_sha256':H(gate_raw),'previous_accepted_count':380,'previous_core_sha256':prior['accepted380_core.json']['sha256'],
 'individual_passes':14,'individual_endpoint_audits':24,'whole_original_gate_passed':False}
core_raw=E(core);put(F/'accepted394_core.json',core_raw);put(S/'accepted394_core.json',core_raw)
bindings={'schema':'p196-completion26-original-byte-bindings/v1','status':'VERIFIED_ORIGINAL_INDIVIDUAL_PASSES_ONLY',
 'accepted380_core_sha256':prior['accepted380_core.json']['sha256'],'accepted394_core_sha256':H(core_raw),
 'artifact_id':17822782833,'artifact_bytes':275462570,'artifact_sha256':identity['sha256'],'run':51719063285,'job':159881058905,
 'source_commit':'497da5c5c78ecca84a68b4b003f41da006f919de','gate_sha256':H(gate_raw),'plan_sha256':H(original('plan.json')),
 'intake_sha256':H(original('intake.json')),'prepare_sha256':H(original('prepare_status.json')),
 'hosted_static_validation_sha256':H(original('static_review_validation.json')),'hosted_static_validation_log_sha256':H(original('static_review_validation.log')),
 'prior_accepted_pairs_verified':380,'accepted_new_modules':new,'failed_modules':gate['failed_modules'],'blocked_modules':gate['blocked_modules'],
 'original_controls_file_count':16,'published_source_file_count':154,'published_peer_review_files':31,'supplemental_peer_review_files':27,
 'supplemental_other_git_files':4,'native_intake_executed':False,'proof_invocations':0,'queries':0}
put(F/'completion26_original_bindings.json',E(bindings));put(S/'completion26_original_bindings.json',E(bindings))
files={}
def alias(name,mem):
 b=original(mem);assert name not in files;files[name]={'member':mem,**pin(b)}
for name,mem in {'plan.json':'plan.json','gate_receipt.json':'new_target_gate/receipt.json','intake.json':'intake.json',
 'accepted380.json':'accepted380.json','prepare_status.json':'prepare_status.json','reuse_prepare_status.json':'reuse_prepare_status.json',
 'target_manifest.json':'evidence/target_manifest.json','registry.json':'evidence/registry.json',
 'actual_hosted_static_validation.json':'static_review_validation.json','actual_hosted_static_validation.log':'static_review_validation.log',
 'original_trusted_build.py':'trusted_build.py'}.items():alias(name,mem)
control_alias={'completion26_runner.py':'original_controller.py','workflow.yml.txt':'original_workflow.yml','control_manifest.json':'original_control_manifest.json',
 'validate_static.py':'original_hosted_validator.py','source_interface_review.json':'source_interface_review.json','source_tree_binding.json':'source_tree_binding.json',
 'intake_independent_review.json':'intake_independent_review.json','baseline_completion13_runner.py':'original_baseline_controller.py',
 'static_validation.json':'original_client_static_validation.json'}
for p in sorted((O/'published_controls').rglob('*')):
 if p.is_file():
  rel=p.relative_to(O/'published_controls').as_posix();alias(control_alias.get(rel,'control_publication/'+rel),'published_controls/'+rel)
for p in sorted((O/'published_sources').rglob('*')):
 if p.is_file():
  rel=p.relative_to(O/'published_sources').as_posix();alias('source_publication/'+rel,'published_sources/'+rel)
history={}
for mem in sorted(M):
 if mem.split('/')[0].startswith('prior_'):history[mem]=pin(original(mem))
cohort={'label':'completion26','registry_key':'Completion26','new_modules':28,'new_endpoints':49,'passed':[r['module'] for r in gate['targets'] if r['status']=='PASSED'],
 'passed_endpoints':24,'failed':gate['failed_modules'],'blocked':gate['blocked_modules'],'files':files}
roots=sorted(set(r['module'] for r in rows)-{d for r in rows for d in r['imports']})
config={'schema':'p196-exact394-original-cohort-bindings/v1','artifact':{'id':17822782833,'bytes':275462570,'sha256':identity['sha256']},
 'run':51719063285,'job':159881058905,'source_commit':bindings['source_commit'],'core394_sha256':H(core_raw),
 'core380_sha256':prior['accepted380_core.json']['sha256'],'prior380_adapter_sha256':prior['intake_reuse380.py']['sha256'],
 'preserved_original_bindings_sha256':H(E(bindings)),'prior380_files':prior,'prior_history_members':history,'cohort':cohort,'supplemental_git_files':supp,
 'supplemental_origin':'supplemental_git_evidence/origin.json','supplemental_wrapper_review':'supplemental_git_evidence/completion26-peer-review-20261224/review.json',
 'new_registry_roots':roots}
assert len(files)==181 and len(roots)==9 and len(supp)==32
assert (len(cohort['passed']),len(cohort['failed']),len(cohort['blocked']))==(14,6,8)
put(F/'cohort_binding.json',E(config))
for p in sorted((V/'completion26_root_terminal').iterdir()):
 if p.is_file():put(F/'preservation/root_original_review'/p.name,p.read_bytes())
for p in sorted((V/'completion26_original_stdout').iterdir()):
 if p.is_file():put(F/'preservation/original_stdout'/p.name,p.read_bytes())
for name in ['original_zip_custody.json','original_zip_members.json','original_library_preservation_receipt.json','failure_aliases.json']:
 put(F/'preservation'/name,(R/name).read_bytes())
report={'status':'DATA_ONLY_METADATA_PREPARED','prior_files':len(prior),'supplemental_files':len(supp),'current_aliases':len(files),
 'prior_history':len(history),'registry_roots':roots,'config_sha256':H(E(config)),'core_sha256':H(core_raw),'bindings_sha256':H(E(bindings)),
 'metadata_source':'SOLE_EXACT_ORIGINAL26_ZIP_ALREADY_LIBRARY_SAVED_AND_ROOT_VALIDATED','original_artifact_redownloads':0,
 'individual_object_reads':0,'adapter_imports':0,'prepare_calls':0,'read_intake_calls':0,'proof_calls':0}
put(P/'metadata_preparation.json',E(report));A.close();print(json.dumps(report))
