from pathlib import Path,PurePosixPath
import hashlib,json,zipfile
P=Path('/tmp/p196_accepted380_intake_preparation')
S=P/'staging';F=P/'frozen';F.mkdir(exist_ok=False)
R=Path('/tmp/p196_completion25_terminal_51714347724');O=R/'extracted_metadata'
V=Path('/workspace/scratch/ffba608bf883/provenance')
H=lambda b:hashlib.sha256(b).hexdigest()
E=lambda x:(json.dumps(x,sort_keys=True,indent=2)+'\n').encode()
def put(path,raw):
 path.parent.mkdir(parents=True,exist_ok=True)
 with path.open('xb') as f:f.write(raw)
def pin(raw):return {'bytes':len(raw),'sha256':H(raw)}
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
central=json.loads((R/'original_zip_members.json').read_bytes())
M={r['path']:r for r in central};assert len(M)==len(central)==4398
identity=json.loads((R/'original_artifact_identity.json').read_bytes())
assert identity['status']=='ORIGINAL_ZIP_HASH_SIZE_CRC_VERIFIED'
assert identity['artifact_sha256']=='a1ef4404d4350cc23a8ae9127fa9e5402cb465fed03f500c5ff3a2476bd0c08c'
A=zipfile.ZipFile(R/'P196_Completion25_Original_51714347724.zip')
def original(member):
 assert not member.endswith('.olean'),'Object bytes are excluded from metadata generation'
 b=(O/member).read_bytes();q=M[member]
 assert len(b)==q['bytes'] and A.read(member)==b,member
 return b
prior={}
for p in sorted((O/'published_intake').rglob('*')):
 if p.is_file() and '__pycache__' not in p.parts and p.suffix!='.pyc':
  rel=p.relative_to(O/'published_intake').as_posix();b=original('published_intake/'+rel)
  put(F/'prior364'/rel,b);prior[rel]=pin(b)
assert len(prior)==379
assert prior['intake_reuse364.py']['sha256']=='e692507ea0ce24e84469193403a3a50d200ab2bfa988e236e5461eab284ce95a'
# Supplemental Git evidence is distinct from the original artifact member set.
supp={};records=[]
publication=json.loads((V/'completion25_peer_publication_binding.json').read_bytes())
assert publication['commit']=='c612c125786da8cc391d888679a54b13c8feebcf'
assert publication['file_count']==len(publication['files'])==30
peer_prefix='research/checkpoints/ffba-left-tail-verified52/'
for rec in publication['files']:
 assert rec['exact'] is True and rec['path'].startswith(publication['prefix']+'/')
 local=V/'completion25_peer_review_857f2141'/rec['path'][len(publication['prefix'])+1:]
 b=local.read_bytes()
 assert pin(b)=={'bytes':rec['utf8_bytes'],'sha256':rec['sha256']} and blob(b)==rec['git_blob_sha']
 rel=rec['path'][len(peer_prefix):]
 put(F/'supplemental_git_evidence'/rel,b);supp['supplemental_git_evidence/'+rel]=pin(b)
 records.append({'path':rec['path'],'relative_path':rel,'commit':publication['commit'],
  'git_blob_sha':rec['git_blob_sha'],**pin(b),
  'byte_binding':'EXACT_LOCAL_BYTES_MATCH_ROOT_FRESH_IMMUTABLE_PUBLICATION_READBACK'})
fresh=json.loads((S/'supplemental_fresh_readbacks.json').read_bytes())
assert len(fresh)==4
for rec in fresh:
 rel=rec['relative_path'];b=(S/'supplemental_git_evidence'/rel).read_bytes()
 assert pin(b)=={'bytes':rec['bytes'],'sha256':rec['sha256']} and blob(b)==rec['git_blob_sha']
 put(F/'supplemental_git_evidence'/rel,b);supp['supplemental_git_evidence/'+rel]=pin(b)
 records.append({**rec,'byte_binding':'FRESH_EXACT_FILE_READBACK_AT_ACTIVATION_COMMIT'})
origin={'schema':'p196-completion25-supplemental-git-activation-evidence/v1',
 'status':'EXACT_GIT_EVIDENCE_SEPARATE_FROM_ORIGINAL_ARTIFACT',
 'original_artifact_id':17820976277,'original_artifact_sha256':identity['artifact_sha256'],
 'records_count':len(records),'records':records,'original_artifact_members_modified':False}
assert len(records)==34 and len({r['relative_path'] for r in records})==34
put(F/'supplemental_git_evidence/origin.json',E(origin));supp['supplemental_git_evidence/origin.json']=pin(E(origin))
core=(S/'accepted380_core.json').read_bytes()
assert H(core)=='3d39aef31df20505ba879c4b504e8d421c7d514a53d31cc36cb579a1e9ac797b'
put(F/'accepted380_core.json',core)
gate_raw=original('new_target_gate/receipt.json');gate=json.loads(gate_raw)
plan=json.loads(original('plan.json'));rows=plan['new_targets']
def member(path):return PurePosixPath(path).relative_to(PurePosixPath(plan['work'])).as_posix()
new=[]
for row,rec in zip(rows,gate['targets']):
 assert row['module']==rec['module']
 if rec['status']!='PASSED':continue
 receipt_member=member(rec['builder_receipt']);receipt=original(receipt_member)
 assert H(receipt)==rec['builder_receipt_sha256']
 built=json.loads(receipt)
 assert built['passed'] is True and built['source_sha256']==row['source_sha256']
 audit=rec['imported_endpoint_audit']
 assert audit['exit_code']==0 and H(original(member(audit['log'])))==audit['log_sha256']
 new.append({**{k:row[k] for k in ['module','source_sha256','source_utf8_bytes','imports','endpoints']},
  'object_sha256':rec['object_sha256'],'receipt_member':receipt_member,'receipt_sha256':rec['builder_receipt_sha256'],
  'imported_audit_source_member':member(audit['command'][-1]),'imported_audit_log_member':member(audit['log']),
  'imported_audit_log_sha256':audit['log_sha256']})
assert len(new)==16 and sum(len(r['endpoints']) for r in new)==33
expected=json.loads((V/'completion25_root_terminal/accepted380_expected_pairs.json').read_bytes())
assert json.loads(core)['pairs']==expected
bindings={'schema':'p196-completion25-original-byte-bindings/v1','status':'VERIFIED_ORIGINAL_INDIVIDUAL_PASSES_ONLY',
 'accepted364_core_sha256':prior['accepted364_core.json']['sha256'],'accepted380_core_sha256':H(core),
 'artifact_id':17820976277,'artifact_bytes':249564181,'artifact_sha256':identity['artifact_sha256'],
 'run':51714347724,'job':159865672109,'source_commit':'2a50f44ed2fc3669dc1e34027b0c5534081c85d0',
 'gate_sha256':H(gate_raw),'plan_sha256':H(original('plan.json')),'intake_sha256':H(original('intake.json')),
 'prepare_sha256':H(original('prepare_status.json')),
 'hosted_static_validation_sha256':H(original('static_review_validation.json')),
 'hosted_static_validation_log_sha256':H(original('static_review_validation.log')),
 'prior_accepted_pairs_verified':364,'accepted_new_modules':new,
 'failed_modules':gate['failed_modules'],'blocked_modules':gate['blocked_modules'],
 'original_controls_file_count':16,'published_source_file_count':219,'published_peer_review_files':34,
 'supplemental_peer_review_files':30,'supplemental_other_git_files':4,
 'native_intake_executed':False,'proof_invocations':0,'queries':0}
put(F/'completion25_original_bindings.json',E(bindings))
put(S/'completion25_original_bindings.json',E(bindings))
files={}
def alias(name,mem):
 b=original(mem);assert name not in files;files[name]={'member':mem,**pin(b)}
for name,mem in {'plan.json':'plan.json','gate_receipt.json':'new_target_gate/receipt.json','intake.json':'intake.json',
 'accepted364.json':'accepted364.json','prepare_status.json':'prepare_status.json','reuse_prepare_status.json':'reuse_prepare_status.json',
 'target_manifest.json':'evidence/target_manifest.json','registry.json':'evidence/registry.json',
 'actual_hosted_static_validation.json':'static_review_validation.json','actual_hosted_static_validation.log':'static_review_validation.log',
 'original_trusted_build.py':'trusted_build.py'}.items():alias(name,mem)
control_alias={'completion25_runner.py':'original_controller.py','workflow.yml.txt':'original_workflow.yml',
 'control_manifest.json':'original_control_manifest.json','validate_static.py':'original_hosted_validator.py',
 'source_interface_review.json':'source_interface_review.json','source_tree_binding.json':'source_tree_binding.json',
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
 if mem.split('/')[0].startswith('prior_'):
  history[mem]=pin(original(mem))
cohort={'label':'completion25','registry_key':'Completion25','new_modules':32,'new_endpoints':59,
 'passed':[r['module'] for r in gate['targets'] if r['status']=='PASSED'],'passed_endpoints':33,
 'failed':gate['failed_modules'],'blocked':gate['blocked_modules'],'files':files}
roots=sorted(set(r['module'] for r in rows)-{d for r in rows for d in r['imports']})
config={'schema':'p196-exact380-original-cohort-bindings/v1',
 'artifact':{'id':17820976277,'bytes':249564181,'sha256':identity['artifact_sha256']},
 'run':51714347724,'job':159865672109,'source_commit':bindings['source_commit'],
 'core380_sha256':H(core),'core364_sha256':prior['accepted364_core.json']['sha256'],
 'prior364_adapter_sha256':prior['intake_reuse364.py']['sha256'],'preserved_original_bindings_sha256':H(E(bindings)),
 'prior364_files':prior,'prior_history_members':history,'cohort':cohort,'supplemental_git_files':supp,
 'supplemental_origin':'supplemental_git_evidence/origin.json',
 'supplemental_wrapper_review':'supplemental_git_evidence/completion25-peer-review-20261224/review.json',
 'new_registry_roots':roots}
assert len(files)==246 and len(roots)==10 and len(supp)==35
assert (len(cohort['passed']),len(cohort['failed']),len(cohort['blocked']))==(16,6,10)
put(F/'cohort_binding.json',E(config))
for p in sorted((V/'completion25_root_terminal').iterdir()):
 if p.is_file():put(F/'preservation/root_original_review'/p.name,p.read_bytes())
put(F/'preservation/root_original_review/job159865672109.log',(V/'completion25_original_stdout/job159865672109.log').read_bytes())
for name in ['original_artifact_identity.json','original_zip_members.json','original_library_receipt.json']:
 put(F/'preservation'/name,(R/name).read_bytes())
put(F/'preservation/peer_publication_binding.json',(V/'completion25_peer_publication_binding.json').read_bytes())
report={'status':'DATA_ONLY_METADATA_PREPARED','prior_files':len(prior),'supplemental_files':len(supp),
 'current_aliases':len(files),'prior_history':len(history),'registry_roots':roots,
 'config_sha256':H(E(config)),'core_sha256':H(core),'bindings_sha256':H(E(bindings)),
 'metadata_source':'SOLE_EXACT_ORIGINAL25_ZIP_ALREADY_LIBRARY_SAVED_AND_ROOT_VALIDATED',
 'original_artifact_redownloads':0,'individual_object_reads':0,'adapter_imports':0,'prepare_calls':0,
 'read_intake_calls':0,'proof_calls':0}
put(P/'metadata_preparation.json',E(report))
A.close()
print(json.dumps(report))

