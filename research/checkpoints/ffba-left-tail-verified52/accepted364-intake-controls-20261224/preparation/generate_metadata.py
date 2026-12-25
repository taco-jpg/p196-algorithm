from pathlib import Path
import hashlib,json,shutil
P=Path('/tmp/p196_accepted364_intake_preparation')
R=Path('/tmp/p196_accepted364_recovery/library_increment')
O=R/'original_artifact';F=P/'frozen'
F.mkdir(parents=True,exist_ok=False)
H=lambda b:hashlib.sha256(b).hexdigest()
E=lambda x:(json.dumps(x,sort_keys=True,indent=2)+'\n').encode()
M={r['path']:r for r in json.loads((R/'original_artifact_member_manifest.json').read_bytes())}
assert len(M)==3845
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,str(p)
 else:
  with p.open('xb') as f:f.write(b)
def pin(p):
 b=p.read_bytes();return {'bytes':len(b),'sha256':H(b)}
def original(member):
 p=O/member;b=p.read_bytes();q=M[member]
 assert len(b)==q['bytes'] and H(b)==q['sha256'] and q['included'],member
 return b
prior={}
for p in sorted((O/'published_intake').rglob('*')):
 if p.is_file() and '__pycache__' not in p.parts and p.suffix!='.pyc':
  rel=p.relative_to(O/'published_intake').as_posix()
  b=original('published_intake/'+rel);put(F/'prior352'/rel,b)
  prior[rel]={'bytes':len(b),'sha256':H(b)}
assert len(prior)==305
assert prior['intake_reuse352.py']['sha256']=='31a43fbd2362dec928a5e33ef46bd2d1ce9add3c35360a8f17ac7cf53aa4f8ff'
supp={}
for p in sorted((R/'supplemental_git_evidence').rglob('*')):
 if p.is_file():
  rel='supplemental_git_evidence/'+p.relative_to(R/'supplemental_git_evidence').as_posix()
  put(F/rel,p.read_bytes());supp[rel]=pin(p)
origin=json.loads((R/'supplemental_activation_evidence.json').read_bytes())
assert origin['records_count']==len(origin['records'])==44
for rec in origin['records']:
 rel='supplemental_git_evidence/'+rec['relative_path']
 assert supp[rel]=={'bytes':rec['bytes'],'sha256':rec['sha256']}
 b=(F/rel).read_bytes()
 assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==rec['git_blob_sha']
put(F/'supplemental_git_evidence/origin.json',(R/'supplemental_activation_evidence.json').read_bytes())
supp['supplemental_git_evidence/origin.json']=pin(F/'supplemental_git_evidence/origin.json')
assert len(supp)==45
for name,want in [('accepted364_core.json','e852d5452b1002cb92bcddd8e928f8e00d9bc433452635dc7cbbf6965d474937'),('completion24_original_bindings.json','44bf5e6f40c12cf5decae8fea2531595481c97fcecc197eb29ff1154067010cb')]:
 b=(R/name).read_bytes();assert H(b)==want;put(F/name,b)
files={}
def alias(name,member):
 b=original(member);files[name]={'member':member,'bytes':len(b),'sha256':H(b)}
for name,member in {'plan.json':'plan.json','gate_receipt.json':'new_target_gate/receipt.json','intake.json':'intake.json','accepted352.json':'accepted352.json','prepare_status.json':'prepare_status.json','reuse_prepare_status.json':'reuse_prepare_status.json','target_manifest.json':'evidence/target_manifest.json','registry.json':'evidence/registry.json','actual_hosted_static_validation.json':'static_review_validation.json','actual_hosted_static_validation.log':'static_review_validation.log','original_trusted_build.py':'trusted_build.py'}.items():alias(name,member)
control_alias={'completion24_runner.py':'original_controller.py','workflow.yml.txt':'original_workflow.yml','control_manifest.json':'original_control_manifest.json','validate_static.py':'original_hosted_validator.py','source_interface_review.json':'source_interface_review.json','source_tree_binding.json':'source_tree_binding.json','intake_independent_review.json':'intake_independent_review.json','baseline_completion13_runner.py':'original_baseline_controller.py','static_validation.json':'original_client_static_validation.json'}
for p in sorted((O/'published_controls').rglob('*')):
 if p.is_file():
  rel=p.relative_to(O/'published_controls').as_posix();alias(control_alias.get(rel,'control_publication/'+rel),'published_controls/'+rel)
for p in sorted((O/'published_sources').rglob('*')):
 if p.is_file():
  rel=p.relative_to(O/'published_sources').as_posix();alias('source_publication/'+rel,'published_sources/'+rel)
history={}
for member,q in M.items():
 if member.split('/')[0].startswith('prior_'):
  assert not member.endswith('.olean'),member
  b=original(member);history[member]={'bytes':len(b),'sha256':H(b)}
gate=json.loads(original('new_target_gate/receipt.json'))
rows=json.loads(original('evidence/target_manifest.json'))['targets']
cohort={'label':'completion24','registry_key':'Completion24','new_modules':26,'new_endpoints':62,'passed':[r['module'] for r in gate['targets'] if r['status']=='PASSED'],'passed_endpoints':31,'failed':gate['failed_modules'],'blocked':gate['blocked_modules'],'files':files}
roots=sorted(set(r['module'] for r in rows)-{d for r in rows for d in r['imports']})
config={'schema':'p196-exact364-original-cohort-bindings/v1','artifact':{'id':17816883640,'bytes':226564757,'sha256':'0e6b2c34b8f79a74787ff4c40ad78f22ca24bf97c996dd12d80a900e548d08b4'},'run':51707429543,'job':159843161435,'source_commit':'987d91285f86538f853be878f3915c0be5fec802','core364_sha256':H((F/'accepted364_core.json').read_bytes()),'core352_sha256':H((F/'prior352/accepted352_core.json').read_bytes()),'prior352_adapter_sha256':H((F/'prior352/intake_reuse352.py').read_bytes()),'preserved_original_bindings_sha256':H((F/'completion24_original_bindings.json').read_bytes()),'prior352_files':prior,'prior_history_members':history,'cohort':cohort,'supplemental_git_files':supp,'supplemental_origin':'supplemental_git_evidence/origin.json','supplemental_wrapper_review':'supplemental_git_evidence/completion24-peer-review-20261224/review.json','new_registry_roots':roots}
assert len(files)==142 and len(history)==2250 and len(roots)==10
assert (len(cohort['passed']),len(cohort['failed']),len(cohort['blocked']))==(12,6,8)
put(F/'cohort_binding.json',E(config))
for p in sorted((R/'root_independent').iterdir()):
 if p.is_file():put(F/'preservation/root_original_review'/p.name,p.read_bytes())
put(F/'preservation/library_recovery.json',(R.parent/'recovery.json').read_bytes())
put(F/'preservation/original_artifact_member_manifest.json',(R/'original_artifact_member_manifest.json').read_bytes())
put(F/'preservation/accepted12_increment_manifest.json',(R/'manifest.json').read_bytes())
put(F/'preservation/accepted12_library_cloud_receipt.json',(P/'accepted12_library_cloud_receipt.json').read_bytes())
put(P/'metadata_preparation.json',E({'status':'DATA_ONLY_METADATA_PREPARED','prior_files':len(prior),'supplemental_files':len(supp),'current_aliases':len(files),'prior_history':len(history),'registry_roots':roots,'config_sha256':H(E(config)),'core_sha256':config['core364_sha256'],'bindings_sha256':config['preserved_original_bindings_sha256'],'metadata_source':'ONE_EXACT_ACCEPTED12_LIBRARY_RECOVERY_AFTER_TMP_LOSS','original_artifact_downloads':0,'individual_object_reads':0,'adapter_imports':0,'prepare_calls':0,'read_intake_calls':0,'proof_calls':0}))
print((P/'metadata_preparation.json').read_text())
