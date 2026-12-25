from pathlib import Path
import json,hashlib
B=Path('/workspace/scratch/ffba608bf883/provenance');R=B/'completion23_terminal_51701830893';ORIGINAL=R/'increment/original_artifact';P=B/'accepted352_intake_preparation';F=P/'frozen';F.mkdir(exist_ok=True)
PRIOR=B/'accepted337_intake_preparation/publication242';H=lambda b:hashlib.sha256(b).hexdigest();E=lambda x:(json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,str(p)
 else:p.write_bytes(b)
def pin(p):
 b=p.read_bytes();return {'bytes':len(b),'sha256':H(b)}
prior={}
for p in sorted(PRIOR.rglob('*')):
 if p.is_file():
  rel=p.relative_to(PRIOR).as_posix();raw=p.read_bytes();assert (ORIGINAL/'published_intake'/rel).read_bytes()==raw;put(F/'prior337'/rel,raw);prior[rel]=pin(p)
assert len(prior)==242
supp={}
for p in sorted((R/'supplemental_git_evidence').rglob('*')):
 if p.is_file():
  rel='supplemental_git_evidence/'+p.relative_to(R/'supplemental_git_evidence').as_posix();put(F/rel,p.read_bytes());supp[rel]=pin(p)
put(F/'supplemental_git_evidence/origin.json',(R/'supplemental_activation_evidence.json').read_bytes());supp['supplemental_git_evidence/origin.json']=pin(F/'supplemental_git_evidence/origin.json');assert len(supp)==36
for name in ['accepted352_core.json','completion23_original_bindings.json']:put(F/name,(R/name).read_bytes())
files={}
def alias(name,member):files[name]={'member':member,**pin(ORIGINAL/member)}
for name,member in {'plan.json':'plan.json','gate_receipt.json':'new_target_gate/receipt.json','intake.json':'intake.json','accepted337.json':'accepted337.json','prepare_status.json':'prepare_status.json','reuse_prepare_status.json':'reuse_prepare_status.json','target_manifest.json':'evidence/target_manifest.json','registry.json':'evidence/registry.json','actual_hosted_static_validation.json':'static_review_validation.json','actual_hosted_static_validation.log':'static_review_validation.log','original_trusted_build.py':'trusted_build.py'}.items():alias(name,member)
control_alias={'completion23_runner.py':'original_controller.py','workflow.yml.txt':'original_workflow.yml','control_manifest.json':'original_control_manifest.json','validate_static.py':'original_hosted_validator.py','source_interface_review.json':'source_interface_review.json','source_tree_binding.json':'source_tree_binding.json','intake_independent_review.json':'intake_independent_review.json','baseline_completion13_runner.py':'original_baseline_controller.py','static_validation.json':'original_client_static_validation.json'}
for p in sorted((ORIGINAL/'published_controls').rglob('*')):
 if p.is_file():
  rel=p.relative_to(ORIGINAL/'published_controls').as_posix();alias(control_alias.get(rel,'control_publication/'+rel),'published_controls/'+rel)
for p in sorted((ORIGINAL/'published_sources').rglob('*')):
 if p.is_file():
  rel=p.relative_to(ORIGINAL/'published_sources').as_posix();alias('source_publication/'+rel,'published_sources/'+rel)
history={p.relative_to(ORIGINAL).as_posix():pin(p) for p in sorted(ORIGINAL.rglob('*')) if p.is_file() and p.relative_to(ORIGINAL).parts[0].startswith('prior_')}
gate=json.loads((ORIGINAL/'new_target_gate/receipt.json').read_bytes());rows=json.loads((ORIGINAL/'evidence/target_manifest.json').read_bytes())['targets']
cohort={'label':'completion23','registry_key':'Completion23','new_modules':31,'new_endpoints':72,'passed':[r['module'] for r in gate['targets'] if r['status']=='PASSED'],'passed_endpoints':33,'failed':gate['failed_modules'],'blocked':gate['blocked_modules'],'files':files}
roots=sorted(set(r['module'] for r in rows)-{d for r in rows for d in r['imports']})
config={'schema':'p196-exact352-original-cohort-bindings/v1','artifact':{'id':17814918344,'bytes':213179101,'sha256':'9d66dd444128f50c4b8097a3a3570630e28c0f97fe943d509fa73f4267d6dd57'},'run':51701830893,'job':159824839353,'source_commit':'791a06c7a41d482bba3deb0f59484bb0ecdf7e42','core352_sha256':H((F/'accepted352_core.json').read_bytes()),'core337_sha256':H((F/'prior337/accepted337_core.json').read_bytes()),'prior337_adapter_sha256':H((F/'prior337/intake_reuse337.py').read_bytes()),'preserved_original_bindings_sha256':H((F/'completion23_original_bindings.json').read_bytes()),'prior337_files':prior,'prior_history_members':history,'cohort':cohort,'supplemental_git_files':supp,'supplemental_origin':'supplemental_git_evidence/origin.json','supplemental_wrapper_review':'supplemental_git_evidence/peer_review/review.json','new_registry_roots':roots}
assert len(files)==143 and len(history)==1993 and len(roots)==9
put(F/'cohort_binding.json',E(config))
for name in ['root_review.json','validate_original.py','validate_original.log','root_receipt_checks.json','accepted352_expected_pairs.json']:put(F/'preservation'/name,(B/'completion23_root_terminal'/name).read_bytes())
put(F/'preservation/library_preservation_receipt.json',(R/'library_preservation_receipt.json').read_bytes())
put(P/'metadata_preparation.json',E({'status':'DATA_ONLY_METADATA_PREPARED','prior_files':len(prior),'supplemental_files':len(supp),'current_aliases':len(files),'prior_history':len(history),'registry_roots':roots,'config_sha256':H(E(config)),'core_sha256':config['core352_sha256'],'bindings_sha256':config['preserved_original_bindings_sha256'],'original_artifact_downloads':0,'adapter_imports':0,'prepare_calls':0,'read_intake_calls':0,'proof_calls':0}))
print((P/'metadata_preparation.json').read_text())
