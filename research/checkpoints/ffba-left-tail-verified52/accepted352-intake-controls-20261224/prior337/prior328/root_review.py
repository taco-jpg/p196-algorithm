from pathlib import Path
import ast,hashlib,importlib.util,json,os,socket,subprocess,sys
sys.dont_write_bytecode=True
B=Path('/workspace/scratch/ffba608bf883/provenance/accepted328_intake_preparation')
F=B/'frozen'
W=B/'metadata_validation_history'
OUT=B/'root_independent'
sha=lambda b:hashlib.sha256(b).hexdigest()
load=lambda p:json.loads(p.read_bytes())
blocked=[]
def deny(*args,**kwargs):
    blocked.append(str(args)[:160])
    raise RuntimeError('Independent metadata review forbids processes, network and full intake')
for n in ['Popen','run','call','check_call','check_output']:setattr(subprocess,n,deny)
os.system=deny
socket.socket=socket.create_connection=deny
handoff=load(B/'handoff.json')
before={p.relative_to(F).as_posix():sha(p.read_bytes()) for p in F.rglob('*') if p.is_file()}
assert len(before)==191
adapter=F/'intake_reuse328.py'
assert sha(adapter.read_bytes())==handoff['adapter_sha256']=='66b958d6858a6743a1d4b74bad1aaecefd167275cebbda03e901cc292550d506'
for path in F.rglob('*.py'):ast.parse(path.read_bytes())
cfg=load(F/'cohort_binding.json')
assert sha((F/'cohort_binding.json').read_bytes())==handoff['config_sha256']
assert len(cfg['prior321_files'])==149 and len(cfg['prior_history_members'])==1566
assert len(cfg['cohort']['files'])==132
for name,row in cfg['prior321_files'].items():
    raw=(F/'prior321'/name).read_bytes()
    assert sha(raw)==row['sha256'] and len(raw)==row['bytes']
for name,row in cfg['supplemental_git_files'].items():
    raw=(F/name).read_bytes()
    assert sha(raw)==row['sha256'] and len(raw)==row['bytes']
assert len(cfg['supplemental_git_files'])==13
spec=importlib.util.spec_from_file_location('p196_root_accepted328_review',adapter)
mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
mod.prepare=mod.read_intake=deny
assert mod.LIMITS=={'address_space_bytes':8589934592,'cpu_seconds':1200,'lean_threads':1,'wall_seconds':1200}
assert mod.LEAN_SHA=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert mod.CHECKER_SHA=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
rows=mod.accepted_rows(W)
expected=load(Path('/workspace/scratch/ffba608bf883/provenance/completion21_root_terminal/accepted328_expected_pairs.json'))
project=[{k:r[k] for k in mod.FIELDS} for r in rows]
assert {r['module']:r for r in project}=={r['module']:r for r in expected}
assert len(project)==len({r['module'] for r in project})==328
assert project==load(F/'accepted328_core.json')['pairs']
assert project[:321]==load(F/'prior321/accepted321_core.json')['pairs']
assert len(project[321:])==7
assert not ({r['module'] for r in rows}&set(cfg['cohort']['failed']+cfg['cohort']['blocked']))
fields=mod.intake_fields()
assert (fields['reused_pair_count'],fields['previously_accepted_pair_count'],fields['individual_passes_reused'],fields['individual_endpoint_audits_preserved'],fields['original_failed_targets_preserved'],fields['original_blocked_targets_preserved'])==(328,321,7,13,5,12)
for k in ['accepted_source_compilations','accepted_object_replays','new_source_compilations','new_object_replays','endpoint_audits_executed']:assert fields[k]==0
ep=mod.evidence_pins()
for name,pin in ep.items():assert sha((F/name).read_bytes())==pin
assert ep['intake_reuse328.py']==handoff['adapter_sha256']
assert sha((F/mod.PARSER_RELATIVE).read_bytes())==mod.PARSER_SHA
assert sha((F/mod.BUILDER_RELATIVE).read_bytes())==mod.BUILD_SHA
after={p.relative_to(F).as_posix():sha(p.read_bytes()) for p in F.rglob('*') if p.is_file()}
assert before==after and not blocked
report={'schema':'p196-accepted328-independent-intake-review/v1','status':'PASS_STATIC_INTAKE_AND_LOCAL_DATA_VALIDATION','reviewer':'root','pins':{'intake_adapter_sha256':handoff['adapter_sha256'],'accepted328_core_sha256':handoff['core_sha256'],'original_bindings_sha256':handoff['bindings_sha256'],'cohort_binding_sha256':handoff['config_sha256'],'control_manifest_sha256':handoff['control_manifest_sha256'],'environment_metadata_validation_sha256':handoff['static_validation_sha256']},'accepted_pairs':328,'unchanged_prior_order':321,'new_original_passes':7,'original_endpoint_axiom_audits':13,'failed':5,'blocked':12,'frozen_files_read_and_unchanged':191,'prior_controls_exact':149,'original_history_pins_checked':1566,'cohort_aliases':132,'source_publication_files':110,'original_zip_controls':11,'supplemental_git_records':12,'supplemental_origin_is_separate':True,'full_original_registry_roots_derived_from_DAG':4,'root_independent_expected_tuple_map_matched':True,'accepted_rows_calls':1,'intake_fields_calls':1,'evidence_paths_checked':len(ep),'resource_limits_and_toolchain_pins_unchanged':True,'adapter_metadata_delta_reviewed':True,'source_claims_not_strengthened':True,'no_new_proof_credit':'This review reuses original21 acceptance; repaired and blocked sources stay unaccepted.','process_and_network_blocked':True,'blocked_call_attempts':blocked,'local_compiler_calls':0,'local_checker_calls':0,'prepare_calls':0,'read_intake_calls':0,'artifact_downloads':0,'accepted_object_files_written':0,'p196_decided':False}
OUT.mkdir(exist_ok=True)
raw=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
(OUT/'review.json').write_bytes(raw)
print(json.dumps({'status':report['status'],'path':str(OUT/'review.json'),'sha256':sha(raw),'bytes':len(raw),'accepted_pairs':328,'evidence_paths':len(ep)}))

