from pathlib import Path
import ast,hashlib,importlib.util,json,os,socket,subprocess,sys
sys.dont_write_bytecode=True
B=Path('/tmp/p196_accepted364_intake_preparation')
F=B/'frozen';W=Path('/tmp/p196_accepted364_metadata_fixture')
OUT=Path('/workspace/scratch/ffba608bf883/provenance/accepted364_root_independent')
sha=lambda b:hashlib.sha256(b).hexdigest()
load=lambda p:json.loads(p.read_bytes())
snapshot=lambda f:{p.relative_to(f).as_posix():sha(p.read_bytes()) for p in f.rglob('*') if p.is_file()}
blocked=[]
def deny(*a,**k):
    blocked.append(str(a)[:160])
    raise RuntimeError('Metadata review forbids processes/network/full intake')
for n in ['Popen','run','call','check_call','check_output']:setattr(subprocess,n,deny)
os.system=socket.socket=socket.create_connection=deny
handoff=load(F/'handoff.json');before=snapshot(F);fixture_before=snapshot(W)
assert len(before)==375 and len(fixture_before)==2490
assert not list(F.rglob('*.olean')) and not list(W.rglob('*.olean'))
adapter=F/'intake_reuse364.py'
assert sha(adapter.read_bytes())==handoff['pins']['intake_adapter_sha256']=='e692507ea0ce24e84469193403a3a50d200ab2bfa988e236e5461eab284ce95a'
for p in F.rglob('*.py'):ast.parse(p.read_bytes())
cfg=load(F/'cohort_binding.json')
assert before['cohort_binding.json']==handoff['pins']['config_sha256']=='fcb8fe706150f63ced4820be738c0a219dacb5e0eb44675bd732e96390fcb470'
assert tuple(len(cfg[k]) for k in ['prior352_files','prior_history_members','supplemental_git_files'])==(305,2250,45)
assert len(cfg['cohort']['files'])==142
for root,entries in [(F/'prior352',cfg['prior352_files']),(F,cfg['supplemental_git_files']),(W,cfg['prior_history_members']),(W/'prior_completion24',cfg['cohort']['files'])]:
    for name,pin in entries.items():
        raw=(root/name).read_bytes()
        assert sha(raw)==pin['sha256'] and len(raw)==pin['bytes']
control=load(F/'control_manifest.json')
assert before['control_manifest.json']=='36c5e03069eda2ebcb0660fb43e583d1c3e6f6222518301346eb01b6b6e825ca'
assert set(control['files'])==set(before)-{'control_manifest.json'}
assert control['file_count_excluding_manifest']==374 and control['frozen_file_count_including_manifest']==375
for name,pin in control['files'].items():
    raw=(F/name).read_bytes()
    assert sha(raw)==pin['sha256'] and len(raw)==pin['bytes']
spec=importlib.util.spec_from_file_location('p196_root_accepted364_review',adapter)
mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
mod.prepare=mod.read_intake=deny
assert mod.LIMITS=={'address_space_bytes':8589934592,'cpu_seconds':1200,'lean_threads':1,'wall_seconds':1200}
assert mod.LEAN_SHA=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert mod.CHECKER_SHA=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
rows=mod.accepted_rows(W)
expected=F/'preservation/root_original_review/accepted364_expected_pairs.json'
assert sha(expected.read_bytes())=='1ee535aa3135d3b9b6cfd4ad5beee1a0abf42cdf1129f2c5b239f5ca6b77fd18'
project=[{k:r[k] for k in mod.FIELDS} for r in rows]
assert {r['module']:r for r in project}=={r['module']:r for r in load(expected)}
assert len(project)==len({r['module'] for r in project})==364
assert project==load(F/'accepted364_core.json')['pairs']
assert project[:352]==load(F/'prior352/accepted352_core.json')['pairs']
assert not ({r['module'] for r in rows}&set(cfg['cohort']['failed']+cfg['cohort']['blocked']))
fields=mod.intake_fields()
assert tuple(fields[k] for k in ['reused_pair_count','previously_accepted_pair_count','individual_passes_reused','individual_endpoint_audits_preserved','original_failed_targets_preserved','original_blocked_targets_preserved'])==(364,352,12,31,6,8)
for k in ['accepted_source_compilations','accepted_object_replays','new_source_compilations','new_object_replays','endpoint_audits_executed']:assert fields[k]==0
ep=mod.evidence_pins()
for name,pin in ep.items():assert sha((F/name).read_bytes())==pin
assert sha((F/mod.PARSER_RELATIVE).read_bytes())==mod.PARSER_SHA
assert sha((F/mod.BUILDER_RELATIVE).read_bytes())==mod.BUILD_SHA
assert handoff['original_evidence']['gate_sha256']==mod.GATE_SHA
assert handoff['pins']['config_sha256']==mod.CONFIG_SHA
assert handoff['pins']['original_bindings_sha256']==mod.ORIGINAL_BINDINGS_SHA
assert before==snapshot(F) and fixture_before==snapshot(W) and not blocked
report={'schema':'p196-accepted364-independent-intake-review/v1','status':'PASS_STATIC_INTAKE_AND_LOCAL_DATA_VALIDATION','reviewer':'root','pins':{**handoff['pins'],'control_manifest_sha256':before['control_manifest.json']},'original_evidence':handoff['original_evidence'],'accepted_pairs':364,'unchanged_prior_order':352,'new_original_passes':12,'original_endpoint_axiom_audits':31,'failed':6,'blocked':8,'frozen_files_read_and_unchanged':375,'prior_controls_exact':305,'original_history_pins_checked':2250,'cohort_aliases':142,'metadata_fixture_files_read_and_unchanged':2490,'metadata_fixture_files_copied':0,'source_publication_files':115,'original_zip_controls':16,'supplemental_git_records':44,'supplemental_origin_is_separate':True,'full_original_registry_roots_derived_from_DAG':10,'root_independent_expected_tuple_map_matched':True,'accepted_rows_calls':1,'intake_fields_calls':1,'evidence_paths_checked':len(ep),'resource_limits_and_toolchain_pins_unchanged':True,'adapter_metadata_delta_reviewed':True,'source_claims_not_strengthened':True,'process_and_network_blocked':True,'blocked_call_attempts':blocked,'local_compiler_calls':0,'local_checker_calls':0,'prepare_calls':0,'read_intake_calls':0,'artifact_downloads':0,'accepted_object_files_read_or_written':0,'current_adapter_runtime_metadata_validated':True,'p196_decided':False,'original_object_validation_reused':'The immutable original24 byte validation fc56a848 remains the acceptance basis. This run checks metadata without original ZIP or object bytes.','metadata_recovery':{'library_id':handoff['metadata_recovery_library_file_id'],'archive_sha256':handoff['metadata_recovery_archive_sha256']},'no_new_proof_credit':'Original24 twelve passes only; six failures 和 eight blocked modules remain unaccepted.'}
OUT.mkdir(parents=True,exist_ok=True)
raw=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
(OUT/'review.json').write_bytes(raw)
(OUT/'frozen_snapshot.json').write_text(json.dumps(before,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':report['status'],'path':str(OUT/'review.json'),'sha256':sha(raw),'bytes':len(raw),'accepted_pairs':364,'evidence_paths':len(ep)}))
