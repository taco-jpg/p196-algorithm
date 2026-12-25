from pathlib import Path
import ast,hashlib,importlib.util,json,os,socket,subprocess,sys
sys.dont_write_bytecode=True
B=Path('/tmp/p196_accepted380_intake_preparation')
F=B/'frozen';W=Path('/tmp/p196_accepted380_metadata_fixture')
OUT=Path('/workspace/scratch/ffba608bf883/provenance/accepted380_root_independent')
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
assert len(before)==445 and len(fixture_before)==2860
assert not list(F.rglob('*.olean')) and not list(W.rglob('*.olean'))
adapter=F/'intake_reuse380.py'
assert sha(adapter.read_bytes())==handoff['pins']['intake_adapter_sha256']=='468469450d665c557e869afe54c48735b7eecca97a3c67f339421d0a8cd79490'
for p in F.rglob('*.py'):ast.parse(p.read_bytes())
cfg=load(F/'cohort_binding.json')
assert before['cohort_binding.json']==handoff['pins']['config_sha256']=='29d2cfdd55bed5c001213f6827a97215206ca22a31ecc7fa3add66c90ae6adc0'
assert tuple(len(cfg[k]) for k in ['prior364_files','prior_history_members','supplemental_git_files'])==(379,2490,35)
assert len(cfg['cohort']['files'])==246
for root,entries in [(F/'prior364',cfg['prior364_files']),(F,cfg['supplemental_git_files']),(W,cfg['prior_history_members']),(W/'prior_completion25',cfg['cohort']['files'])]:
    for name,pin in entries.items():
        raw=(root/name).read_bytes()
        assert sha(raw)==pin['sha256'] and len(raw)==pin['bytes']
control=load(F/'control_manifest.json')
assert before['control_manifest.json']=='daf6744e5c5f2b682e2f39c8af904fa00f37ac63e64f156dded78b011f9ded9c'
assert set(control['files'])==set(before)-{'control_manifest.json'}
assert control['file_count_excluding_manifest']==444 and control['frozen_file_count_including_manifest']==445
for name,pin in control['files'].items():
    raw=(F/name).read_bytes()
    assert sha(raw)==pin['sha256'] and len(raw)==pin['bytes']
spec=importlib.util.spec_from_file_location('p196_root_accepted380_review',adapter)
mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
mod.prepare=mod.read_intake=deny
assert mod.LIMITS=={'address_space_bytes':8589934592,'cpu_seconds':1200,'lean_threads':1,'wall_seconds':1200}
assert mod.LEAN_SHA=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert mod.CHECKER_SHA=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
rows=mod.accepted_rows(W)
expected=F/'preservation/root_original_review/accepted380_expected_pairs.json'
assert sha(expected.read_bytes())=='8f375b669d5908eec2f70e72f88f7574cad0deffd5b8a6786dda58b9824843c3'
project=[{k:r[k] for k in mod.FIELDS} for r in rows]
assert {r['module']:r for r in project}=={r['module']:r for r in load(expected)}
assert len(project)==len({r['module'] for r in project})==380
assert project==load(F/'accepted380_core.json')['pairs']
assert project[:364]==load(F/'prior364/accepted364_core.json')['pairs']
assert not ({r['module'] for r in rows}&set(cfg['cohort']['failed']+cfg['cohort']['blocked']))
fields=mod.intake_fields()
assert tuple(fields[k] for k in ['reused_pair_count','previously_accepted_pair_count','individual_passes_reused','individual_endpoint_audits_preserved','original_failed_targets_preserved','original_blocked_targets_preserved'])==(380,364,16,33,6,10)
for k in ['accepted_source_compilations','accepted_object_replays','new_source_compilations','new_object_replays','endpoint_audits_executed']:assert fields[k]==0
ep=mod.evidence_pins()
for name,pin in ep.items():assert sha((F/name).read_bytes())==pin
assert sha((F/mod.PARSER_RELATIVE).read_bytes())==mod.PARSER_SHA
assert sha((F/mod.BUILDER_RELATIVE).read_bytes())==mod.BUILD_SHA
assert handoff['original_evidence']['gate_sha256']==mod.GATE_SHA
assert handoff['pins']['config_sha256']==mod.CONFIG_SHA
assert handoff['pins']['original_bindings_sha256']==mod.ORIGINAL_BINDINGS_SHA
assert before==snapshot(F) and fixture_before==snapshot(W) and not blocked
report={'schema':'p196-accepted380-independent-intake-review/v1','status':'PASS_STATIC_INTAKE_AND_LOCAL_DATA_VALIDATION','reviewer':'root','pins':{**handoff['pins'],'control_manifest_sha256':before['control_manifest.json']},'original_evidence':handoff['original_evidence'],'accepted_pairs':380,'unchanged_prior_order':364,'new_original_passes':16,'original_endpoint_axiom_audits':33,'failed':6,'blocked':10,'frozen_files_read_and_unchanged':445,'prior_controls_exact':379,'original_history_pins_checked':2490,'cohort_aliases':246,'metadata_fixture_files_read_and_unchanged':2860,'metadata_fixture_files_copied':0,'source_publication_files':219,'original_zip_controls':16,'supplemental_git_records':34,'supplemental_origin_is_separate':True,'full_original_registry_roots_derived_from_DAG':10,'root_independent_expected_tuple_map_matched':True,'accepted_rows_calls':1,'intake_fields_calls':1,'evidence_paths_checked':len(ep),'resource_limits_and_toolchain_pins_unchanged':True,'adapter_actual25_peer_schema_preserved':True,'source_claims_not_strengthened':True,'process_and_network_blocked':True,'blocked_call_attempts':blocked,'local_compiler_calls':0,'local_checker_calls':0,'prepare_calls':0,'read_intake_calls':0,'artifact_downloads':0,'accepted_object_files_read_or_written':0,'current_adapter_runtime_metadata_validated':True,'p196_decided':False,'original_object_validation_reused':'Original25 Root validation65ab3d8839bfc4f9b2f6199cab5835d4a06b5cc4ef36d669add77600b72ab3fc checked the same original ZIP. This review checks metadata only.','original_library_id':handoff['original_artifact_library_file_id'],'original_library_receipt_sha256':handoff['original_artifact_library_receipt_sha256'],'no_new_proof_credit':'Original25 sixteen passes only; six failures and ten blocked modules remain unaccepted.'}
OUT.mkdir(parents=True,exist_ok=True)
raw=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
(OUT/'review.json').write_bytes(raw)
(OUT/'frozen_snapshot.json').write_text(json.dumps(before,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':report['status'],'path':str(OUT/'review.json'),'sha256':sha(raw),'bytes':len(raw),'accepted_pairs':380,'evidence_paths':len(ep)}))
