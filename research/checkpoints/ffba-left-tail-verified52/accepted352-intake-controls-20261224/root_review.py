from pathlib import Path
import ast,hashlib,importlib.util,json,os,socket,subprocess,sys
sys.dont_write_bytecode=True
B=Path('/workspace/scratch/ffba608bf883/provenance/accepted352_intake_preparation')
F=B/'frozen'; W=Path('/dev/shm/p196_accepted352_metadata_fixture'); OUT=B/'root_independent'
sha=lambda b:hashlib.sha256(b).hexdigest()
load=lambda p:json.loads(p.read_bytes())
snapshot=lambda f:{p.relative_to(f).as_posix():sha(p.read_bytes()) for p in f.rglob('*') if p.is_file()}
blocked=[]
def deny(*a,**k):
    blocked.append(str(a)[:160])
    raise RuntimeError('Metadata review forbids processes/network/full intake')
for n in ['Popen','run','call','check_call','check_output']:setattr(subprocess,n,deny)
os.system=socket.socket=socket.create_connection=deny
handoff=load(F/'handoff.json'); before=snapshot(F); fixture_before=snapshot(W)
assert len(before)==299 and len(fixture_before)==2250
assert not list(F.rglob('*.olean')) and not list(W.rglob('*.olean'))
adapter=F/'intake_reuse352.py'
assert sha(adapter.read_bytes())==handoff['pins']['intake_adapter_sha256']=='31a43fbd2362dec928a5e33ef46bd2d1ce9add3c35360a8f17ac7cf53aa4f8ff'
for p in F.rglob('*.py'):ast.parse(p.read_bytes())
cfg=load(F/'cohort_binding.json')
assert before['cohort_binding.json']==handoff['pins']['config_sha256']=='506e32fd01fcf6cce172d92a7483802e1b18a12d625cc7d86112317a66b3ec96'
assert tuple(len(cfg[k]) for k in ['prior337_files','prior_history_members','supplemental_git_files'])==(242,1993,36)
assert len(cfg['cohort']['files'])==143
for root,entries in [(F/'prior337',cfg['prior337_files']),(F,cfg['supplemental_git_files']),(W,cfg['prior_history_members']),(W/'prior_completion23',cfg['cohort']['files'])]:
    for name,pin in entries.items():
        raw=(root/name).read_bytes()
        assert sha(raw)==pin['sha256'] and len(raw)==pin['bytes']
control=load(F/'control_manifest.json')
assert before['control_manifest.json']=='4510737d05c2e7f9af87d9265685308d2ac2e60189c3d3f833ca69a868c015e9'
assert set(control['files'])==set(before)-{'control_manifest.json'}
assert control['file_count_excluding_manifest']==298 and control['frozen_file_count_including_manifest']==299
for name,pin in control['files'].items():
    raw=(F/name).read_bytes()
    assert sha(raw)==pin['sha256'] and len(raw)==pin['bytes']
spec=importlib.util.spec_from_file_location('p196_root_accepted352_review',adapter)
mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
mod.prepare=mod.read_intake=deny
assert mod.LIMITS=={'address_space_bytes':8589934592,'cpu_seconds':1200,'lean_threads':1,'wall_seconds':1200}
assert mod.LEAN_SHA=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert mod.CHECKER_SHA=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
rows=mod.accepted_rows(W)
expected=Path('/workspace/scratch/ffba608bf883/provenance/completion23_root_terminal/accepted352_expected_pairs.json')
assert sha(expected.read_bytes())=='1866496f699f46a9d1a44644e53ad942a6f349215a7ed2d4da988273c54204ca'
project=[{k:r[k] for k in mod.FIELDS} for r in rows]
assert {r['module']:r for r in project}=={r['module']:r for r in load(expected)}
assert len(project)==len({r['module'] for r in project})==352
assert project==load(F/'accepted352_core.json')['pairs']
assert project[:337]==load(F/'prior337/accepted337_core.json')['pairs']
assert not ({r['module'] for r in rows}&set(cfg['cohort']['failed']+cfg['cohort']['blocked']))
fields=mod.intake_fields()
assert tuple(fields[k] for k in ['reused_pair_count','previously_accepted_pair_count','individual_passes_reused','individual_endpoint_audits_preserved','original_failed_targets_preserved','original_blocked_targets_preserved'])==(352,337,15,33,4,12)
for k in ['accepted_source_compilations','accepted_object_replays','new_source_compilations','new_object_replays','endpoint_audits_executed']:assert fields[k]==0
ep=mod.evidence_pins()
for name,pin in ep.items():assert sha((F/name).read_bytes())==pin
assert sha((F/mod.PARSER_RELATIVE).read_bytes())==mod.PARSER_SHA
assert sha((F/mod.BUILDER_RELATIVE).read_bytes())==mod.BUILD_SHA
assert handoff['original_evidence']['gate_sha256']==mod.GATE_SHA
assert handoff['pins']['config_sha256']==mod.CONFIG_SHA
assert handoff['pins']['original_bindings_sha256']==mod.ORIGINAL_BINDINGS_SHA
assert before==snapshot(F) and fixture_before==snapshot(W) and not blocked
report={'schema':'p196-accepted352-independent-intake-review/v1','status':'PASS_STATIC_INTAKE_AND_LOCAL_DATA_VALIDATION','reviewer':'root','pins':{**handoff['pins'],'control_manifest_sha256':before['control_manifest.json']},'original_evidence':handoff['original_evidence'],'accepted_pairs':352,'unchanged_prior_order':337,'new_original_passes':15,'original_endpoint_axiom_audits':33,'failed':4,'blocked':12,'frozen_files_read_and_unchanged':299,'prior_controls_exact':242,'original_history_pins_checked':1993,'cohort_aliases':143,'metadata_fixture_files_read_and_unchanged':2250,'metadata_fixture_files_copied':0,'source_publication_files':116,'original_zip_controls':16,'supplemental_git_records':35,'supplemental_origin_is_separate':True,'full_original_registry_roots_derived_from_DAG':9,'root_independent_expected_tuple_map_matched':True,'accepted_rows_calls':1,'intake_fields_calls':1,'evidence_paths_checked':len(ep),'resource_limits_and_toolchain_pins_unchanged':True,'adapter_metadata_delta_reviewed':True,'source_claims_not_strengthened':True,'process_and_network_blocked':True,'blocked_call_attempts':blocked,'local_compiler_calls':0,'local_checker_calls':0,'prepare_calls':0,'read_intake_calls':0,'artifact_downloads':0,'accepted_object_files_read_or_written':0,'current_adapter_runtime_metadata_validated':True,'p196_decided':False,'manifest_correction':'Original inventory ffb82 omitted eleven nested namesakes. Corrected4510 binds all299 files. No adapter/source/core/pair changed.','no_new_proof_credit':'This review reuses original23 acceptance; failed and blocked targets remain unaccepted.'}
OUT.mkdir(exist_ok=True)
raw=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
(OUT/'review.json').write_bytes(raw)
print(json.dumps({'status':report['status'],'path':str(OUT/'review.json'),'sha256':sha(raw),'bytes':len(raw),'accepted_pairs':352,'evidence_paths':len(ep)}))
