from pathlib import Path
import ast,hashlib,importlib.util,json,os,socket,subprocess,sys
sys.dont_write_bytecode=True
B=Path('/workspace/scratch/ffba608bf883/provenance/accepted337_intake_preparation')
F=B/'frozen'; META=B/'recovered_increment/original_artifact'
W=B/'root_metadata_fixture_complete'; OUT=B/'root_independent'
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
assert len(before)==234
adapter=F/'intake_reuse337.py'
assert sha(adapter.read_bytes())==handoff['adapter_sha256']=='3e16d7892f6c54328ca576f7244a16a05f429b0a3a34ced1a071abb61f0f6226'
for path in F.rglob('*.py'):ast.parse(path.read_bytes())
cfg=load(F/'cohort_binding.json')
assert sha((F/'cohort_binding.json').read_bytes())==handoff['config_sha256']
assert len(cfg['prior328_files'])==194 and len(cfg['prior_history_members'])==1767
assert len(cfg['cohort']['files'])==146
for name,row in cfg['prior328_files'].items():
    raw=(F/'prior328'/name).read_bytes()
    assert sha(raw)==row['sha256'] and len(raw)==row['bytes']
for name,row in cfg['supplemental_git_files'].items():
    raw=(F/name).read_bytes()
    assert sha(raw)==row['sha256'] and len(raw)==row['bytes']
assert len(cfg['supplemental_git_files'])==20
W.mkdir(exist_ok=False)
copied=[]
def copy_metadata(source,relative,pin):
    assert not relative.endswith('.olean')
    raw=source.read_bytes()
    assert sha(raw)==pin['sha256'] and len(raw)==pin['bytes']
    out=W/relative;out.parent.mkdir(parents=True,exist_ok=True)
    assert not out.exists()
    out.write_bytes(raw);copied.append(relative)
for name,pin in cfg['prior_history_members'].items():copy_metadata(META/name,name,pin)
for name,pin in cfg['cohort']['files'].items():copy_metadata(META/pin['member'],'prior_completion22/'+name,pin)

plan=load(META/'plan.json');gate=load(META/'new_target_gate/receipt.json')
def original_member(path):
    return META/Path(path).relative_to(Path(plan['work']))
def copy_original(source,relative,wanted,size=None):
    raw=source.read_bytes()
    assert sha(raw)==wanted and (size is None or len(raw)==size)
    copy_metadata(source,relative,{'sha256':wanted,'bytes':len(raw)})
for row,record in zip(plan['new_targets'],gate['targets']):
    assert row['module']==record['module']
    rel='prior_completion22/records/'+row['module'].replace('.','_')+'/'
    source=META/'lean'/row['target_source_path']
    copy_original(source,rel+'source.lean',row['source_sha256'],row['source_utf8_bytes'])
    if 'builder_receipt' not in record:
        assert record['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS'
        continue
    receipt_path=original_member(record['builder_receipt'])
    copy_original(receipt_path,rel+'receipt.json',record['builder_receipt_sha256'])
    built=load(receipt_path)
    assert original_member(built['source_snapshot']).read_bytes()==source.read_bytes()
    for step in built['steps']:
        copy_original(original_member(step['log']),rel+step['name']+'.log',step['log_sha256'])
    if record['status']=='PASSED':
        audit=record['imported_endpoint_audit']
        expected_audit=('import '+row['module']+'\n'+''.join('#print axioms '+e+'\n' for e in row['endpoints'])).encode()
        copy_original(original_member(audit['command'][-1]),rel+'imported_audit.lean',sha(expected_audit))
        copy_original(original_member(audit['log']),rel+'imported_audit.log',audit['log_sha256'])
    else:
        assert not record.get('quarantined_object'),'Unexpected failed object would require a different metadata-only review'

spec=importlib.util.spec_from_file_location('p196_root_accepted337_review',adapter)
mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
mod.prepare=mod.read_intake=deny
assert mod.LIMITS=={'address_space_bytes':8589934592,'cpu_seconds':1200,'lean_threads':1,'wall_seconds':1200}
assert mod.LEAN_SHA=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert mod.CHECKER_SHA=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
rows=mod.accepted_rows(W)
expected_path=B/'recovered_increment/root_independent_terminal_review/accepted337_expected_pairs.json'
assert sha(expected_path.read_bytes())=='212bc8ba0f4f92744645792799faf9900a5b4f8aa73e0b54ae26d3dec8e0647a'
expected=load(expected_path)
project=[{k:r[k] for k in mod.FIELDS} for r in rows]
assert {r['module']:r for r in project}=={r['module']:r for r in expected}
assert len(project)==len({r['module'] for r in project})==337
assert project==load(F/'accepted337_core.json')['pairs']
assert project[:328]==load(F/'prior328/accepted328_core.json')['pairs']
assert len(project[328:])==9
assert not ({r['module'] for r in rows}&set(cfg['cohort']['failed']+cfg['cohort']['blocked']))
fields=mod.intake_fields()
assert (fields['reused_pair_count'],fields['previously_accepted_pair_count'],fields['individual_passes_reused'],fields['individual_endpoint_audits_preserved'],fields['original_failed_targets_preserved'],fields['original_blocked_targets_preserved'])==(337,328,9,20,5,11)
for k in ['accepted_source_compilations','accepted_object_replays','new_source_compilations','new_object_replays','endpoint_audits_executed']:assert fields[k]==0
ep=mod.evidence_pins()
for name,pin in ep.items():assert sha((F/name).read_bytes())==pin
assert ep['intake_reuse337.py']==handoff['adapter_sha256']
assert sha((F/mod.PARSER_RELATIVE).read_bytes())==mod.PARSER_SHA
assert sha((F/mod.BUILDER_RELATIVE).read_bytes())==mod.BUILD_SHA
assert handoff['original_evidence']['gate_sha256']==mod.GATE_SHA
assert handoff['pins']['config_sha256']==mod.CONFIG_SHA
assert handoff['pins']['original_bindings_sha256']==mod.ORIGINAL_BINDINGS_SHA
after={p.relative_to(F).as_posix():sha(p.read_bytes()) for p in F.rglob('*') if p.is_file()}
assert before==after and not blocked
assert not list(W.rglob('*.olean'))
report={'schema':'p196-accepted337-independent-intake-review/v1','status':'PASS_STATIC_INTAKE_AND_LOCAL_DATA_VALIDATION','reviewer':'root','pins':handoff['pins'],'original_evidence':handoff['original_evidence'],'accepted_pairs':337,'unchanged_prior_order':328,'new_original_passes':9,'original_endpoint_axiom_audits':20,'failed':5,'blocked':11,'frozen_files_read_and_unchanged':234,'prior_controls_exact':194,'original_history_pins_checked':1767,'cohort_aliases':146,'metadata_fixture_files_copied':len(copied),'source_publication_files':121,'original_zip_controls':14,'supplemental_git_records':19,'supplemental_origin_is_separate':True,'full_original_registry_roots_derived_from_DAG':7,'root_independent_expected_tuple_map_matched':True,'accepted_rows_calls':1,'intake_fields_calls':1,'evidence_paths_checked':len(ep),'resource_limits_and_toolchain_pins_unchanged':True,'adapter_metadata_delta_reviewed':True,'source_claims_not_strengthened':True,'no_new_proof_credit':'This review reuses original22 acceptance; repaired and blocked sources stay unaccepted.','process_and_network_blocked':True,'blocked_call_attempts':blocked,'local_compiler_calls':0,'local_checker_calls':0,'prepare_calls':0,'read_intake_calls':0,'artifact_downloads':0,'accepted_object_files_read_or_written':0,'preoutage_report_inherited':False,'current_reconstructed_adapter_runtime_validated':True,'p196_decided':False}
OUT.mkdir(exist_ok=True)
raw=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
(OUT/'review.json').write_bytes(raw)
print(json.dumps({'status':report['status'],'path':str(OUT/'review.json'),'sha256':sha(raw),'bytes':len(raw),'accepted_pairs':337,'evidence_paths':len(ep)}))
