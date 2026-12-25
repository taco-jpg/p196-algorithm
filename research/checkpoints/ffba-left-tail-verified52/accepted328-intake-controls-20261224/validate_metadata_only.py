"""Exercise only receipt/metadata APIs, with process, network and full intake blocked."""
from pathlib import Path
import ast, hashlib, importlib.util, json, os, socket, subprocess, sys, traceback
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
F=HERE/'frozen'
T=HERE.parent/'completion21_terminal_51691953119'
M=T/'original_metadata'
W=HERE/'metadata_validation_history'
sha=lambda b:hashlib.sha256(b).hexdigest()
enc=lambda x:(json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
blocked=[]
def forbidden(*a,**kw):
    blocked.append({'args':str(a)[:100]});raise RuntimeError('Forbidden process/network/full intake')
for n in ['Popen','run','call','check_call','check_output']:setattr(subprocess,n,forbidden)
os.system=forbidden
socket.socket=socket.create_connection=forbidden
def pin(p,h):
    b=p.read_bytes();assert sha(b)==h,str(p);return b
def link(src,dst,h=None):
    b=src.read_bytes()
    if h:assert sha(b)==h,str(src)
    dst.parent.mkdir(parents=True,exist_ok=True)
    if dst.exists():assert dst.read_bytes()==b,str(dst)
    else:os.link(src,dst)
def load(p):return json.loads(p.read_bytes())
def main():
    cfg=load(F/'cohort_binding.json');rendered=load(HERE/'rendered.json')
    assert sha((F/'cohort_binding.json').read_bytes())==rendered['config_sha256']
    frozen_before={p.relative_to(F).as_posix():sha(p.read_bytes()) for p in F.rglob('*') if p.is_file()}
    for p in F.rglob('*.py'):ast.parse(p.read_text())
    for n,p in cfg['prior321_files'].items():assert len(pin(F/'prior321'/n,p['sha256']))==p['bytes']
    for n,p in cfg['supplemental_git_files'].items():assert len(pin(F/n,p['sha256']))==p['bytes']
    for n,p in cfg['prior_history_members'].items():link(M/n,W/n,p['sha256'])
    co=cfg['cohort'];d=W/'prior_completion21'
    for n,p in co['files'].items():link(M/p['member'],d/n,p['sha256'])
    plan=load(d/'plan.json');gate=load(d/'gate_receipt.json')
    def rel(s):
        p=plan['work'].rstrip('/')+'/'
        assert s.startswith(p);return s[len(p):]
    for row,g in zip(plan['new_targets'],gate['targets']):
        rec=d/'records'/row['module'].replace('.','_')
        link(M/'lean'/row['target_source_path'],rec/'source.lean',row['source_sha256'])
        if 'builder_receipt' not in g:
            assert g['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS';continue
        rp=M/rel(g['builder_receipt']);link(rp,rec/'receipt.json',g['builder_receipt_sha256']);built=load(rp)
        for step in built['steps']:link(M/rel(step['log']),rec/(step['name']+'.log'),step['log_sha256'])
        if g['status']=='PASSED':
            audit=g['imported_endpoint_audit'];link(M/rel(audit['command'][-1]),rec/'imported_audit.lean')
            link(M/rel(audit['log']),rec/'imported_audit.log',audit['log_sha256'])
        elif g.get('quarantined_object'):
            q=g['quarantined_object'];link(M/rel(q['path']),rec/'failed_object_NOT_ACCEPTED.olean',q['sha256'])
    adapter=F/'intake_reuse328.py';pin(adapter,rendered['adapter_sha256'])
    spec=importlib.util.spec_from_file_location('p196_328_static_data',adapter);mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    mod.prepare=mod.read_intake=forbidden
    # No accepted context is built; only retained original source/receipt/log history is read.
    rows=mod.accepted_rows(W)
    keyed={r['module']:{k:r[k] for k in mod.FIELDS} for r in rows}
    root_expected=load(F/'preservation/accepted328_expected_pairs.json')
    assert keyed=={r['module']:r for r in root_expected}
    assert [keyed[r['module']] for r in rows]==load(F/'accepted328_core.json')['pairs']
    assert len(rows)==328 and len({r['module'] for r in rows})==328
    core321=load(F/'prior321/accepted321_core.json')
    assert [keyed[r['module']] for r in rows[:321]]==core321['pairs']
    ep=mod.evidence_pins()
    assert 'intake_reuse328.py' in ep and ep['intake_reuse328.py']==rendered['adapter_sha256']
    assert 'intake_reuse321.py' not in ep
    for n,h in ep.items():pin(F/n,h)
    fields=mod.intake_fields()
    assert fields['reused_pair_count']==328 and fields['previously_accepted_pair_count']==321
    assert fields['individual_passes_reused']==7 and fields['individual_endpoint_audits_preserved']==13
    assert fields['original_failed_targets_preserved']==5 and fields['original_blocked_targets_preserved']==12
    assert fields['supplemental_git_activation_files']==12
    assert all(fields[k]==0 for k in ['accepted_source_compilations','accepted_object_replays','new_source_compilations','new_object_replays','endpoint_audits_executed'])
    assert pin(F/mod.PARSER_RELATIVE,mod.PARSER_SHA) and pin(F/mod.BUILDER_RELATIVE,mod.BUILD_SHA)
    frozen_after={p.relative_to(F).as_posix():sha(p.read_bytes()) for p in F.rglob('*') if p.is_file()}
    assert frozen_before==frozen_after and not blocked
    result={'schema':'p196-accepted328-native-metadata-validation/v1','status':'PASS_DATA_ONLY_RECEIPT_METADATA_APIS_NO_FULL_INTAKE','adapter_sha256':rendered['adapter_sha256'],'config_sha256':rendered['config_sha256'],'core_sha256':rendered['core_sha256'],'bindings_sha256':rendered['bindings_sha256'],'prior_files':len(cfg['prior321_files']),'prior_history_files':len(cfg['prior_history_members']),'cohort_files':len(co['files']),'original_source_publication_files':110,'original_controls':11,'supplemental_git_activation_files':12,'accepted_pairs':328,'old_order_unchanged':321,'original_added_passes':7,'original_endpoint_axiom_audits':13,'failed':5,'blocked':12,'root_independent_tuple_map_matched':True,'evidence_paths_checked':len(ep),'frozen_files_unchanged':len(frozen_before),'adapter_imported_with_process_and_network_blocked':True,'accepted_rows_calls':1,'intake_fields_calls':1,'prepare_calls':0,'read_intake_calls':0,'compiler_calls':0,'checker_calls':0,'queries':0,'artifact_downloads':0,'accepted_object_files_written':0,'blocked_call_attempts':blocked,'first_full_intake':'PENDING_HOSTED_AFTER_INDEPENDENT_REVIEW'}
    (HERE/'static_validation.json').write_bytes(enc(result));print(json.dumps(result,indent=2))
if __name__=='__main__':
    try:main()
    except BaseException as exc:
        p=HERE/'metadata_validation_failure.json'
        b=enc({'status':'FAILED_METADATA_CHECK_ONLY','error':type(exc).__name__+': '+str(exc),'traceback':traceback.format_exc(),'compiler_calls':0,'checker_calls':0,'prepare_calls':0,'read_intake_calls':0})
        if p.exists():p=HERE/('metadata_validation_failure_'+sha(b)[:8]+'.json')
        p.write_bytes(b);raise
