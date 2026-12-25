"""Generate exact328 metadata from original Completion21 data; no intake or proof."""
from pathlib import Path
import ast, hashlib, json, os, shutil, socket, subprocess

HERE=Path(__file__).resolve().parent
TERMINAL=HERE.parent/'completion21_terminal_51691953119'
PREVIOUS=HERE.parent/'accepted321_intake_preparation'
BASE=PREVIOUS/'publication149'
META=TERMINAL/'original_metadata'
OUT=HERE/'frozen'
def forbidden(*args,**kwargs):raise RuntimeError('No process/network/intake/proof in metadata generation')
for name in ['Popen','run','call','check_call','check_output']:setattr(subprocess,name,forbidden)
os.system=forbidden
socket.socket=socket.create_connection=forbidden
sha=lambda b:hashlib.sha256(b).hexdigest()
enc=lambda x:(json.dumps(x,indent=2,sort_keys=True)+'\n').encode()
def load(p):return json.loads(p.read_bytes())
def verify(p,h):
    b=p.read_bytes();assert sha(b)==h,str(p);return b
def put(p,b):
    p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():assert p.read_bytes()==b,str(p)
    else:p.write_bytes(b)

def main():
    assert not OUT.exists(),'Fresh frozen output required'
    pins=load(TERMINAL/'preservation_pins.json')
    v=load(TERMINAL/'increment/validation.json')
    saved=load(TERMINAL/'increment/library_preservation_receipt.json')
    assert pins['status']=='TERMINAL_IDENTITY_FROZEN' and saved['status']=='SAVED_EXACT_ORIGINAL_BYTES'
    assert saved['sha256']==v['sha256'] and saved['bytes']==v['bytes']
    assert (pins['run'],pins['job'],pins['artifact_id'])==(51691953119,159792279434,17811232309)
    assert v['archive_readback']=='EXACT_PASS' and all(v[k]==0 for k in ['compiler_calls','checker_calls','intake_calls','queries'])
    pub=load(PREVIOUS/'publication_binding.json')
    verify(PREVIOUS/'publication_binding.json','36a0c16c9bb7f102dda59f70cf33bec53a2c308239feea6fcabca194aa6f1a95')
    prior_files={}
    for r in pub['actual_tree_file_readbacks']:
        n=r['path'].removeprefix(pub['source_prefix']+'/');b=verify(BASE/n,r['sha256'])
        assert len(b)==r['utf8_bytes'] and r['status']=='EXACT_REMOTE_READBACK_PASS'
        prior_files[n]={'bytes':len(b),'sha256':sha(b)}
    assert len(prior_files)==149 and set(prior_files)=={p.relative_to(BASE).as_posix() for p in BASE.rglob('*') if p.is_file()}
    verify(BASE/'intake_reuse321.py','9221b9cbf8729836d95fca3cc69fe3fc882aaf6c6cf6483880200ffa12cd7594')
    old=load(BASE/'accepted321_core.json')
    core_b=verify(TERMINAL/'accepted328_core.json',v['accepted328_core_sha256']);core=json.loads(core_b)
    binding_b=verify(TERMINAL/'completion21_original_bindings.json',v['bindings_sha256']);binding=json.loads(binding_b)
    gate=load(META/'new_target_gate/receipt.json');manifest=load(META/'evidence/target_manifest.json');registry=load(META/'evidence/registry.json')
    targets=manifest['targets'];passed=[(r,g) for r,g in zip(targets,gate['targets']) if g['status']=='PASSED']
    assert len(targets)==24 and sum(len(r['endpoints']) for r in targets)==54
    assert (len(passed),sum(len(r['endpoints']) for r,g in passed),len(gate['failed_modules']),len(gate['blocked_modules']))==(7,13,5,12)
    assert gate['accepted_object_pairs_unchanged']==321 and gate['accepted_dependency_compilations_in_this_gate']==gate['accepted_dependency_replays']==0
    expected=old['pairs']+[{'module':r['module'],'source_sha256':r['source_sha256'],'object_sha256':g['object_sha256'],'imports':r['imports']} for r,g in passed]
    assert expected==core['pairs'] and len({r['module'] for r in expected})==328
    assert core['previous_core_sha256']==sha((BASE/'accepted321_core.json').read_bytes())
    assert core['original_gate_receipt_sha256']==pins['gate_sha256'] and core['original_artifact_sha256']==pins['artifact_sha256']
    history={}
    for p in sorted(META.rglob('*')):
        if not p.is_file():continue
        n=p.relative_to(META).as_posix()
        if n.split('/')[0].startswith('prior_') and not n.endswith('.pyc'):
            b=p.read_bytes();history[n]={'sha256':sha(b),'bytes':len(b)}
    oldconfig=load(BASE/'cohort_binding.json')
    assert all(history.get(n)==pin for n,pin in oldconfig['prior_history_members'].items())
    for n,pin in oldconfig['cohort']['files'].items():assert history['prior_completion20/'+n]=={k:pin[k] for k in ['sha256','bytes']},n
    aliases={
        'accepted321.json':'accepted321.json','plan.json':'plan.json','intake.json':'intake.json',
        'gate_receipt.json':'new_target_gate/receipt.json','prepare_status.json':'prepare_status.json','reuse_prepare_status.json':'reuse_prepare_status.json',
        'target_manifest.json':'evidence/target_manifest.json','registry.json':'evidence/registry.json',
        'source_interface_review.json':'published_controls/source_interface_review.json','source_tree_binding.json':'published_controls/source_tree_binding.json',
        'intake_independent_review.json':'published_controls/intake_independent_review.json',
        'original_controller.py':'published_controls/completion21_runner.py','original_workflow.yml':'published_controls/workflow.yml.txt',
        'original_control_manifest.json':'published_controls/control_manifest.json','original_hosted_validator.py':'published_controls/validate_static.py',
        'original_client_static_validation.json':'published_controls/static_validation.json','original_baseline_controller.py':'published_controls/baseline_completion13_runner.py',
        'original_trusted_build.py':'trusted_build.py','actual_hosted_static_validation.json':'static_review_validation.json','actual_hosted_static_validation.log':'static_review_validation.log'}
    mapped=set(aliases.values())
    for n in pins['published_source_files']:aliases['source_publication/'+n]='published_sources/'+n
    for n in pins['published_control_files']:
        m='published_controls/'+n
        if m not in mapped:aliases['control_publication/'+n]=m
    files={n:{'member':m,'sha256':sha((META/m).read_bytes()),'bytes':(META/m).stat().st_size} for n,m in aliases.items()}
    supplemental={}
    for n,p in pins['external_peer_review_files'].items():
        b=verify(TERMINAL/'activation_peer_review'/n,p['sha256']);assert len(b)==p['bytes']
        supplemental['supplemental_git_evidence/'+n]=b
    supplemental['supplemental_git_evidence/origin.json']=verify(TERMINAL/'supplemental_activation_evidence.json',pins['external_peer_review_origin_sha256'])
    assert len(supplemental)==13
    cohort={'label':'completion21','new_modules':24,'new_endpoints':54,'registry_key':next(iter(registry)),'passed':[r['module'] for r,g in passed],'passed_endpoints':13,'failed':gate['failed_modules'],'blocked':gate['blocked_modules'],'files':files}
    config={'schema':'p196-exact328-original-cohort-bindings/v1','artifact':{'id':pins['artifact_id'],'bytes':pins['artifact_bytes'],'sha256':pins['artifact_sha256']},'run':pins['run'],'job':pins['job'],'source_commit':pins['source_commit'],'core321_sha256':sha((BASE/'accepted321_core.json').read_bytes()),'core328_sha256':sha(core_b),'prior321_adapter_sha256':sha((BASE/'intake_reuse321.py').read_bytes()),'prior321_files':prior_files,'prior_history_members':history,'preserved_original_bindings_sha256':sha(binding_b),'cohort':cohort,'supplemental_git_files':{n:{'sha256':sha(b),'bytes':len(b)} for n,b in supplemental.items()},'supplemental_wrapper_review':'supplemental_git_evidence/review.json','supplemental_origin':'supplemental_git_evidence/origin.json'}
    OUT.mkdir(parents=True,exist_ok=False)
    for n,pin in prior_files.items():put(OUT/'prior321'/n,verify(BASE/n,pin['sha256']))
    for n,b in supplemental.items():put(OUT/n,b)
    put(OUT/'accepted328_core.json',core_b);put(OUT/'completion21_original_bindings.json',binding_b);put(OUT/'cohort_binding.json',enc(config))
    put(OUT/'preservation/accepted7_library_reference.json',(TERMINAL/'increment/library_preservation_receipt.json').read_bytes())
    for n in ['root_review.json','root_receipt_checks.json','accepted328_expected_pairs.json','validate_original.py']:
        put(OUT/'preservation'/n,(TERMINAL/'root_independent_terminal_review'/n).read_bytes())
    put(OUT/'README.md',b'# Exact328 original-artifact intake preparation\n\nOriginal321 pairs plus seven independently accepted Completion21 modules and thirteen imported axiom audits. Five failures and twelve blocked targets remain excluded; the whole original job remains failed. Exact original source hashes bind public statements; imported audits print their axioms and are not separate type-equivalence theorems.\n\nOne original artifact contains the coherent source/object closure and all old receipt lineage. The twelve activation Git records remain explicit supplemental evidence, distinct from original ZIP members. No accepted proof is compiled or replayed by this adapter. Its first full prepare/read_intake remains hosted and pending independent review.\n')
    snapshot={'schema':'p196-accepted328-metadata-generation/v1','status':'METADATA_GENERATED_ADAPTER_AND_INDEPENDENT_VALIDATION_PENDING','prior_files':len(prior_files),'prior_history_files':len(history),'cohort_files':len(files),'source_files':len(pins['published_source_files']),'original_control_files':len(pins['published_control_files']),'supplemental_git_files':len(supplemental)-1,'accepted_count':328,'previous_count':321,'individual_passes':7,'individual_endpoint_audits':13,'failed_count':5,'blocked_count':12,'core_sha256':sha(core_b),'config_sha256':sha(enc(config)),'bindings_sha256':sha(binding_b),'compiler_calls':0,'checker_calls':0,'queries':0,'prepare_calls':0,'read_intake_calls':0,'artifact_downloads':0,'accepted_objects_written':0,'library_saves':0}
    put(HERE/'generated.json',enc(snapshot));print(json.dumps(snapshot,indent=2))

if __name__=='__main__':main()
