"""Bind pending targets to an actual isolated Actions execution."""
import hashlib,os,re,zipfile
from common import *

def verify_hosted_inputs():
    plan=verify_controls();inventory=read_json(CONTROL/'input_inventory.json')
    assert sha(CONTROL/'input_inventory.json')==plan['input_inventory_sha256']
    pins=[]
    for pin in inventory['required_files']:checked(pin);pins.append(pin)
    manifest=read_json(CONTROL/'controls_manifest.json')
    pins.extend({'path':str(CONTROL/safe_rel(rel)),**pin} for rel,pin in manifest['files'].items())
    pins.append(info(CONTROL/'controls_manifest.json'))
    prior=read_json(SPLIT/'prior_file_manifest.json');spec=plan['accepted_group_artifact']
    archive=checked(prior['original_artifact'])
    assert prior['original_artifact']['bytes']==spec['bytes'] and prior['original_artifact']['sha256']==spec['sha256']
    with zipfile.ZipFile(archive) as z:
        names=[r.filename for r in z.infolist() if not r.is_dir()]
        assert set(prior['original_members'])==set(names) and len(names)==len(set(names))
        for name,pin in prior['original_members'].items():
            assert Path(pin['path'])==SPLIT/'prior'/safe_rel(name)
            raw=z.read(name);assert len(raw)==pin['bytes'] and hashlib.sha256(raw).hexdigest()==pin['sha256']
            checked(pin);pins.append(pin)
    pins.append(info(archive));pins.append(info(SPLIT/'prior_file_manifest.json'))
    for pin in prior['materialized_files']:checked(pin);pins.append(pin)
    assert read_json(SPLIT/'generation.json')['modules']==plan['modules']
    for row in plan['modules']:
        pin={'path':str(SPLIT/safe_rel(row['path'])),'bytes':row['source_bytes'],'sha256':row['source_sha256']}
        checked(pin);pins.append(pin)
    return pins

def validate_identity(path,module):
    plan=verify_controls();rows={r['module']:r for r in plan['modules']}
    assert module in rows and module!=LOCAL
    assert os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('RUNNER_ENVIRONMENT')=='github-hosted'
    assert os.environ.get('GITHUB_REPOSITORY')==REPOSITORY
    assert os.environ.get('RUNNER_OS')=='Linux' and os.environ.get('RUNNER_ARCH')=='X64'
    assert not os.environ.get('GH_TOKEN') and not os.environ.get('GITHUB_TOKEN')
    activation=read_json(CONTROL/'activation.json')
    assert activation['enabled'] is True and activation['sole_route'] is True
    assert activation['native_targets']==plan['native_targets'] and activation['prior_group_never_reexecuted'] is True
    assert activation['coordination_reference']
    context=read_json(path);assert context['schema']=='p196-root23-actual-actions-execution-v1'
    run=context['workflow_run'];job=context['job']
    runid=int(os.environ['GITHUB_RUN_ID']);attempt=int(os.environ['GITHUB_RUN_ATTEMPT'])
    assert run['id']==runid and run['run_attempt']==attempt and run['head_sha']==os.environ['GITHUB_SHA']
    assert run['repository']['full_name']==REPOSITORY and run['status']=='in_progress'
    assert run['path'].split('@')[0]==activation['expected_workflow_path']
    assert os.environ['GITHUB_REF'] in activation['allowed_refs']
    assert os.environ['GITHUB_WORKFLOW_REF']==REPOSITORY+'/'+activation['expected_workflow_path']+'@'+os.environ['GITHUB_REF']
    assert context['actual_workflow_sha256']==sha(CONTROL/'workflow.yml.disabled')
    assert job['run_id']==runid and isinstance(job['id'],int) and job['status']=='in_progress'
    assert job['runner_name']==os.environ['RUNNER_NAME'] and job['name']=='root23-ordered-hosted-proof'
    assert os.environ['GITHUB_JOB']=='verify-frozen-sequence'
    commit=os.environ['P196_CONTROL_COMMIT'];assert re.fullmatch('[0-9a-f]{40}',commit)
    assert context['control_commit']==commit and context['control_manifest_sha256']==sha(CONTROL/'controls_manifest.json')
    for key in ['GITHUB_WORKFLOW_REF','GITHUB_WORKFLOW_SHA','GITHUB_REF','GITHUB_SHA']:assert context['environment'][key]==os.environ[key]
    assert context['restoration_status']=='ALL_INPUTS_HASH_VERIFIED'
    return {'schema':'p196-root23-hosted-execution-identity-v1','backend':'github_actions_isolated','repository':REPOSITORY,'run_id':runid,'run_attempt':attempt,'job_id':job['id'],'job_key':os.environ['GITHUB_JOB'],'workflow_ref':os.environ['GITHUB_WORKFLOW_REF'],'workflow_sha':os.environ['GITHUB_WORKFLOW_SHA'],'head_sha':run['head_sha'],'ref':os.environ['GITHUB_REF'],'controls_commit':commit,'control_manifest_sha256':context['control_manifest_sha256'],'input_inventory_sha256':plan['input_inventory_sha256'],'module':module,'source_sha256':rows[module]['source_sha256'],'coordination_reference':activation['coordination_reference'],'prior_group_source_sha256':LOCAL_SHA,'prior_group_object_sha256':plan['prior_group']['object_sha256'],'evidence_context':info(path)}
