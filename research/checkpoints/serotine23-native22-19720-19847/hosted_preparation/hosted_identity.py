"""Actions execution identity; no shared-host lease is accepted or synthesized."""
import os,re
from common import *


def verify_hosted_inputs():
 plan=verify_controls();inventory=read_json(CONTROL/'input_inventory.json')
 assert sha(CONTROL/'input_inventory.json')==plan['input_inventory_sha256']
 for pin in inventory['required_files']:checked(pin)
 manifest=read_json(CONTROL/'controls_manifest.json');pins=[]
 for rel,pin in manifest['files'].items():pins.append({'path':str(CONTROL/safe_rel(rel)),**pin})
 pins.append(info(CONTROL/'controls_manifest.json'))
 for rel,path in [('controllers/grouped_controller_hosted.py.txt',BASE/'grouped/run_gate_hosted.py'),('controllers/complete_interface_hosted.py.txt',COMPLETE/'run_gate_hosted.py')]:
  pin={'path':str(path),**manifest['files'][rel]};checked(pin);pins.append(pin)
 return pins


def validate_identity(path,module):
 assert module in [LOCAL,MODULE]
 assert os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('RUNNER_ENVIRONMENT')=='github-hosted','Actual isolated GitHub-hosted job required'
 assert os.environ.get('GITHUB_REPOSITORY')==REPOSITORY
 assert os.environ.get('RUNNER_OS')=='Linux' and os.environ.get('RUNNER_ARCH')=='X64'
 assert not os.environ.get('GH_TOKEN') and not os.environ.get('GITHUB_TOKEN'),'Native execution must receive no GitHub token'
 plan=verify_controls();activation=read_json(CONTROL/'activation.json')
 assert activation['enabled'] is True,'Hosted preparation remains inactive'
 assert activation['native_targets']==[LOCAL,MODULE]
 assert activation['source_sha256']==SOURCE_SHA and activation['group_source_sha256']==LOCAL_SHA
 assert activation['coordination_reference'] and activation['sole_route'] is True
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
 for key in ['GITHUB_WORKFLOW_REF','GITHUB_WORKFLOW_SHA','GITHUB_REF','GITHUB_SHA']:
  assert context['environment'][key]==os.environ[key]
 assert context['restoration_status']=='ALL_INPUTS_HASH_VERIFIED'
 return {'schema':'p196-root23-hosted-execution-identity-v1','backend':'github_actions_isolated','repository':REPOSITORY,'run_id':runid,'run_attempt':attempt,'job_id':job['id'],'job_key':os.environ['GITHUB_JOB'],'workflow_ref':os.environ['GITHUB_WORKFLOW_REF'],'workflow_sha':os.environ['GITHUB_WORKFLOW_SHA'],'head_sha':run['head_sha'],'ref':os.environ['GITHUB_REF'],'controls_commit':commit,'control_manifest_sha256':context['control_manifest_sha256'],'input_inventory_sha256':plan['input_inventory_sha256'],'module':module,'source_sha256':LOCAL_SHA if module==LOCAL else SOURCE_SHA,'coordination_reference':activation['coordination_reference'],'evidence_context':info(path)}
