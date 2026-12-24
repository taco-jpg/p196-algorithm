#!/usr/bin/env python3
"""Require the independently reviewed isolated2-module proof packet before runtime work."""
import json, os, subprocess
from pathlib import Path
from common import ROOT, PACKAGE, REPOSITORY, need, plan, sha, record
def main():
    value,dispatch=plan()
    need(os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_RUN_ATTEMPT')=='1',
         'Only the first hosted dispatch is authorized')
    need(os.environ.get('GITHUB_REPOSITORY')==REPOSITORY and
         os.environ.get('GITHUB_REF_NAME')==dispatch['branch'] and
         dispatch['status']=='READY_REVIEWED_INCOMING_PROFILE_PROOF','Wrong source/dispatch context')
    root=Path(os.environ['GITHUB_WORKSPACE'])
    head=subprocess.check_output(['git','rev-list','--parents','-n','1','HEAD'],cwd=root,text=True).split()
    need(len(head)==2 and head[0]==os.environ['GITHUB_SHA'] and
         head[1]==dispatch['expected_parent_commit'],'Exact single-parent source boundary')
    need(sha(root/dispatch['workflow_path'])==dispatch['workflow_sha256'],'Reviewed workflow differs')
    review=json.loads((PACKAGE/'independent_review.json').read_text())
    need(sha(PACKAGE/'independent_review.json')==dispatch['independent_review_sha256'] and
         review['status']=='PASS_INCOMING_PROFILE_TWO_MODULE_HOSTED_PACKET' and
         review['plan_sha256']==dispatch['plan_sha256'] and
         review['workflow_sha256']==dispatch['workflow_sha256'] and
         review['modules']==2 and review['endpoints']==9 and
         review['protected_imports']==25 and review['old_proof_replays']==0,
         'Independent review is not bound to this exact packet')
    need(review['reviewed_commit']==head[1], 'Review does not bind the exact prepared parent')
    changed=set(subprocess.check_output(['git','diff','--name-only',head[1],head[0]],
                                       cwd=root,text=True).splitlines())
    allowed={str(PACKAGE.relative_to(root)/name) for name in ['dispatch.json','independent_review.json']}
    need(changed <= allowed and str(PACKAGE.relative_to(root)/'dispatch.json') in changed,
         'Dispatch child may only attach its exact review and dispatch record')
    for p in PACKAGE.rglob('*.py'):
        need(p.relative_to(PACKAGE).as_posix() in value['files'], 'Unpinned executable source')
    need(len(value['imports'])==25 and len({r['module']for r in value['imports']})==25 and
         len(value['targets'])==2 and sum(len(t['endpoints'])for t in value['targets'])==9,
         'Exact source and endpoint scope')
    need(value['targets'][0]['mode']=='SAME_OBJECT_FIRST_REPLAY' and
         value['targets'][1]['mode']=='FIRST_SUCCESSFUL_COMPILE_AND_REPLAY' and
         value['runtime']['address_space_limit_bytes']==8*1024**3 and
         value['runtime']['timeout_per_proof_stage_seconds']==1200 and
         value['old_dependency_compiles']==value['old_official_replays']==value['solver_calls']==0,
         'Proof boundary or resource limits changed')
    registry=json.loads((PACKAGE/'registry.json').read_text())
    need(registry['modules']==[r['module']for r in value['targets']] and
         registry['endpoints']==[e for r in value['targets']for e in r['endpoints']],
         'Owned endpoint registry differs')
    need(not ROOT.exists(),'Fresh hosted proof workspace required')
    record(Path(os.environ['RUNNER_TEMP'])/'incoming_profile_preflight.json',{
        'status':'PASS_EXACT_REVIEWED_INCOMING_PROFILE_PACKET','commit':head[0],'parent':head[1],
        'plan_sha256':dispatch['plan_sha256'],'workflow_sha256':dispatch['workflow_sha256'],
        'module_count':2,'audit_endpoints':9,'Lean_invocations':0})
    print('PASS_EXACT_REVIEWED_INCOMING_PROFILE_PACKET')
if __name__=='__main__':main()
