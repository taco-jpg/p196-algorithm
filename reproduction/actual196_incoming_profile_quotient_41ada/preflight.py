#!/usr/bin/env python3
"""Bind the reviewed new1/7 quotient gate before any runtime operation."""
import json,os,subprocess
from pathlib import Path
from common import ROOT,PACKAGE,REPOSITORY,need,plan,sha,record
def main():
    value,dispatch=plan()
    need(os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_RUN_ATTEMPT')=='1','First hosted attempt only')
    need(os.environ.get('GITHUB_REPOSITORY')==REPOSITORY and
         os.environ.get('GITHUB_REF_NAME')==dispatch['branch'] and
         dispatch['status']=='READY_REVIEWED_QUOTIENT_PROOF','Source/dispatch context')
    root=Path(os.environ['GITHUB_WORKSPACE'])
    head=subprocess.check_output(['git','rev-list','--parents','-n','1','HEAD'],cwd=root,text=True).split()
    need(len(head)==2 and head[0]==os.environ['GITHUB_SHA'] and head[1]==dispatch['expected_parent_commit'],
         'Exact reviewed single-parent boundary')
    need(sha(root/dispatch['workflow_path'])==dispatch['workflow_sha256'],'Workflow changed')
    review=json.loads((PACKAGE/'independent_review.json').read_text())
    need(sha(PACKAGE/'independent_review.json')==dispatch['independent_review_sha256'] and
         review['status']=='PASS_INCOMING_PROFILE_QUOTIENT_HOSTED_PACKET' and
         review['reviewed_commit']==head[1] and review['plan_sha256']==dispatch['plan_sha256'] and
         review['workflow_sha256']==dispatch['workflow_sha256'] and
         review['modules']==1 and review['endpoints']==7 and review['protected_imports']==27 and
         review['old_proof_replays']==0,'Exact independent review')
    changed=set(subprocess.check_output(['git','diff','--name-only',head[1],head[0]],cwd=root,text=True).splitlines())
    allowed={str(PACKAGE.relative_to(root)/n)for n in ['dispatch.json','independent_review.json']}
    need(changed<=allowed and str(PACKAGE.relative_to(root)/'dispatch.json')in changed,'Dispatch child scope')
    for p in PACKAGE.rglob('*.py'):
        need(p.relative_to(PACKAGE).as_posix()in value['files'],'Unpinned executable source')
    need(len(value['imports'])==27 and len({r['module']for r in value['imports']})==27 and
         len(value['targets'])==1 and len(value['targets'][0]['endpoints'])==7,'Exact source scope')
    target=value['targets'][0]
    need(target['module']=='P196.FoldedDFAMonitor.NativeEncodingCompleteness.IncomingProfileQuotient' and
         target['mode']=='FIRST_HOSTED_COMPILE_AND_REPLAY_AFTER_UNKNOWN_LOCAL_ATTEMPT' and
         target['module']not in {r['module']for r in value['imports']},'Only the new quotient target')
    need(value['runtime']['address_space_limit_bytes']==8*1024**3 and
         value['runtime']['timeout_per_proof_stage_seconds']==1200 and
         value['old_dependency_compiles']==value['old_official_replays']==value['solver_calls']==0,
         'Unchanged resource/proof boundary')
    registry=json.loads((PACKAGE/'registry.json').read_text())
    need(registry['modules']==[target['module']] and registry['endpoints']==target['endpoints'],'Exact1/7 registry')
    need(not ROOT.exists(),'Fresh proof workspace')
    record(Path(os.environ['RUNNER_TEMP'])/'incoming_quotient_preflight.json',{
        'status':'PASS_EXACT_REVIEWED_QUOTIENT_PACKET','commit':head[0],'parent':head[1],
        'plan_sha256':dispatch['plan_sha256'],'workflow_sha256':dispatch['workflow_sha256'],
        'module_count':1,'audit_endpoints':7,'Lean_invocations':0})
    print('PASS_EXACT_REVIEWED_QUOTIENT_PACKET')
if __name__=='__main__':main()
