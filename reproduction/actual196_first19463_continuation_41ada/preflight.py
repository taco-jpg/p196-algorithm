#!/usr/bin/env python3
"""Bind the remaining First19463 parts to their reviewed source and accepted pilot."""
import hashlib,json,os,subprocess
from pathlib import Path,PurePosixPath
def need(x,m):
 if not x:raise RuntimeError(m)
def sha(p):
 with Path(p).open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def main():
 need(__debug__ and os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_RUN_ATTEMPT')=='1','First hosted attempt only')
 root=Path(os.environ['GITHUB_WORKSPACE']).resolve();p=Path(__file__).resolve().parent
 d=json.loads((p/'dispatch.json').read_text())
 need(d['status']=='READY_REVIEWED_FIRST19463_CONTINUATION' and os.environ.get('GITHUB_REPOSITORY')=='taco-jpg/p196-algorithm' and os.environ.get('GITHUB_REF_NAME')==d['branch'],'Exact owned dispatch')
 head=subprocess.check_output(['git','rev-list','--parents','-n','1','HEAD'],cwd=root,text=True).split()
 need(len(head)==2 and head[0]==os.environ['GITHUB_SHA'] and head[1]==d['expected_parent_commit'],'Exact single parent')
 changed=set(subprocess.check_output(['git','diff','--name-only',head[1],head[0]],cwd=root,text=True).splitlines())
 allowed={str(p.relative_to(root)/x)for x in ['dispatch.json','independent_review.json']}
 need(changed<=allowed and str(p.relative_to(root)/'dispatch.json')in changed,'Dispatch changes only reviewed metadata')
 need(sha(p/'plan.json')==d['plan_sha256'] and sha(root/d['workflow_path'])==d['workflow_sha256'],'Plan/workflow pin')
 a=json.loads((p/'plan.json').read_text());rv=json.loads((p/'independent_review.json').read_text())
 need(sha(p/'independent_review.json')==d['independent_review_sha256'] and rv['status']=='PASS_FIRST19463_REMAINING_210_HOSTED_PACKET' and rv['reviewed_commit']==head[1] and rv['plan_sha256']==d['plan_sha256'] and rv['workflow_sha256']==d['workflow_sha256'] and rv['new_modules']==210 and rv['new_endpoints']==420 and rv['saved_bindings']==1675 and rv['old_proof_replays']==0,'Independent exact review')
 need(a['bootstrap_commit']=='bd813a009ba48b43310a428e26507a07291ec9c7' and a['accepted_pilot_commit']=='7d9504c47e4a211addbaa58cfefeaea9eb330ba2' and a['new_parts']==list(range(1,211)) and a['phases']==[[i,min(i+15,210)]for i in range(1,211,16)],'No old accepted or unclaimed part')
 need(a['address_space_limit_bytes']==8*1024**3 and a['timeout_per_proof_stage_seconds']==1200 and a['old_proof_replays']==0 and a['new_solver_calls']==0 and a['assembly_modules_included'] is False,'Proof boundary')
 for name,pin in a['files'].items():
  rel=PurePosixPath(name);need(not rel.is_absolute() and '..'not in rel.parts and chr(92)not in name and rel.as_posix()==name,'Safe package path')
  q=p/name;need(q.is_file() and not q.is_symlink() and q.stat().st_size==pin['bytes'] and sha(q)==pin['sha256'],'Exact frozen payload: '+name)
 for q in p.rglob('*.py'):need(q.relative_to(p).as_posix()in a['files'],'Unpinned executable')
 boot=root/a['bootstrap_path'];need(sha(boot/'package_manifest.json')==a['bootstrap_manifest_sha256'],'Original bootstrap manifest')
 for row in json.loads((boot/'package_manifest.json').read_text())['files']:
  q=boot/row['path'];need(q.stat().st_size==row['bytes'] and sha(q)==row['sha256'],'Original bootstrap bytes')
 need(not Path('/workspace/scratch/41adaf5a294f').exists() and not Path('/workspace/scratch/ffba608bf883/native_runtime').exists(),'Fresh hosted roots')
 out=Path(os.environ['RUNNER_TEMP'])/'first19463_continuation_preflight.json'
 with out.open('x')as f:json.dump({'status':'PASS_EXACT_REVIEWED_FIRST19463_CONTINUATION','commit':head[0],'parent':head[1],'plan_sha256':d['plan_sha256'],'workflow_sha256':d['workflow_sha256'],'new_modules':210,'new_endpoints':420,'Lean_invocations':0},f,indent=2)
 print('PASS_EXACT_REVIEWED_FIRST19463_CONTINUATION')
if __name__=='__main__':main()
