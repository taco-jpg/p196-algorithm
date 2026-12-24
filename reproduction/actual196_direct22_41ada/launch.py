"""Launch one reviewed22-state query using an accepted preparation receipt."""
import argparse, datetime, hashlib, importlib.util, json, os, subprocess, sys
from pathlib import Path
def sha(raw): return hashlib.sha256(raw).hexdigest()
def require(ok,message):
    if not ok: raise ValueError(message)
def read_bound(path,digest):
    raw=Path(path).read_bytes()
    require(sha(raw)==digest,'Bound file differs: '+str(path))
    return raw
def main():
    p=argparse.ArgumentParser();p.add_argument('--root',type=Path,required=True)
    p.add_argument('--run-id',required=True);p.add_argument('--run-attempt',required=True)
    a=p.parse_args();package=Path(__file__).resolve().parent
    require(a.run_id.isdigit() and a.run_attempt=='1','An existing attempt cannot be repeated')
    dispatch=json.loads((package/'dispatch.json').read_text())
    require(dispatch['dispatch_number']==1 and dispatch['states']==22,'Not the reviewed first22 query')
    require(os.environ.get('GITHUB_REF_NAME')=='research/41ada-actual196-direct22','Wrong branch')
    parents=subprocess.check_output(['git','show','-s','--format=%P','HEAD'],text=True).strip().split()
    require(parents==[dispatch['expected_parent_commit']],'Not the original reviewed dispatch push')
    manifest_raw=read_bound(package/'manifest.json',dispatch['manifest_sha256']);m=json.loads(manifest_raw)
    require(str(a.root)==m['required_workspace_root']=='/workspace/scratch/41adaf5a294f','Different workspace')
    require(m['states']==22 and m['four_case_constraints'] is False and m['native_proof_logging'] is True,'Construction scope differs')
    gate_raw=read_bound(package/'preparation_pass.json',dispatch['preparation_receipt_sha256']);gate=json.loads(gate_raw)
    require(gate['status']=='PASS_DIRECT22_PREPARATION' and gate['manifest_sha256']==sha(manifest_raw)
            and gate['source_sha256']==m['files'] and gate['states']==22 and gate['p196_native_queries']==0
            and gate['inherited_refinements']==6805 and gate['inherited_inputs_unchanged'] is True
            and gate['four_case_constraints'] is False,'Preparation did not accept this exact packet')
    controls={row['name']:row for row in gate['native_logging_controls']}
    require(set(controls)=={'sat','unsat'} and controls['unsat']['satisfiable'] is False
            and controls['unsat']['proof']['bytes']>0 and controls['sat']['satisfiable'] is True
            and controls['sat']['model_saved_before_close'] is True,'Proof controls did not pass')
    review_raw=read_bound(package/'source_review.json',dispatch['source_review_sha256']);review=json.loads(review_raw)
    require(review['status']=='PASS_DIRECT22_CONSTRUCTION_SOURCE_REVIEW'
            and review['source_sha256']=={row['path']:row['sha256'] for row in m['files']},'Independent source review differs')
    require(dispatch['launch_source_sha256']==sha(Path(__file__).read_bytes()),'Launch wrapper differs')
    for row in m['files']:
        relative=Path(row['path'])
        require(not relative.is_absolute() and '..' not in relative.parts and relative.parts[0]=='dfa196_search','Unexpected source path')
        raw=read_bound(package/'source'/relative,row['sha256']);require(len(raw)==row['bytes'],'Source length differs')
        target=a.root/relative;target.parent.mkdir(parents=True,exist_ok=True)
        with target.open('xb') as f:f.write(raw)
        if target.suffix=='.py':compile(raw,str(target),'exec')
    sys.path.insert(0,str(a.root/'dfa196_search'));sys.path.insert(0,str(a.root/'dfa196_search/runtime'))
    import prefix_exclusion_direct22 as prefix
    prefix.check_binding()
    spec=importlib.util.spec_from_file_location('direct22_launch_gate',a.root/'dfa196_search/run_actual196_direct22.py')
    driver=importlib.util.module_from_spec(spec);spec.loader.exec_module(driver);driver.source_manifest()
    resources={'memory_mib':6144,'total_seconds':1800,'solve_seconds':1500,'storage_reserve_mib':512}
    require(dispatch['resources']==resources,'Reviewed resources differ')
    b=prefix.BINDING;rd=a.root/'dfa196_search/runs'/('direct22_actions_'+a.run_id+'_'+a.run_attempt)
    cmd=[sys.executable,str(a.root/'dfa196_search/run_actual196_direct22.py'),
         '--run-dir',str(rd),'--states','22','--memory-mib','6144','--total-seconds','1800',
         '--solve-seconds','1500','--storage-reserve-mib','512',
         '--samples',str(a.root/b['samples']['path']),'--samples-sha256',b['samples']['sha256'],
         '--probe-cache',str(a.root/b['cache']['path']),'--probe-cache-sha256',b['cache']['sha256']]
    receipt=dict(status='LAUNCHING_ONE_REVIEWED22_QUERY',utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        run_id=a.run_id,run_attempt=a.run_attempt,source_commit=os.environ['GITHUB_SHA'],
        manifest_sha256=sha(manifest_raw),preparation_receipt_sha256=sha(gate_raw),
        source_review_sha256=sha(review_raw),dispatch_sha256=sha((package/'dispatch.json').read_bytes()),
        command=cmd,resources=resources,native_state_reused=False)
    with (a.root/'direct22_dispatch_receipt.json').open('x') as f:
        json.dump(receipt,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
    result=subprocess.run(cmd,check=False);raise SystemExit(result.returncode)
if __name__=='__main__':main()
