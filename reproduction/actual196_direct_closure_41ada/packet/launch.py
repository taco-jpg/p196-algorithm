"""Launch exactly the reviewed new full-closure attempt after its preflight."""
from pathlib import Path
import argparse,datetime,hashlib,json,os,subprocess,sys

def sha(raw):return hashlib.sha256(raw).hexdigest()
def require(ok,message):
    if not ok:raise ValueError(message)

def main():
    p=argparse.ArgumentParser();p.add_argument('--root',required=True,type=Path)
    p.add_argument('--run-id',required=True);p.add_argument('--run-attempt',required=True);a=p.parse_args()
    require(a.run_id.isdigit() and a.run_attempt=='1','A prior attempt must not be relaunched')
    package=Path(__file__).resolve().parent;manifest_raw=(package/'manifest.json').read_bytes()
    m=json.loads(manifest_raw);dispatch=json.loads((package/'dispatch.json').read_text())
    require(dispatch['manifest_sha256']==sha(manifest_raw) and dispatch['dispatch_number']==1,
            'Dispatch does not identify the reviewed first query')
    require(str(a.root)==m['required_workspace_root']=='/workspace/scratch/41adaf5a294f','Workspace differs')
    pre=json.loads((a.root/'direct_actions_preflight.json').read_text())
    require(pre['status']=='PASS_BOUND_FULL_CLOSURE_PREFLIGHT' and pre['manifest_sha256']==sha(manifest_raw)
            and pre['native_queries']==0,'The exact no-solver preflight did not pass')
    for row in m['files']:
        raw=(a.root/row['path']).read_bytes()
        require(len(raw)==row['bytes'] and sha(raw)==row['sha256'],'Bound input changed after preflight')
    b=json.loads((a.root/'dfa196_search/direct_closure_binding.json').read_text())
    resources=dispatch['resources']
    require(resources=={'memory_mib':4096,'total_seconds':1800,'solve_seconds':1500,'storage_reserve_mib':128},
            'Reviewed resource bounds differ')
    rd=a.root/'dfa196_search/runs'/('direct_actions_'+a.run_id+'_'+a.run_attempt)
    cmd=[sys.executable,str(a.root/'dfa196_search/run_actual196_direct_closure.py'),
         '--run-dir',str(rd),'--states','21','--memory-mib','4096','--total-seconds','1800',
         '--solve-seconds','1500','--storage-reserve-mib','128',
         '--samples',str(a.root/b['samples']['path']),'--samples-sha256',b['samples']['sha256'],
         '--probe-cache',str(a.root/b['cache']['path']),'--probe-cache-sha256',b['cache']['sha256']]
    receipt={'status':'LAUNCHING_ONE_REVIEWED_QUERY','utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
             'manifest_sha256':sha(manifest_raw),'dispatch_sha256':sha((package/'dispatch.json').read_bytes()),
             'run_id':a.run_id,'run_attempt':a.run_attempt,'command':cmd,'native_state_reused':False}
    with (a.root/'direct_dispatch_receipt.json').open('x') as f:
        json.dump(receipt,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
    result=subprocess.run(cmd,check=False)
    raise SystemExit(result.returncode)

if __name__=='__main__':main()
