#!/usr/bin/env python3
"""One bounded metadata-only archive pack; no restore or proof invocation."""
from pathlib import Path
import hashlib,json,os,resource,signal,subprocess,sys,time

ROOT=Path(__file__).resolve().parent
PLAN_SHA='bf5c074f661bd1071dfcf18c6f112d96843a37d34cc6a35f95353aacacf3956a'
def sha(p):
    h=hashlib.sha256()
    with Path(p).open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):h.update(b)
    return h.hexdigest()
def write(p,d):
    with p.open('x') as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n')
def main():
    assert __debug__ and sha(ROOT/'PACK_PLAN.json')==PLAN_SHA
    plan=json.loads((ROOT/'PACK_PLAN.json').read_text())
    helper=ROOT/'intake_content_transport_v2.py';inventory=ROOT/'intake243_inventory.json'
    assert sha(helper)==plan['producer_sha256'] and sha(inventory)==plan['inventory_sha256']
    assert Path(plan['output']).parent==ROOT and not Path(plan['output']).exists()
    argv=[sys.executable,str(helper),'pack','--input',plan['input'],'--inventory',str(inventory),'--inventory-sha256',plan['inventory_sha256'],'--output',plan['output']]
    rec={'status':'INVOCATION_STARTED','argv':argv,'plan_sha256':PLAN_SHA,'runner_sha256':sha(__file__),'limits':plan['limits'],'restore_invocations':0,'compiler_invocations':0,'checker_invocations':0}
    write(ROOT/'pack_invocation_started.json',rec)
    def limits():
        os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
        resource.setrlimit(resource.RLIMIT_CORE,(0,0))
        resource.setrlimit(resource.RLIMIT_CPU,(300,300))
        resource.setrlimit(resource.RLIMIT_AS,(2*1024**3,2*1024**3))
    started=time.monotonic();timeout=False
    with (ROOT/'pack.stdout').open('xb') as out,(ROOT/'pack.stderr').open('xb') as err:
        child=subprocess.Popen(argv,stdout=out,stderr=err,stdin=subprocess.DEVNULL,start_new_session=True,preexec_fn=limits)
        try:child.wait(timeout=600)
        except subprocess.TimeoutExpired:
            timeout=True;os.killpg(child.pid,signal.SIGTERM)
            try:child.wait(timeout=10)
            except subprocess.TimeoutExpired:os.killpg(child.pid,signal.SIGKILL);child.wait()
    receipt=Path(plan['output'])/'receipt.json'
    rec.update(status='METADATA_PACK_PASS' if child.returncode==0 and not timeout and receipt.is_file() else 'FAILED_NO_RETRY',exit_code=child.returncode,wall_timeout=timeout,seconds=time.monotonic()-started,stdout_sha256=sha(ROOT/'pack.stdout'),stderr_sha256=sha(ROOT/'pack.stderr'))
    if receipt.is_file():rec['pack_receipt_sha256']=sha(receipt)
    write(ROOT/'pack_execution.json',rec)
    print(json.dumps(rec,sort_keys=True))
    assert rec['status']=='METADATA_PACK_PASS'
if __name__=='__main__':main()
