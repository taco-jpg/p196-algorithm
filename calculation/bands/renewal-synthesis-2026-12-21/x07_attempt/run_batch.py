import concurrent.futures,json,subprocess,time,itertools
from pathlib import Path

jobs=[]
for p,s in [(2,2),(3,3),(2,4),(4,2)]:
    for w in [1,2,3]:
        for T in [8,11,12,16,20,24]:
            d=w
            if 4*d<=T+3:jobs.append((T,p,s,w,3,d))

def run(job):
    T,p,s,w,r,d=job
    cmd=['python3','renewal_bv.py','--T',str(T),'--p',str(p),'--s',str(s),'--w',str(w),'--r',str(r),'--d',str(d),'--timeout','6000']
    try:
        ans=subprocess.run(cmd,capture_output=True,text=True,timeout=35)
        out=json.loads(ans.stdout)
    except Exception as ex:out={'job':job,'error':str(ex),'stderr':ans.stderr if 'ans' in locals() else ''}
    return out

with open('batch_results.jsonl','w') as f:
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:
        for out in ex.map(run,jobs):
            f.write(json.dumps(out)+'\n');f.flush()
            print(json.dumps(out),flush=True)
