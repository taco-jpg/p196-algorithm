from pathlib import Path
import hashlib,json,subprocess,sys
HERE=Path(__file__).resolve().parent
WORK=HERE.parents[2]
DRIVER=WORK/'runtime_pending/phase21_eight_zero_return/native_driver/native_compile_once_j1.py'
assert hashlib.sha256(DRIVER.read_bytes()).hexdigest()=='7b33d1f7253ecf78ace71ce6db7bb78e4e45750faeaa260b7972977d212c59f9'
queue=json.loads((HERE/'QUEUE.json').read_text())
guard=HERE/'ENTERED.json'
assert not guard.exists(), 'Original batch already entered; inspect receipts, never replay.'
assert all(not (HERE.parent/'native'/x['run']).exists() for x in queue)
guard.write_text(json.dumps({'status':'ENTERED','originals':1,'queue':queue},indent=2)+'\n')
results=[]
for x in queue:
 run=HERE.parent/'native'/x['run']
 args=[sys.executable,str(DRIVER),'--source-root',str(WORK/x['source_root']),
  '--module',x['module'],'--sha256',x['sha256'],'--run-root',str(run),
  '--objects',str(WORK/'root_pending/checkpoint235/native/objects')]
 proc=subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
 (HERE/(x['run']+'.driver.txt')).write_text(proc.stdout+proc.stderr)
 receipt=json.loads((run/'RECEIPT.json').read_text()) if (run/'RECEIPT.json').exists() else {'status':'DRIVER_FAILED'}
 row={'module':x['module'],'source_git_blob':x['git_blob'],'driver_exit':proc.returncode,'receipt':receipt}
 results.append(row)
 (HERE/'RESULTS.json').write_text(json.dumps(results,indent=2)+'\n')
 print(json.dumps({'run':x['run'],'status':receipt['status'],'seconds':receipt.get('elapsed_seconds'),'object_bytes':receipt.get('object_bytes')}),flush=True)
 if receipt['status']!='PASS' or proc.returncode!=0:break
