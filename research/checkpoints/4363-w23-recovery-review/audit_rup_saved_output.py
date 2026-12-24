from pathlib import Path
import hashlib,json
p=Path('/tmp/4363-t240-producer/research/checkpoints/4363-w20-t240')
b=(p/'rup-recovery.json').read_bytes(); r=json.loads(b)
print(json.dumps({'kind':'receipt','sha256':hashlib.sha256(b).hexdigest(),'receipt':r}))
if r['status']=='RUP_PREFIX_VALIDATED':
 h=hashlib.sha256(); n=lines=0
 with (p/'recovered-rup-additions.cnf').open('rb') as f:
  while x:=f.read(1048576): h.update(x); n+=len(x); lines+=x.count(b'\n')
 assert h.hexdigest()==r['additions_sha256'] and n==r['additions_bytes'] and lines==r['additions']
 assert r['last_checkpoint']['additions_prefix_sha256']==h.hexdigest() and r['last_checkpoint']['additions_prefix_bytes']==n
 assert r['lines']==r['additions']+r['deletions_ignored']==424739
 assert r['solve_calls']==0 and r['stats']['decisions']==0
 print(json.dumps({'kind':'independent_output_binding','status':'PASS','sha256':h.hexdigest(),'bytes':n,'clauses':lines,'logical_replay_executed':False,'solver_calls':0}))
