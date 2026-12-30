from pathlib import Path
import hashlib,json,subprocess,sys
WORK=Path('/workspace/scratch/494839441414/runtime_n12_x9_origin')
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
for name,attempt in [('Terminal22N12NonFiveTrees','attempt02'),('Terminal22N12NonFiveSeed','attempt01'),('Terminal22N12NonFiveStep22','attempt01')]:
 r=json.loads((WORK/'execution'/name/attempt/'EXECUTION.json').read_bytes())
 assert r['status']==0 and r['original_object'] is not None
targets=[f'Terminal22N12NonFiveStep{s}' for s in range(23,31)]+['Terminal20TwelveNinthOrigin']
for name in targets:
 assert not (WORK/'execution'/name).exists(),name
 assert not (WORK/'lib/lean/P196/W20ScalarT240'/(name+'.olean')).exists(),name
with (WORK/'REMAINING_STARTED.json').open('x') as f:
 json.dump({'schema':'p196-sequential-new-target-continuation-v1','targets':targets,'source_plan':pin((WORK/'SOURCE_PLAN.json').read_bytes()),'runner':pin((WORK/'run_new_module.py').read_bytes()),'no_retry':True,'stop_on_first_nonzero':True},f,indent=2)
progress=[]
for name in targets:
 record_dir=WORK/'execution'/name
 output=WORK/(name+'.harness-output.txt')
 with output.open('x') as stream:
  p=subprocess.run([sys.executable,str(WORK/'run_new_module.py'),name],stdout=stream,stderr=subprocess.STDOUT)
 result_path=record_dir/'attempt01/EXECUTION.json'
 if p.returncode!=0 or not result_path.exists():
  print(json.dumps({'target':name,'harness_rc':p.returncode,'receipt_present':result_path.exists(),'stopped':True}),flush=True)
  sys.exit(1)
 r=json.loads(result_path.read_bytes())
 short={k:r[k] for k in ['target','status','elapsed_seconds','source','original_object']}
 progress.append(short)
 (WORK/'REMAINING_PROGRESS.json').write_text(json.dumps({'completed':progress,'pending':targets[len(progress):],'new_only':True},indent=2)+'\n')
 print(json.dumps(short),flush=True)
 if r['status']!=0:sys.exit(1)
