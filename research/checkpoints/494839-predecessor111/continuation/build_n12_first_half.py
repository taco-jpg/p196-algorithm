import os,sys,json,subprocess,hashlib
from pathlib import Path
r=Path('/workspace/scratch/494839441414/cp99_root')
progress=[]
for t in range(22,29):
 name=f'Terminal22N12BadElevenStep{t}'
 source=r/'src/P196/W20ScalarT240'/f'{name}.lean'
 digest=hashlib.sha256(source.read_bytes()).hexdigest()
 records=[json.loads(p.read_text()) for p in sorted(r.glob(name+'.attempt*.run.json'))]
 previous=[x for x in records if x['exit_code']==0 and x['actual_source_sha256']==digest and x['source_unchanged_during_run']]
 if previous:
  item={'module':name,'action':'REUSE_ALREADY_PASSED_ORIGINAL','run':previous[-1]}
 else:
  env=dict(os.environ);env['P196_DIAGNOSTIC_TARGET']=name
  completed=subprocess.run([sys.executable,str(r/'run_new_module_diagnostic.py')],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
  records=[json.loads(p.read_text()) for p in sorted(r.glob(name+'.attempt*.run.json'))]
  current=records[-1]
  item={'module':name,'action':'NEW_SINGLE_INVOCATION','run':current,'wrapper_returncode':completed.returncode}
 progress.append(item)
 (r/'N12_FIRST_HALF_BUILD_PROGRESS.json').write_text(json.dumps(progress,indent=2)+'\n')
 print(json.dumps({'module':name,'action':item['action'],'exit':item['run']['exit_code'],'seconds':item['run']['elapsed_seconds']}),flush=True)
 if item['run']['exit_code']!=0:
  print(completed.stdout[-5000:],flush=True)
  break
