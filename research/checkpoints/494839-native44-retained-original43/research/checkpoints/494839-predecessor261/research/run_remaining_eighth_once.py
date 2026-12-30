from pathlib import Path
import json,subprocess,sys,time
ROOT=Path(__file__).resolve().parent
WORK=ROOT.parent.parent
SRC=ROOT.parent/'checkpoint260'
pins=json.loads((SRC/'EIGHTH_SPLIT_PINS.json').read_text())
accepted=json.loads((SRC/'native/eighth_case_16_2_kernel_repair/RECEIPT.json').read_text())
assert accepted['status']=='PASS' and accepted['source_git_blob']==pins['Terminal0FiveEighthCase16_2']['git_blob']
import hashlib
for name,expected in [('Terminal0FiveEighthActual','0a57ff5494c6a9d7a8c3ea365da0d769d8d27fac'),('Terminal0FiveEighthReturn','9e3d6cf4af49050b11511a2be6b65da1df37fc80')]:
 b=(SRC/('source/P196/W20ScalarT240/'+name+'.lean')).read_bytes()
 actual=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
 assert actual==expected
 pins[name]={'git_blob':actual,'sha256':hashlib.sha256(b).hexdigest()}
names=['Terminal0FiveEighthCase16_11']
names += [n for n in pins if 'Case' in n and n not in names and n!='Terminal0FiveEighthCase16_2']
names+=['Terminal0FiveEighthAlgebra','Terminal0FiveEighthActual','Terminal0FiveEighthReturn']
state_path=ROOT/'native/EIGHTH_REMAINING_CONTROLLER.json'
if state_path.exists(): raise SystemExit('Controller already invoked; inspect original receipts before any continuation.')
state={'schema':'P196_NATIVE_CASE_SEQUENCE_V1','status':'RUNNING','resource_policy':'Existing native driver limits unchanged; one case original at a time.','modules':names,'outcomes':[]}
state_path.write_text(json.dumps(state,indent=2)+'\n')
for name in names:
    run=ROOT/'native'/('eighth_'+name.replace('Terminal0FiveEighth','').lower()+'_first')
    if run.exists():raise SystemExit('Refusing an existing original '+str(run))
    cmd=[sys.executable,str(ROOT.parent/'native_compile_once.py'),'--source-root',str(SRC/'source'),
         '--module','P196.W20ScalarT240.'+name,'--sha256',pins[name]['sha256'],'--run-root',str(run),
         '--objects',str(ROOT.parent/'checkpoint235/native/objects')]
    proc=subprocess.run(cmd,cwd=WORK,text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    receipt=json.loads((run/'RECEIPT.json').read_text()) if (run/'RECEIPT.json').exists() else {'status':'DRIVER_FAILED','stderr':proc.stderr}
    outcome={'module':name,'source_git_blob':pins[name]['git_blob'],'status':receipt['status'],
             'elapsed_seconds':receipt.get('elapsed_seconds'),'receipt':str(run/'RECEIPT.json')}
    state['outcomes'].append(outcome);state_path.write_text(json.dumps(state,indent=2)+'\n')
    print(json.dumps(outcome),flush=True)
    if receipt['status']!='PASS':
        state['status']='STOPPED_AT_REJECTED_ORIGINAL';state_path.write_text(json.dumps(state,indent=2)+'\n')
        print(proc.stdout[-8000:],flush=True);sys.exit(1)
state['status']='PASS_ALL_ORIGINALS';state_path.write_text(json.dumps(state,indent=2)+'\n')
print(json.dumps({'status':state['status'],'accepted':len(state['outcomes'])}),flush=True)
