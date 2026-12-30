from pathlib import Path
import json,subprocess,sys,time
ROOT=Path(__file__).resolve().parent
WORK=ROOT.parent.parent
pins=json.loads((ROOT/'EIGHTH_SPLIT_PINS.json').read_text())
names=['Terminal0FiveEighthCase16_2','Terminal0FiveEighthCase16_11']
names += [n for n in pins if 'Case' in n and n not in names]
state_path=ROOT/'native/EIGHTH_CASE_CONTROLLER.json'
if state_path.exists(): raise SystemExit('Controller already invoked; inspect original receipts before any continuation.')
state={'schema':'P196_NATIVE_CASE_SEQUENCE_V1','status':'RUNNING','resource_policy':'Existing native driver limits unchanged; one case original at a time.','modules':names,'outcomes':[]}
state_path.write_text(json.dumps(state,indent=2)+'\n')
for name in names:
    run=ROOT/'native'/('eighth_case_'+name.split('Case',1)[1]+'_first')
    if run.exists():raise SystemExit('Refusing an existing original '+str(run))
    cmd=[sys.executable,str(ROOT.parent/'native_compile_once.py'),'--source-root',str(ROOT/'source'),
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
