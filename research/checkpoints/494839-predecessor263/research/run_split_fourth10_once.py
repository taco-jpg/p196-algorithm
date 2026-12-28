from pathlib import Path
import json,subprocess,sys
ROOT=Path(__file__).resolve().parent
STATE=ROOT/'native/FOURTH10_CONTROLLER.json'
if STATE.exists():raise SystemExit('Controller already exists. Preserve originals; do not restart.')
STATE.parent.mkdir(parents=True,exist_ok=True)
jobs=json.loads((ROOT/'FOURTH10_JOBS.json').read_text())
state={'status':'ACTIVE','jobs':jobs,'completed':[]}
def save():
    tmp=STATE.with_suffix('.tmp');tmp.write_text(json.dumps(state,indent=2)+'\n');tmp.replace(STATE)
save()
for job in jobs:
    run=ROOT/'native'/job['run_name']
    assert not (run/'RECEIPT.json').exists(),run
    state['current']=job;save()
    cmd=[sys.executable,str(ROOT.parent/'native_compile_once.py'),'--source-root',str(ROOT/'source'),'--module',job['module'],'--sha256',job['sha256'],'--run-root',str(run),'--objects',str(ROOT.parent/'checkpoint235/native/objects')]
    p=subprocess.run(cmd,capture_output=True,text=True)
    receipt=json.loads((run/'RECEIPT.json').read_text()) if (run/'RECEIPT.json').exists() else {'status':'DRIVER_FAILURE','exit_code':p.returncode}
    state['completed'].append({'job':job,'receipt':receipt});save()
    print(json.dumps({'module':job['module'],'status':receipt['status'],'seconds':receipt.get('elapsed_seconds'),'audits':receipt.get('axiom_prints')}),flush=True)
    if receipt['status']!='PASS':
        state['status']='STOPPED_AT_REJECTED_ORIGINAL';state['driver_stdout']=p.stdout;state['driver_stderr']=p.stderr;save();raise SystemExit(1)
state['status']='PASS_ALL_ORIGINALS';state.pop('current',None);save()
print(json.dumps({'status':state['status'],'accepted':len(state['completed'])}),flush=True)
