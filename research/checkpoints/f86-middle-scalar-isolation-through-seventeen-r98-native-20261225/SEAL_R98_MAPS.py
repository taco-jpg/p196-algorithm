from pathlib import Path
import hashlib,json,shutil
HERE=Path(__file__).resolve().parent;P=HERE/'packet';REPORT='R98_CURRENT_DATA_CHECKS.json'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def js(n,v):(P/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def read(n):return json.loads((P/n).read_bytes())
for n in ['BUILD_R98_GATE.py','SEAL_R98_MAPS.py','R98_CURRENT_DATA_CHECKER.py']:shutil.copyfile(HERE/n,P/n)
if not (P/REPORT).exists():js(REPORT,{'status':'PENDING_CURRENT_AUTHOR_DATA'})
if not (P/'R98_CURRENT_DATA_INPUT_RECIPE.json').exists():js('R98_CURRENT_DATA_INPUT_RECIPE.json',{})
names=sorted(p.relative_to(P).as_posix() for p in P.rglob('*') if p.is_file())
js('R98_CURRENT_DATA_INPUT_RECIPE.json',{'schema':1,'command':'python3 R98_CURRENT_DATA_CHECKER.py PACKET REPORT.json','entry':'verify(root)',
    'ordered_complete_text_inputs':[n for n in names if n!=REPORT],
    'self_report_rule':'The report is excluded from its own hash predicates; final pins and whole publication readback bind its saved bytes.',
    'historical_suites_rerun':False,'project_code_execution':False,'native_execution':False})
excluded=['gate_pins.json','BODY_BINDINGS.json',REPORT]
js('BODY_BINDINGS.json',{'schema':1,'files':{n:fp((P/n).read_bytes()) for n in names if n not in excluded},'exclusions':excluded})
pins=read('history/r92_gate/gate_pins.json');claim=read('ACTUAL_NATIVE_CLAIM.json');issue=read('issuance/PREPARATION_ISSUANCE.json')
pins.update(enabled=False,native_task=claim['taskId'],native_task_fence=claim['fence'],proposed_branch=issue['branch'],proposed_workflow=issue['workflow_path'],targets=read('TARGETS.json')['targets'])
pins['activation_blockers']=['Genuine current scalar-isolation R98 controls and original-context approval pending.','Root must authenticate current live fence1 and unused distinct route before its sole first push.']
pins['files']={n:fp((P/n).read_bytes())['sha256'] for n in names if n!='gate_pins.json'}
pins['control_review']={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':pins['files']['INDEPENDENT_CONTROL_REVIEW.json']}
js('gate_pins.json',pins)
rows=[{'path':n,**fp((P/n).read_bytes())} for n in names]
(HERE/'R98_GATE_ROWS.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps({'files':len(rows),'pins':len(pins['files']),'immutable':len(pins['files'])-1,'code':len(pins['code_paths']),'pins_binding':fp((P/'gate_pins.json').read_bytes())},indent=2))
