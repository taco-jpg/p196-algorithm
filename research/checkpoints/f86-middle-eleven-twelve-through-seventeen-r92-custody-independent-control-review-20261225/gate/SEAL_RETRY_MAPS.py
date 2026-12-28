from pathlib import Path
import hashlib,json,shutil
ROOT=Path(__file__).resolve().parent;P=ROOT/'retry_gate'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def js(n,v):(P/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def read(n):return json.loads((P/n).read_bytes())
shutil.copyfile(ROOT/'BUILD_RETRY_GATE.py',P/'BUILD_RETRY_GATE.py')
shutil.copyfile(Path(__file__),P/'SEAL_RETRY_MAPS.py')
names=['ACTUAL_NATIVE_CLAIM.json','CONTROLLER_COMPOSITION.json','WORKFLOW_DELTA.json','CONTROL_REVIEW_REQUIREMENTS.json','FINALIZATION_CONTRACT.json','CURRENT_SCOPE_AND_PROVENANCE.json','ORIGINAL_ACQUISITION_LEDGER.json','ORIGINAL_INPUT_API_CONTRACT.json','README.json']
js('CURRENT_CONFIG_DELTA.json',{'schema':1,'files':{n:{'before_file':'history/first_gate/'+n,'before':fp((P/'history/first_gate'/n).read_bytes()),'after':fp((P/n).read_bytes())} for n in names},'derived_maps':['BODY_BINDINGS.json','gate_pins.json'],'inverse_method':'Replace each listed current body with its complete exact before_file. Controller and workflow have separate counted literal inverses. Derived complete maps are reconstructed from exact current or historical file sets.'})
for n in ['CURRENT_RETRY_DATA_CHECKS.json','CURRENT_RETRY_DATA_INPUT_RECIPE.json']:
 if not (P/n).exists():js(n,{'status':'PENDING_AUTHOR_DATA_SEAL'})
allnames=sorted(str(p.relative_to(P)) for p in P.rglob('*') if p.is_file())
js('CURRENT_RETRY_DATA_INPUT_RECIPE.json',{'schema':1,'command':'python3 CURRENT_RETRY_DATA_CHECKER.py PACKET REPORT.json','entry':'verify(root)','ordered_complete_text_inputs':[n for n in allnames if n!='CURRENT_RETRY_DATA_CHECKS.json'],'self_report_rule':'Report hash is excluded from its own predicates; final whole pins include the exact sealed report. All other actual files are checked.','prior_suites_rerun':False,'controller_execution':False})
excluded=['gate_pins.json','BODY_BINDINGS.json','CURRENT_RETRY_DATA_CHECKS.json']
js('BODY_BINDINGS.json',{'schema':1,'files':{n:fp((P/n).read_bytes()) for n in allnames if n not in excluded},'exclusions':excluded})
pins=read('history/first_gate/gate_pins.json');claim=read('ACTUAL_NATIVE_CLAIM.json');issue=read('repair/issuance/REPAIR_SCOPE_AND_HISTORY.json')
pins.update(enabled=False,native_task=claim['taskId'],native_task_fence=claim['fence'],proposed_branch=issue['branch'],proposed_workflow=issue['workflow'])
pins['activation_blockers']=['Genuine current R92 custody repair controls and original-code/context approval pending.','Root must authenticate current live fence1 and unused retry route before its sole first push.']
pins['files']={n:fp((P/n).read_bytes())['sha256'] for n in allnames if n!='gate_pins.json'}
pins['control_review']={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':pins['files']['INDEPENDENT_CONTROL_REVIEW.json']}
js('gate_pins.json',pins)
rows=[{'path':n,**fp((P/n).read_bytes())} for n in allnames]
(ROOT/'RETRY_GATE_ROWS.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps({'files':len(rows),'pins':len(pins['files']),'immutable':len(pins['files'])-1,'code':len(pins['code_paths']),'pins_binding':fp((P/'gate_pins.json').read_bytes())},indent=2))
