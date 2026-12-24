from pathlib import Path
import json,hashlib,re,sys,importlib.util
R=Path(__file__).resolve().parent;BASE=R.parent;OLD=BASE/'packet';NEW=R/'packet'
checks=[]
def h(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check(name,ok):
    checks.append({'check':name,'pass':bool(ok)})
    if not ok:raise AssertionError(name)
old_source=(OLD/'LengthTransport.lean.txt').read_text();new_source=(NEW/'LengthTransport.lean.txt').read_text()
inverse=json.loads((BASE/'repair-v2/INVERSE_DELTA.json').read_text())
restored=new_source
for i,e in enumerate(reversed(inverse['edits'])):
    check('unique inverse insertion '+str(i),restored.count(e['replacement'])==1)
    restored=restored.replace(e['replacement'],e['original'])
check('exact original source restored',restored.encode()==(OLD/'LengthTransport.lean.txt').read_bytes())
header=re.compile(r'(?ms)^(?:(?:private\s+)?theorem|def)\s+(\w+)\b(.*?)(?=:=)')
check('all15 complete declaration headers unchanged',header.findall(old_source)==header.findall(new_source) and len(header.findall(new_source))==15)
check('no prohibited producer token',not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b',new_source))
check('unchanged import lines',re.findall(r'(?m)^import .*$',old_source)==re.findall(r'(?m)^import .*$',new_source))
for name in ['LengthTransportImportedAudit.lean.txt','ImportedAudit.lean.txt','contracts.json','length_dependencies.py','base_gate.py','prior_reuse.py','runtime_inputs.py']:
    check('exact existing input '+name,(OLD/name).read_bytes()==(NEW/name).read_bytes())
a=json.loads((OLD/'manifest.json').read_text());b=json.loads((NEW/'manifest.json').read_text())
for k in a:
    if k not in ['target','controls','input_files','publication_parent','publication_parent_tree']:check('unchanged manifest '+k,a[k]==b[k])
check('only retry metadata added',set(b)-set(a)=={'retry'})
check('only source size SHA changed',dict(a['target'],sha256=b['target']['sha256'],bytes=b['target']['bytes'])==b['target'])
check('target12101 source4bb2',b['target']['bytes']==12101 and b['target']['sha256']=='4bb2d9bf614aa64927f0e7be98e56c9ddf9182d89902fe272acfc50794b232e8' and h(NEW/'LengthTransport.lean.txt')==b['target']['sha256'])
check('only gate control pin changed',dict(a['controls'],**{'gate.py':b['controls']['gate.py']})==b['controls'])
pin_names=['LengthTransport.lean.txt','README.md','RECOVERY_CONTEXT.json']
check('only three active input pins changed',dict(a['input_files'],**{n:b['input_files'][n] for n in pin_names})==b['input_files'])
for n,want in {**b['controls'],**b['input_files']}.items():check('active input bound '+n,h(NEW/n)==want)
gate=(NEW/'gate.py').read_text().replace(b['target']['sha256'],a['target']['sha256']).replace(b['publication_parent'],a['publication_parent'])
check('complete controller inverse exact',gate==(OLD/'gate.py').read_text())
workflow=(R/'workflow.yml.txt').read_text()
check('only two workflow manifest pins changed',workflow.count(h(NEW/'manifest.json'))==2 and workflow.replace(h(NEW/'manifest.json'),h(OLD/'manifest.json'))==(BASE/'workflow.yml.txt').read_text())
check('actual failed source is next parent',b['publication_parent']=='ba6b9eaffefaf09db30f087f1bfc8e9321a3922d' and b['publication_parent_tree']=='ef05c27648516c91c0752f6987acaa0852877367')
for x in b['retry']['evidence_files']:check('exact original failure/repair evidence '+x['path'],h(NEW/x['path'])==x['sha256'] and (NEW/x['path']).stat().st_size==x['bytes'])
sys.path.insert(0,str(NEW))
spec=importlib.util.spec_from_file_location('length4_retry_gate_review',NEW/'gate.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
m.validate_packet(b,NEW)
check('actual read-only controller validation succeeded',True)
review={'status':'PASS_ROOT_SOURCE_AND_NARROW_CONTROL_REVIEW_NATIVE_PENDING','checks_passed':len(checks),'checks':checks,'source_sha256':h(NEW/'LengthTransport.lean.txt'),'gate_sha256':h(NEW/'gate.py'),'manifest_sha256':h(NEW/'manifest.json'),'workflow_sha256':h(R/'workflow.yml.txt'),'parent':b['publication_parent'],'native_processes':0,'network_calls':0,'prior_failure_event':5336,'original_decimal_196_status':'UNDECIDED'}
(R/'ROOT_RETRY_REVIEW.json').write_text(json.dumps(review,indent=2)+'\n')
print(json.dumps({k:v for k,v in review.items() if k!='checks'},indent=2))
