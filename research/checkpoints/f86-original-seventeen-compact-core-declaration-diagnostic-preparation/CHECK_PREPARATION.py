from pathlib import Path
from decimal import Decimal
import ast,hashlib,json,re
root=Path(__file__).resolve().parent
j=lambda n:json.loads((root/n).read_text())
rows=[]
def ck(n,a,b=True):rows.append({'name':n,'passed':a==b,'actual':a,'expected':b})
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
inv=j('MARKER_STRIPPING_INVERSE.json');plan=j('DIAGNOSTIC_PREPARATION.json');h=j('PRIOR_ATTEMPT_HISTORY.json');inputs=j('INPUT_BINDINGS.json')
old=(root/'reference/Original17CheckedExitWitnessPorts.lean').read_text();s=(root/'source/Original17CheckedExitWitnessPorts.lean').read_text();r=(root/'RUN_DIAGNOSTIC.py').read_text();tree=ast.parse(r)
ck('original_e252',pin(old.encode()),{'bytes':174793,'sha256':'696982617d7dbf09736fb99f5faef6055d14d98275c236c9d2628966ca0f930e','git_blob_sha1':'6ce50a0e37b40d450967f9e82d3ca9a789460eba','mode':'100644'})
ck('effective_source',pin(s.encode()),inv['instrumented']);recovered=s
for m in inv['markers']:
 ck('unique:'+m['id'],recovered.count(m['inserted_text']),1);recovered=recovered.replace(m['inserted_text'],'',1)
ck('exact_inverse',recovered.encode()==old.encode());ck('markers46',len(inv['markers']),46)
ck('unique_marker_paths',len({m['path'] for m in inv['markers']}),46)
ck('marker_directory',all(Path(m['path']).parent==root/'markers' for m in inv['markers']))
ck('declaration_counts',[len(inv[k]) for k in ['private_theorems','abbreviations','public_theorems']],[3,11,5])
for m in inv['markers']:
 if m['kind']=='before_declaration':ck('boundary:'+m['name'],bool(re.match(r'(?:private theorem|abbrev|theorem) '+re.escape(m['name'])+r'\b',old[m['original_character_offset']:])))
ck('same_imports',re.findall(r'^import [^\n]+',s,re.M),re.findall(r'^import [^\n]+',old,re.M))
ck('same_axiom_queries',re.findall(r'^#print axioms ([^\s]+)',s,re.M),re.findall(r'^#print axioms ([^\s]+)',old,re.M))
ck('one_popen',sum(isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and isinstance(n.func.value,ast.Name) and n.func.value.id=='subprocess' and n.func.attr=='Popen' for n in ast.walk(tree)),1)
ck('no_shell','shell=True' in r,False);ck('no_replay','[str(checker)' in r,False)
ck('one_authorized_process',"authority['new_processes_allowed']==1" in r)
ck('fence2',"authority['fence']==2" in r and "authority['task']['fence']==2" in r)
ck('cpu1',"os.sched_setaffinity(0,{1})" in r);ck('cpu60',"resource.setrlimit(resource.RLIMIT_CPU,(60,60))" in r)
ck('input_map_pin',pin((root/'INPUT_BINDINGS.json').read_bytes()),{'bytes':738912,'sha256':'e4fa62f88d3ddf5c098202416616500c5c4b07781287cd55ecc63560f0ab7460','git_blob_sha1':'9a270d49ec79612f4ab4f56cbdea364c35d485a3','mode':'100644'})
ck('counts',[len(inputs['objects']),sum(x['kind']=='standard' for x in inputs['runtime_and_standard']),sum(x['kind']!='standard' for x in inputs['runtime_and_standard']),len(inputs['sources'])],[228,1471,5,4])
ck('same_search',plan['search_path'],inputs['search_path']);ck('same_core',inputs['sources']['core']['binding'],inv['original'])
ck('no_rebuild',plan['objects_rebuilt'],0);ck('no_optimization',plan['source_optimizations'],0)
ck('prior',h['prior_consumed_seconds'],'724.066324343997596');ck('remaining',h['remaining_seconds'],'475.933675656002404')
ck('budget_total',str(Decimal(h['prior_consumed_seconds'])+Decimal(h['remaining_seconds'])),'1200.000000000000000')
ck('no_reset',h['reset'],False);ck('disabled',j('DISABLED_AUTHORITY.json')['native_enabled'],False)
ck('template_disabled',j('ROOT_AUTHORIZATION_TEMPLATE.json')['native_enabled'],False);ck('template_fence2',j('ROOT_AUTHORIZATION_TEMPLATE.json')['fence'],2)
for name in ['ROOT_DIAGNOSTIC_AUTHORIZATION.json','DIAGNOSTIC_RESULT.json','markers','diagnostic_object']:ck('absent:'+name,(root/name).exists(),False)
delta=j('FENCE2_PREPARATION_AUTHORITY_DELTA.json');before=r
for op in reversed(delta['runner_operations']):
 ck('fence_inverse_unique:'+op['replacement'],before.count(op['replacement']),1);before=before.replace(op['replacement'],op['old'],1)
ck('fence_inverse',before,(root/'history/FENCE1_RUN_DIAGNOSTIC.py.txt').read_text())
ck('no_downstream',plan['downstream_launches'],0);ck('no_acceptance',plan['diagnostic_object_acceptance'],False)
report={'schema':1,'status':'PASS_DISABLED_DIAGNOSTIC_PREPARATION' if all(x['passed'] for x in rows) else 'FAIL_DISABLED_DIAGNOSTIC_PREPARATION','checks':len(rows),'failures':sum(not x['passed'] for x in rows),'records':rows,'native_executions':0,'input_objects_rebuilt':0}
(root/'PREPARATION_DATA_REPORT.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':report['checks'],'failures':report['failures'],'failed':[x for x in rows if not x['passed']]}))
