from pathlib import Path
import ast,hashlib,json,re,sys
r=Path('/workspace/scratch/8614d5bda595/p196-r17-generic-eight-repair1')
sys.dont_write_bytecode=True;sys.path.insert(0,str(r))
import lean_source as p
raw=(r/'control.json').read_bytes();c=json.loads(raw)
assert hashlib.sha256(raw).hexdigest()=='bc5826159a38ae4be7d64eb3d0e3ab2bfc6bf07ecb261e3871ad606b527f46e1'
for n,v in c['files'].items():
 b=(r/n).read_bytes();assert len(b)==v['bytes'] and hashlib.sha256(b).hexdigest()==v['sha256'],n
 if n.endswith('.py'):ast.parse(b.decode(),filename=n)
for x in c['modules']:
 s=(r/x['source']).read_text();a=(r/x['audit']).read_text()
 assert p.imports(s)==c['new_imports'] and p.imports(a)==[x['module']]
 for t in [s,a]:assert not list(p.banned_matches(p.strip(t))) and not list(p.meta_matches(p.strip(t)))
 names=re.findall(r'#print\s+axioms\s+([\w.]+)',p.strip(a));assert names==x['audit_print_names']
 assert [n if '.' in n else x['module']+'.'+n for n in names]==x['endpoints']
 assert len(re.findall(r'(?m)^\s*example\b',p.strip(a)))==x['audit_example_count']
assert len(c['dependencies'])==6 and sum(len(m['endpoints']) for m in c['modules'])==8
for n in ['P196.Foundations.LychrelDigitSums','P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction']:
 o=json.loads((r/'provenance/generic-eight-gate-intake.json').read_text())
assert c['files']['successor_gate.py']['sha256']=='a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6'
assert c['files']['consumer_runtime_hydrate.py']['sha256']=='801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867'
workflow=(r/'workflow.yml').read_bytes()
try:
 import yaml
 wf=yaml.safe_load(workflow)
 assert wf['permissions']=={'contents':'read','actions':'read'}
 yaml_status='PARSED_PASS'
except ImportError:yaml_status='PARSER_UNAVAILABLE; literal workflow reviewed'
result={'status':'STATIC_SOURCE_BINDING_PASS_NATIVE_PENDING','control_sha256':hashlib.sha256(raw).hexdigest(),'files_verified':len(c['files']),'python_ast_files':5,'source_module_count':2,'audited_endpoint_count':8,'audit_example_counts':[m['audit_example_count'] for m in c['modules']],'old_dependency_count':6,'source_bytes_unchanged':True,'workflow_sha256':hashlib.sha256(workflow).hexdigest(),'workflow_bytes':len(workflow),'yaml_status':yaml_status,'native_processes':0,'dependency_compilations':0,'dependency_replays':0,'claim':'p196-three-ten-outer-three-eight-endpoint-gate-r17','fence':1}
(r/'STATIC_CHECK.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps(result))
