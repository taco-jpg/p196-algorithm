from pathlib import Path
import json,hashlib
P=Path('/workspace/scratch/41adaf5a294f/profile_transition_image/numeric_source_preparation_0001')
OUT=Path('/workspace/scratch/41adaf5a294f/profile_transition_image/independent_numeric_review_29033647')
rows=json.loads((OUT/'remote_files.json').read_text())
checks=[]
def need(value,label):
 checks.append({'label':label,'pass':bool(value)})
 if not value:raise RuntimeError(label)
def h(b):return hashlib.sha256(b).hexdigest()
def g(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for row in rows:
 b=(P/row['path']).read_bytes()
 need(len(b)==row['bytes'] and g(b)==row['git_blob'],'remote identity '+row['path'])
s=(P/'profile_transition_image_adapter.py').read_text()
parent=(P/'references/profile_rc_route_projection_adapter.py.txt').read_text()
d=json.loads((P/'preflight_derivation.json').read_text())
need(h(s.encode())==d['derived_source_sha256']=='47a5e27eaa5cfcc5c8dac3ec0f7278b874741581b21de4089aebcf9f10eba060','new exact source')
need(h(parent.encode())==d['parent_sha256']=='878d3134d941b736e5ac48e5f9525bb14cc1b62098b3c89a002b665b9afb244b','exact accepted parent')
old=parent[parent.index('    n = learner.k',parent.index('def add_profile_rc_route_projection')):parent.index('\n    positives = {}',parent.index('def add_profile_rc_route_projection'))]
new=s[s.index('    n = learner.k',s.index('def add_profile_transition_image')):s.index('\n    require(all(type(out)',s.index('def add_profile_transition_image'))]
derived=old
for e in d['exact_operations']:
 need(derived.count(e['old'])==e['count'],'preflight exact occurrence '+e['old'])
 derived=derived.replace(e['old'],e['new'])
need(derived==new,'five-edit exact forward')
inverse=new
for e in reversed(d['exact_operations']):
 need(inverse.count(e['new'])==e['count'],'preflight inverse occurrence '+e['new'])
 inverse=inverse.replace(e['new'],e['old'])
need(inverse==old,'five-edit exact inverse')
need("def add_profile_transition_image(learner, vendor_dir, table_path, *, closure_record):" in s,'keyword-only full closure record')
need("canonical(closure_record) == canonical(narrow.expected_profile_record(n))" in s,'full unchanged record')
need(s.index('old_items = tuple(pool.items())')<s.index('learner._profile_transition_image_started = True')<s.index('value = learner.ids.id(key)')<s.index('learner.clause(clause)'),'preflight then irreversible start before any mutation')
for fragment in ["len(d_ids) == 19*n*n","(a, letter, p) in d_ids","len(z_ids) == 248*n*n","value == before+offset","learner.ids.obj(value) == key","all(pool.get(key) == value for key, value in old_items)","[-d_ids[(a, letter, p)], image]","[-image]+[d_ids[(a, letter, p)] for a in range(n)]","[-rc_ids[(target, p, p2)]]+images","[-z_ids[(sources, out, a, p2)], image_ids[(out, p2)]]","if target == 0:","actual_Lean_gate_required_before_dispatch=True","lean_theorem_asserted_by_this_program=False"]:
 need(fragment in s,'reviewed semantic guard '+fragment)
need(s.count('learner.cnf')==2 and s.count('len(learner.cnf)')==2,'old CNF only length inspected')
need(s.index("learner._profile_transition_image_applied = True")>s.index("'Image emission changed the original or newly allocated ID map'"),'applied only after all postconditions')
for n,c,l,v in [(20,117580,256780,380),(36,380412,831420,684)]:
 need(19*n*n+19*n+26*n*n+248*n*n==c,'independent clause arithmetic '+str(n))
 need(38*n*n+19*n*(n+1)+(26+62)*n*n+496*n*n==l,'independent literal arithmetic '+str(n))
 need(19*n==v,'independent fresh-variable arithmetic '+str(n))
result={'status':'PASS_SOURCE_METADATA_AND_EXACT_DELTA','subject_commit':'29033647f839b854d46b1dc75211d37d2931a18f','check_count':len(checks),'checks':checks,'remote_source_files':len(rows),'source_import_calls':0,'adapter_calls':0,'old_controls_calls':0,'census_calls':0,'proof_calls':0,'solver_calls':0}
with (OUT/'static_checks.json').open('x') as f:json.dump(result,f,indent=2);f.write('\n')
print(json.dumps({k:v for k,v in result.items() if k!='checks'}))
