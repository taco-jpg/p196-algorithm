import ast,hashlib,json
from pathlib import Path
root=Path("/tmp/p196_d13_free_inlet_eight_source03_prepare")
old=Path('/tmp/p196_d13_free_inlet_eight_prepare')
H=lambda b:hashlib.sha256(b).hexdigest()
checks=[]
def ck(name,ok):
    assert ok,name
    checks.append({'name':name,'pass':True})
baseline=(old/'gate.py').read_text(); fresh=(root/'gate.py').read_text()
ck('baseline gate hash',H(baseline.encode())=="37ef0c288cd57d4c2d9aaaf24891ceb2ca9efb32f2ef648f0c914d5dde042c41")
ck('new gate hash',H(fresh.encode())=="abb61d9a9f0e2cf85f264ee7c75daf706cef466935b0ec98464fc5479cbe9355")
for file in [root/'gate.py',root/'publish_lane.py',old/'gate.py',old/'publisher.py']:
    ast.parse(file.read_text());ck('AST '+str(file),True)
def bodies(s):
    return {x.name:ast.get_source_segment(s,x) for x in ast.parse(s).body if isinstance(x,(ast.FunctionDef,ast.AsyncFunctionDef))}
a,b=bodies(baseline),bodies(fresh)
for name in ['sha','utc','atomic','query','imports','run','audit_axioms','download_pinned_artifact','verify_input_files','run_targets','validate_plan']:
    ck('unchanged function '+name,a[name]==b[name])
ck('gate exactly one source hash substitution',baseline.replace("dd6d7011a40eb6c420e7e3d135c3b9a33d6fb06d9d61006a38cb62a9cb59dfc4","3468255d6c330a8f51191cea4fdbc49e0ef60826c07a5417f4c5976944f33087")==fresh)
pub=(root/'publish_lane.py').read_text(); op=(old/'publisher.py').read_text()
ck('baseline publisher hash',H(op.encode())=="473d0fc044699ba185d85bb68827fa7fcb933ac5ce976b07fd6b8d7a8675560b")
ck('publisher branch-only change',op.replace("research/d13-free-inlet-eight-ci","research/d13-free-inlet-eight-source03-ci")==pub)
result={'schema':'p196-free-inlet-eight-source03-syntax-v1','status':'PASS','checks':checks,'proof_helper_or_controller_imports':0,'compiler_calls':0,'checker_calls':0,'query_calls':0}
raw=json.dumps(result,indent=2)+'\n'
(root/'SYNTAX_CHECKS.json').write_text(raw)
print(raw,end='')
