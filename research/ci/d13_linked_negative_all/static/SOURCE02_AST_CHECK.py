import ast,json,sys,textwrap,hashlib
p=json.loads(sys.argv[1])
checks=[]
for name in ('gate_old','gate_new','publisher_old','publisher_new'):
 ast.parse(p[name]); checks.append({'check':'AST '+name,'pass':True})
a=ast.parse(p['gate_old']);b=ast.parse(p['gate_new'])
old={n.name:ast.get_source_segment(p['gate_old'],n) for n in a.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
new={n.name:ast.get_source_segment(p['gate_new'],n) for n in b.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
for n in ('sha','utc','atomic','query','imports','run','audit_axioms','download_pinned_artifact','verify_input_files','run_targets','validate_plan'):
 assert n in old and old[n]==new[n],n
 checks.append({'check':'exact function '+n,'pass':True,'sha256':hashlib.sha256(new[n].encode()).hexdigest()})
for name in ('workflow_old','workflow_new'):
 x=p[name].split("python3 - <<'PY'\n",1)[1].split('\n          PY',1)[0]
 ast.parse(textwrap.dedent(x));checks.append({'check':'embedded preflight AST '+name,'pass':True})
print(json.dumps({'status':'PASS_PARSE_ONLY','checks':checks,'proof_calls':0,'helper_calls':0,'query_calls':0},indent=2))
