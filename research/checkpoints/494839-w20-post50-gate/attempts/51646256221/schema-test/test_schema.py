import ast, collections, copy, hashlib, json, pathlib, time
p=pathlib.Path(__file__).parent
t=time.monotonic()
s=(p/"gate.py").read_text()
d=json.loads((p/"guard-delta.json").read_text())
h=lambda b:hashlib.sha256(b).hexdigest()
assert h(s.encode())=="3dd296f0ca5655848baf9821e2b6cf484535932d9111ef4a4fa24add4a05751d"
assert s.count(d["after"])==1
assert h(s.replace(d["after"],d["before"]).encode())=="dc44b62c7c6cad32b76f7cc7b9cc60924a9556fc9570b48bfea9f22692cdb8c8"
f=next(n for n in ast.parse(s).body if isinstance(n,ast.FunctionDef) and n.name=="settings")
loops=[n for n in f.body if isinstance(n,ast.For) and isinstance(n.target,ast.Tuple) and [x.id for x in n.target.elts]==["name","project"]]
assert len(loops)==1
w=ast.parse("def validate(cfg):\n pass")
w.body[0].body=[copy.deepcopy(loops[0])]
def require(ok,message):
    if not ok:raise ValueError(message)
ns={"require":require}
exec(compile(ast.fix_missing_locations(w),"<exact-settings-loop>","exec"),ns)
can={"collections":collections}
canonical=(p/"audit_batches.py").read_text()
exec(compile(ast.parse(canonical),"<canonical-audit-batches>","exec"),can)
projects=json.loads((p/"projects.json").read_text())
ns["validate"]({"projects":projects})
rows=[]
for name,project in projects.items():
    batches=can["audit_batches"](project)
    es=[e for endpoints in batches.values() for e in endpoints]
    assert len(es)==len(set(es))==len(project["endpoints"])
    assert set(es)==set(project["endpoints"])
    assert all(set(ms)<=set(project["modules"]) for ms in batches)
    rows.append({"project":name,"endpoints":len(es),"explicit_map":bool(project.get("endpoint_modules"))})
assert len(rows)==13 and sum(x["endpoints"] for x in rows)==70
assert sum(not x["explicit_map"] for x in rows)==6
mapped=next(n for n,x in projects.items() if x.get("endpoint_modules") and len(x["endpoint_modules"])>1)
fallback=next(n for n,x in projects.items() if not x.get("endpoint_modules"))
cases=[
("wrong id",mapped,lambda x:x.update(id="Wrong")),
("missing mapped endpoint",mapped,lambda x:x["endpoint_modules"].pop(next(iter(x["endpoint_modules"])))),
("mapped outside project",mapped,lambda x:x["endpoint_modules"].update({next(iter(x["endpoint_modules"])):"Other.Module"})),
("bad map type",mapped,lambda x:x.update(endpoint_modules="invalid")),
("empty fallback roots",fallback,lambda x:x.update(roots=[])),
("outside fallback roots",fallback,lambda x:x.update(roots=["Other.Module"]))]
rejected=[]
for label,name,change in cases:
    x=copy.deepcopy(projects[name]);change(x)
    try:ns["validate"]({"projects":{name:x}})
    except ValueError:rejected.append(label)
    else:raise AssertionError(label)
result={"schema":"p196-optional-endpoint-map-compatibility-test-v1","status":"passed",
"actual_input_blob":"bd618c6bf990a94f79650c4ad57b3c6c93b00f85",
"gate_sha256":h(s.encode()),"canonical_function_sha256":h(canonical.encode()),
"actual_projects":rows,"projects":13,"endpoints":70,"omitted_map_cases":6,
"negative_cases_rejected":rejected,"elapsed_seconds":time.monotonic()-t,
"full_gate_executed":False,"workflow23_fixtures_reexecuted":False,
"lean_compiler_checker_calls":[],"cache_or_ledger_writes":False}
(p/"RESULT.json").write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
print(json.dumps(result,sort_keys=True))
