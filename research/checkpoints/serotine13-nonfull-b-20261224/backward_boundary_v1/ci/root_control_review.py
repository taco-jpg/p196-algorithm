from pathlib import Path
import ast,hashlib,json,re,tarfile,zipfile

p=Path(__file__).resolve().parents[1];g=p/'gate'
sha=lambda b:hashlib.sha256(b).hexdigest()
pins=json.loads((g/'pins.json').read_text())
assert sha((g/'pins.json').read_bytes())=='948da14ebdea9896d5f12d5da825d7b44f56fb3fec4f194a59c9ea7073e23e79'
assert pins['preparation_hold'] is True
assert pins['module_count']==len(pins['modules'])==15
assert sum(len(r['audited_endpoints']) for r in pins['modules'])==35
assert pins['resource_limits']=={'address_space_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'kernel_processes':1}
assert len(pins['prepared_files'])==353
for name,h in pins['prepared_files'].items():assert sha((g/name).read_bytes())==h,name
manifest=json.loads((p/'ci/MANIFEST.json').read_text())
assert sha((p/'ci/MANIFEST.json').read_bytes())=='3a13147741db9d7774ba23fd09864743897cc10ee475ce848650b8f7e5227e13'
assert sha((p/'packet.tar.gz').read_bytes())=='8eddcf2a4ca1c76d174e4052448ccfd8b44be8bc9c7a5ad53819d4bdcbba0780'
assert (p/'packet.tar.gz').stat().st_size==1156452
with tarfile.open(p/'packet.tar.gz','r:gz') as t:
    members=t.getmembers()
    assert len(members)==len({m.name for m in members})==355
    assert all(m.isfile() and not Path(m.name).is_absolute() and '..' not in Path(m.name).parts for m in members)
    assert {m.name for m in members}=={r['path'] for r in manifest['files']}|{'MANIFEST.json'}
    for row in manifest['files']:
        b=t.extractfile(row['path']).read()
        assert len(b)==row['bytes'] and sha(b)==row['sha256']
        assert b==(g/row['path']).read_bytes()==(p/'archive_packet'/row['path']).read_bytes()
    assert t.extractfile('MANIFEST.json').read()==(p/'ci/MANIFEST.json').read_bytes()
execution=json.loads((p/'ci/archive_preflight_execution.json').read_text())
pre=json.loads((p/'ci/archive_preflight/receipt.json').read_text())
assert execution['exit']==0 and execution['proof_native_processes']==0
assert '--validate-only' in execution['command'] and execution['cwd']==str(p/'archive_packet')
assert pre['status']=='SOURCE_PREFLIGHT_ONLY_NO_NATIVE' and pre['native_processes_started']==0
assert pre['exact_transitive_dependency_count']==186 and pre['preparation_hold'] is True
assert pre['pins_sha256']==sha((g/'pins.json').read_bytes())
old=(g/'prior_sharp_acceptance/frozen_packet/runner.py').read_bytes()
assert sha(old)=='15e31a272b91867be3cab838e41dd32145d4ef05cb99e035784da98f03fcaf63'
new=(g/'runner.py').read_bytes()
assert sha(new)=='249c8d899903d5bbdd88c564f6a811835550f8611f138449ed513cb31db1e0c0'
ot,nt=ast.parse(old),ast.parse(new)
def defs(tree):
    top={x.name:x for x in tree.body if isinstance(x,ast.FunctionDef)}
    gate=next(x for x in tree.body if isinstance(x,ast.ClassDef) and x.name=='Gate')
    return top,{x.name:x for x in gate.body if isinstance(x,ast.FunctionDef)}
oa,om=defs(ot);na,nm=defs(nt)
assert set(oa)==set(na) and set(om)==set(nm)
for name in oa:assert ast.dump(oa[name])==ast.dump(na[name]),name
unchanged=[]
for name in om:
    if name not in {'preflight','check_closure','verify_candidates'}:
        assert ast.dump(om[name])==ast.dump(nm[name]),name;unchanged.append(name)
assert len(unchanged)==9
old_loop=[x for x in ast.walk(om['verify_candidates']) if isinstance(x,ast.For) and ast.unparse(x.target)=='(index, row)']
new_loop=[x for x in ast.walk(nm['verify_candidates']) if isinstance(x,ast.For) and ast.unparse(x.target)=='(index, row)']
assert len(old_loop)==len(new_loop)==1 and ast.dump(old_loop[0])==ast.dump(new_loop[0])
with zipfile.ZipFile(p.parent/'nonfull_b_sharp_continuation_run51707712817/artifact17818100721.zip') as z:
    original=json.loads(z.read('pins.json'))
    helpers=['accepted_fourteenth_prefixes.py','accepted_objects.py','accepted_phase.py','center_continuation.py','memory_continuation.py','prior_compile_replay.py','runtime_reuse.py','sharp_context.py']
    for name in helpers:assert z.read('frozen_packet/'+name)==(g/name).read_bytes(),name
    a=z.read('frozen_packet/accepted_research.py').decode()
    assert a.replace("== 80, 'exact80 accepted research objects'","== 82, 'exact82 accepted research objects'").replace("['prior_compilations_reused'] = 80","['prior_compilations_reused'] = 82")==(g/'accepted_research.py').read_text()
    s=z.read('frozen_packet/sharp_continuation.py').decode()
    assert s.replace('self.p[','reference[').replace('    def check_prior_sharp_failure(self):\n','    def check_prior_sharp_failure(self):\n        reference = self.backward_original_pins\n',1)==(g/'sharp_continuation.py').read_text()
    assert original['dependencies']==pins['dependencies']
    assert original['runtime']==pins['runtime'] and original['toolchain']==pins['toolchain']
context=(g/'backward_context.py').read_bytes()
assert sha(context)=='8ecf90524b0de57e51e4faf2c7f874a643c696a590537aed0ef10a13f325a6a5'
ct=ast.parse(context)
cl=next(x for x in ct.body if isinstance(x,ast.ClassDef))
assert [x.name for x in cl.body if isinstance(x,ast.FunctionDef)]==['check_prior_sharp_acceptance']
def imports(s):
    return [v for line in re.findall(r'^import[ \t]+([^\r\n]+)',s,re.M) for v in line.split()]
targets={r['module'] for r in pins['modules']}
deps=pins['dependencies']
other=pins['accepted_research_modules']+pins['accepted_phase_modules']+[pins['accepted_sharp_guard_module']]+pins['accepted_fourteenth_prefix_modules']
external={r['module'] for r in deps+other}
assert len(external)==len(deps+other)==186 and not targets&external
graph={r['module']:r['imports'] for r in deps}
for row in other+pins['modules']:
    graph[row['module']]=imports((g/row['source_file']).read_text())
seen=set()
def visit(module):
    if module in seen:return
    if module not in graph:
        assert module in {'Std','Lean','Init'} or module.startswith(('Std.','Lean.','Init.')),module
        return
    seen.add(module)
    for child in graph[module]:visit(child)
for module in targets:visit(module)
assert seen==targets|external
for row in pins['modules']:
    source=(g/row['source_file']).read_bytes();audit=(g/row['audit_file']).read_bytes()
    assert sha(source)==row['source_sha256'] and sha(audit)==row['audit_sha256']
    assert len(source)==row['source_bytes'] and len(audit)==row['audit_bytes']
    names=re.findall(r'^#print axioms (\S+)\s*$',audit.decode(),re.M)
    assert names==row['audited_endpoints'] and len(re.findall(r'^example\b',audit.decode(),re.M))==len(names)
    code=re.sub(r'/\-[\s\S]*?\-/','',source.decode());code=re.sub(r'--[^\n]*','',code)
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',code)
expected_changes={'BThirteenthActualBackwardBoundary':'36034dfc740876d332d0aac3376b2a3981b0c539fa62ba5c75c0b6938aa70b78','BThirteenthActualBackwardZero':'4344bf6a8ce08a0e76e25319cc66735f4765da4736a945cd795f302635ff48a4','BThirteenthActualZeroWord':'b70bc1b78578808cc7259cf62a512166cc2d6ad5d605929cd9275c36b6d0dc6e','BThirteenthEmptySuffix':'89de6481656ee247686aab207b0e3d6654d3fa74ef2f127910f8b87b517f9954','BThirteenthTwoEmptySuffixes':'87e5648459fe30db35cc34f983c9c0b732daf1198917b86f22b13d7e336236e0'}
for stem,h in expected_changes.items():assert next(r for r in pins['modules'] if r['module']=='P196Research13.'+stem)['source_sha256']==h
out={'status':'HELD_FIFTEEN_MODULE_CONTROLLER_INDEPENDENT_REVIEW_PASSED','candidate_modules':15,'full_endpoints':35,'exact_accepted_closure':186,'archive_members_rehashed':355,'prepared_inputs_rehashed':353,'unchanged_top_level_functions':len(oa),'unchanged_methods':unchanged,'full_per_target_native_loop_unchanged':True,'new_context_sha256':sha(context),'runner_sha256':sha(new),'pins_sha256':sha((g/'pins.json').read_bytes()),'actual_extracted_preflight_exit':execution['exit'],'native_processes':0,'claims':'Source/controller review only; all mathematical targets remain native pending.'}
f=p/'ci/root_control_review.json';f.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'sha256':sha(f.read_bytes()),'native':0}))
