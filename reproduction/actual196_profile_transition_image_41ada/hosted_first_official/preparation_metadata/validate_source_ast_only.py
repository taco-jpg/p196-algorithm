#!/usr/bin/env python3
"""Inspect syntax and literal metadata only; never import or invoke target programs."""
import ast
import hashlib
import json
from pathlib import Path
import operator

ROOT = Path('/tmp/p196_transition_image_official_source_e655')
pins = json.loads((ROOT / 'staged_source_pins.json').read_bytes())
checks = []
def need(value, label):
    checks.append({'check': label, 'pass': value is True})
    if value is not True:
        raise ValueError(label)
texts = {}
trees = {}
for name, pin in pins.items():
    raw = (ROOT / name).read_bytes()
    need(len(raw) == pin['bytes'] and hashlib.sha256(raw).hexdigest() == pin['sha256'], 'Exact staged bytes: ' + name)
    texts[name] = raw.decode()
    if name.endswith('.py') or name.endswith('.template'):
        trees[name] = ast.parse(raw, filename=name)
source = trees['freeze_actual_plan.py']
main = next(n for n in source.body if isinstance(n, ast.FunctionDef) and n.name == 'main')
env = {'Path': Path, '__file__': '/workspace/scratch/41adaf5a294f/profile_transition_image/first_compile/official_gate/freeze_actual_plan.py'}
def value(n):
    if isinstance(n, ast.Constant): return n.value
    if isinstance(n, ast.Name): return env[n.id]
    if isinstance(n, ast.List): return [value(x) for x in n.elts]
    if isinstance(n, ast.Tuple): return tuple(value(x) for x in n.elts)
    if isinstance(n, ast.Dict): return {value(k): value(v) for k,v in zip(n.keys,n.values)}
    if isinstance(n, ast.Subscript): return value(n.value)[value(n.slice)]
    if isinstance(n, ast.BinOp):
        funcs = {ast.Add:operator.add, ast.Mult:operator.mul, ast.Pow:operator.pow, ast.Div:operator.truediv}
        return funcs[type(n.op)](value(n.left),value(n.right))
    if isinstance(n, ast.Attribute) and n.attr == 'parent': return value(n.value).parent
    if isinstance(n, ast.Call) and isinstance(n.func, ast.Name):
        args = [value(x) for x in n.args]
        if n.func.id == 'Path': return Path(*args)
        if n.func.id == 'str': return str(*args)
        if n.func.id == 'list': return list(*args)
        if n.func.id == 'sha':
            need(args == [env['log']], 'Only the already retained compiler-log identity is requested')
            return expected['modules'][0]['compile_log_sha256']
    if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and n.func.attr == 'relative_to':
        return value(n.func.value).relative_to(*[value(x) for x in n.args])
    raise ValueError('Unsupported metadata expression: ' + ast.dump(n))
for n in source.body:
    if isinstance(n, ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0], ast.Name):
        env[n.targets[0].id] = value(n.value)
expected = json.loads(texts['expected_plan.json'])
env.update({'files':expected['files'],'allowed':expected['accepted_module_pins'],'closure':expected['closures']['ProfileTransitionImage'],'spec':json.loads(texts['endpoint_plan.json'])})
env['source']=env['ROOT']/expected['modules'][0]['source']
env['obj']=env['ROOT']/expected['modules'][0]['object']
env['cp']=env['ROOT']/expected['modules'][0]['compile_receipt']
env['log']=env['ROOT']/expected['modules'][0]['compile_log']
env['snapshot']=env['ROOT']/expected['modules'][0]['source_snapshot']
env['original_ready']=env['D']/'hosted_runtime/NATIVE_RUNTIME_READY.json'
env['fresh_runtime']=env['D']/'hosted_official_runtime'
for key in ('row','plan'):
    node = next(n for n in main.body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id==key)
    env[key]=value(node.value)
serialized=(json.dumps(env['plan'],indent=2)+'\n').encode()
need(serialized==(ROOT/'expected_plan.json').read_bytes(),'Exact source-literal plan values, ordering and serialization')
need(len(env['plan'])==60 and len(env['plan']['files'])==1822,'Exact60 fields and1822 strict file entries')
literal_keeps=[]
for n in main.body:
    if isinstance(n,ast.For) and isinstance(n.target,ast.Name) and n.target.id=='path' and isinstance(n.iter,ast.List):
        for expr in n.iter.elts:
            p=value(expr); key=str(p.relative_to(env['ROOT']))
            need(key in expected['files'],'Explicit freezer keep present: '+key)
            literal_keeps.append(key)
need(len(literal_keeps)>30,'Complete explicit keep selection inspected')
expected_wrapper=texts['run_first_replay.py.template'].replace('__ACTUAL_PLAN_SHA__',hashlib.sha256(serialized).hexdigest())
need(expected_wrapper==texts['expected_run_first_replay.py'],'Exact one-token wrapper binding')
need(texts['run_first_replay.py.template'].count('__ACTUAL_PLAN_SHA__')==1,'Single exact wrapper plan token')
unchanged={}
for parent,new in [('parent_freezer.py','freeze_actual_plan.py'),('parent_run_first_official.py','run_first_official.py'),('parent_restore_inputs.py','restore_inputs.py'),('parent_print_retained_diagnostics.py','print_retained_diagnostics.py')]:
    old_nodes={n.name:ast.get_source_segment(texts[parent],n) for n in trees[parent].body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    new_nodes={n.name:ast.get_source_segment(texts[new],n) for n in trees[new].body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    unchanged[new]=[name for name,body in old_nodes.items() if new_nodes.get(name)==body]
need(all(x in unchanged['freeze_actual_plan.py'] for x in ['need','sha','load','dumped','write','imports']),'Six freezer helpers unchanged')
need("lean-4.19.0-linux" in texts['run_first_official.py'] and "lean-1.19" not in texts['run_first_official.py'],'Original Lean4.19 path unchanged')
result={'status':'PASS_SOURCE_AST_AND_LITERAL_METADATA_ONLY','check_count':len(checks),'checks':checks,'syntax_files':list(trees),'unchanged_blocks':unchanged,'plan_key_order':list(env['plan']),'explicit_keep_paths':literal_keeps,'expected_plan_sha256':hashlib.sha256(serialized).hexdigest(),'freezer_program_calls':0,'target_program_imports':0,'restoration_calls':0,'compiler_calls':0,'checker_calls':0,'proof_calls':0}
with (ROOT/'source_ast_validation.json').open('x') as f: json.dump(result,f,indent=2);f.write('\n')
print(json.dumps({'status':result['status'],'check_count':len(checks),'unchanged_blocks':unchanged,'proof_calls':0}))
