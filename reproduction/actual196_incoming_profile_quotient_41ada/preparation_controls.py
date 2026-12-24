#!/usr/bin/env python3
"""New packet static scope and byte bindings only; no runtime/proof invocation."""
from pathlib import Path
import ast,hashlib,json,subprocess,yaml
root=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def need(b,m):
    if not b:raise RuntimeError(m)
plan=json.loads((root/'plan.json').read_text())
for name,row in plan['files'].items():
    p=root/name
    need(p.is_file() and p.stat().st_size==row['bytes'] and sha(p)==row['sha256'],'Exact packet file '+name)
py=sorted(root.glob('*.py'))
for p in py:ast.parse(p.read_text(),filename=str(p))
workflow=(root/'workflow.yml').read_text()
parsed=yaml.load(workflow,Loader=yaml.BaseLoader)
steps=parsed['jobs']['proof']['steps'];bash=[]
for s in steps:
    if 'run'in s:
        result=subprocess.run(['bash','-n'],input=s['run'],text=True,capture_output=True)
        need(result.returncode==0,'Bash syntax '+s['name'])
        bash.append(s['name'])
need(len(bash)==4,'One new proof stage')
need(parsed['permissions']=={'contents':'read','actions':'read'} and
     parsed['concurrency']['cancel-in-progress']=='false','Unchanged permissions/concurrency')
need(len(plan['targets'])==1 and len(plan['targets'][0]['endpoints'])==7 and len(plan['imports'])==27,'1/7/27 scope')
target=plan['targets'][0]
need(len({r['module']for r in plan['imports']})==27 and target['module']not in{r['module']for r in plan['imports']},'New target ownership')
need([r['file_name']for r in plan['artifacts']]==['runtime.zip','prefix.zip','factoring.zip','profile.zip'],'Four existing archives')
need([sum(r['archive']==a for r in plan['imports'])for a in['prefix.zip','factoring.zip','profile.zip']]==[20,5,2],'Exact accepted partitions')
reg=json.loads((root/'registry.json').read_text())
need(reg['modules']==[target['module']] and reg['endpoints']==target['endpoints'] and
     reg['endpoint_modules']==dict.fromkeys(target['endpoints'],target['module']),'Exact registry mapping')
modules={}
for r in plan['imports']+[target]:
    s=(root/r['source_file']).read_text()
    modules[r['module']]=[x for line in s.splitlines()if line.startswith('import ')for x in line[7:].split()if x.startswith('P196.')]
for m,ds in modules.items():
    need(all(x in modules for x in ds),'Complete project imports '+m)
todo=[target['module']];seen=set()
while todo:
    m=todo.pop()
    if m in seen:continue
    seen.add(m);todo.extend(modules[m])
need(len(seen)==25,'Expected new quotient actual closure')
before=(root/'history/compile_helper.before.py.txt').read_text()
delta=json.loads((root/'history/compile_helper_derivation.json').read_text())
after=(root/'compile_quotient_module.py').read_text()
need(after.count(delta['new'])==1 and after.replace(delta['new'],delta['old'])==before,'Only new compile allowlist changed')
replay=(root/'replay_owned_module.py').read_text()
old=(root/'history/replay_helper.before.py.txt').read_text()
need(replay.replace("NS='P196.FoldedDFAMonitor.NativeEncodingCompleteness.'","NS='P196.FoldedDFAMonitor.Native22Refutation.'").replace("names=['Agent104.DFASafety.NativeVendor.'+space+'.'+e for e in eps]","names=['Agent104.DFASafety.Native22Refutation.'+space+'.'+e for e in eps]")==old,'Exact replay namespace inverse')
need(plan['old_dependency_compiles']==plan['old_official_replays']==plan['solver_calls']==0,'No old proof or native dispatch')
out=root/'preparation_controls.json';need(not out.exists(),'Do not repeat completed controls')
result={'status':'PASS_NEW_QUOTIENT_PACKET_STATIC_BINDINGS','plan_sha256':sha(root/'plan.json'),'workflow_sha256':sha(root/'workflow.yml'),'python_sources':len(py),'bash_blocks':len(bash),'file_pins':len(plan['files']),'owned_modules':1,'endpoints':7,'protected_imports':27,'actual_target_closure':25,'exact_compile_allowlist_inverse':True,'exact_replay_namespace_inverse':True,'old_controls_repeated':False,'Lean_invocations':0,'proof_helper_invocations':0,'solver_calls':0}
out.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n');print(json.dumps(result))
