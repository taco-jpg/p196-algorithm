#!/usr/bin/env python3
"""Read-only preparation checks. Does not import or invoke native controls."""
import ast,hashlib,json,pathlib,re,yaml
R=pathlib.Path(__file__).resolve().parent/'runtime'
B=pathlib.Path('/workspace/scratch/d13-packet-query13-completion/native')
checks=[]
def check(name,value):
 assert value,name
 checks.append({'check':name,'pass':True})
def read(p):return p.read_text()
def j(p):return json.loads(read(p))
def h(s):return hashlib.sha256(s.encode()).hexdigest()
def funcs(s):
 ls=s.splitlines(keepends=True)
 return {n.name:''.join(ls[n.lineno-1:n.end_lineno]) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
def assignments(s):
 d={}
 for n in ast.parse(s).body:
  if isinstance(n,ast.Assign):
   for t in n.targets:
    if isinstance(t,ast.Name):
     try:d[t.id]=ast.literal_eval(n.value)
     except (ValueError,TypeError):pass
 return d

c=j(R/'source_pins_seed000.json');old=j(B/'source_pins_certificate010.json');ctx=j(B.parent/'preparation/CONTEXT538.json')
gate=read(R/'gate.py');const=assignments(gate);base_gate=read(B/'gate.py');oldfn=funcs(base_gate);newfn=funcs(gate)
check('exact accepted538 module map',c['modules']==ctx['modules']==old['modules'] and len(c['modules'])==538)
for k,v in ctx['files'].items():check('accepted input '+k,c['files'][k]==v)
for k,v in old['public_files'].items():check('retained public pin '+k,c['public_files'][k]==v)
check('accepted context identity exact',c['accepted_context']==old['accepted_context'])
check('unchanged copy538 helper',c['restoration_helper']==old['restoration_helper'] and h(read(B/'restore_accepted538.py'))==c['restoration_helper']['sha256'])
check('unchanged copy534 caller',c['base534_original_caller']==old['base534_original_caller'])
check('unchanged publication validator',c['publication_helper']==old['publication_helper'])
check('same expected runtimes',all(c[k]==old[k] for k in ['expected_compiler_sha256','expected_checker_sha256','checker_source_commit']))
check('accepted-proof controls false',all(c[k] is False for k in ['dependency_compilation_permitted','dependency_replay_repeated','main_mutation_permitted']))
check('unchanged interrupted native records',c['interrupted_native_attempts']==old['interrupted_native_attempts'])
check('target and audit counts',len(c['targets'])==len(c['target_order'])==2 and sum(len(x['endpoints']) for x in c['targets'].values())==2)
check('new targets absent from accepted context',not set(c['targets'])&set(ctx['modules']))
check('ordered gate target constants',const['LANE_TARGETS']=={c['lane']:c['target_order']})
check('gate caller status exact',c['status']=='PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT' and "assert c['status'] == '"+c['status']+"'" in gate)
check('controller self pin',h(gate)==c['controller_sha256'])
ready=set(c['modules']);seen=set()
for m in c['target_order']:
 row=c['targets'][m];p=R/row['source'];s=read(p)
 check('source identity '+m,h(s)==row['source_sha256']==const['TARGET_SOURCE_PINS'][m] and len(s.encode())==row['source_bytes'])
 imports=re.findall(r'^import (\S+)\s*$',s,re.M)
 check('exact imports '+m,imports==row['imports'])
 check('only accepted or preceding imports '+m,all(x in ready for x in imports if x.startswith('P196.')))
 check('source/object path '+m,row['source']=='sources/'+m.replace('.','/')+'.lean' and row['object']=='lib/'+m.replace('.','/')+'.olean')
 names=re.findall(r'^#print axioms (\S+)\s*$',s,re.M)
 full=[row['audit_namespace']+'.'+n if '.' not in n else n for n in names]
 check('exact source audit '+m,full==row['endpoints']==const['TARGET_ENDPOINTS'][m])
 check('exact audit namespace '+m,row['audit_namespace']==const['TARGET_AUDIT_NAMESPACES'][m])
 check('one selector text '+m,read(R/'audits'/(m.rsplit('.',1)[1]+'.txt'))==''.join(e+'\n' for e in row['endpoints']))
 check('current file binding '+m,c['files'][row['source']]=={'sha256':row['source_sha256'],'bytes':row['source_bytes']})
 ready.add(m)
def visit(m):
 if m in c['targets']:
  for d in c['targets'][m]['imports']:
   if d.startswith('P196.'):visit(d)
 elif m not in seen:
  seen.add(m)
  for d in c['modules'][m]['imports']:
   if d.startswith('P196.'):visit(d)
for m in c['target_order']:visit(m)
check('exact194 dependency closure',sorted(seen)==c['target_reachable_project_dependencies'] and len(seen)==c['target_reachable_project_dependency_count']==194)
check('exact1258 input count',len(c['files'])==1258)
for name in ['sha','utc','atomic','query','imports','run','audit_axioms','download_pinned_artifact','verify_input_files','run_targets']:
 check('byte-identical proof routine '+name,oldfn[name]==newfn[name])
check('source qualification change outside proof routines',"full = [TARGET_AUDIT_NAMESPACES[module] + '.' + n if '.' not in n else n for n in names]" in newfn['validate_plan'])
for marker in ['resource.RLIMIT_CPU, (1200, 1200)','resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3)','wall=1210',"'-DwarningAsError=true'","'-j1'","LEAN_NUM_THREADS='1'","GITHUB_RUN_ATTEMPT'] == '1'"]:
 check('resource/safety literal '+marker,marker in gate)
cp=j(R/'COPY_PLAN.json');oldcp=j(B/'COPY_PLAN.json')
check('copy plan only three scalar/cohort fields',set(k for k in cp if cp[k]!=oldcp[k])=={'cohorts','current_output_prefix','scope'})
check('exact original groups',cp['groups']==oldcp['groups'])
check('two target copy order',cp['cohorts']=={c['lane']:{'target_order':c['target_order'],'audit_count':2}})
prefix=cp['current_output_prefix'];out='/home/runner/work/_temp/'+prefix+c['lane']
st=j(R/'STATIC.json')
check('output isolated from all inherited originals',st['current_output_root']==out and out not in st['original_output_roots'])
for name in ['gate.py','make_report.py','publish_lane.py']:
 check('current output literal '+name,repr(prefix) in read(R/name))
 ast.parse(read(R/name));check('syntax only '+name,True)
wraw=read(R/'workflow.yml');w=yaml.safe_load(wraw);on=w.get('on',w.get(True));job=w['jobs']['verify']
check('one push-only workflow',set(on)=={'push'} and on['push']['branches']==[c['branch']])
check('one lane exact caller digest',job['strategy']['matrix']['include']==[{'lane':c['lane'],'pins':h(read(R/'source_pins_seed000.json'))}])
check('uncancelled original run',w['concurrency']['cancel-in-progress'] is False)
check('fixed workflow limits',job['timeout-minutes']==165 and job['env']['LEAN_NUM_THREADS']=='1')
check('matching env branch',job['env']['EXPECTED_BRANCH']==c['branch'])
check('original strict command flags preserved','ulimit -v 8388608' in wraw and 'timeout-minutes: 155' in wraw)
for name in ['make_report.py','publish_lane.py','CONTROLLER_DELTA.json']:
 check('workflow preflight '+name,h(read(R/name)) in wraw)
check('workflow output root matches',prefix+'$P196_LANE' in wraw and prefix+'${{ matrix.lane }}' in wraw)
for k,v in c['public_files'].items():
 prefix_path='research/ci/d13_query13_seed_repair_pilot/'
 if k.startswith(prefix_path):
  s=read(R/k[len(prefix_path):]);check('new public file '+k,v=={'sha256':h(s),'bytes':len(s.encode())})
repair=read(R/c['targets'][c['target_order'][1]]['source'])
check('80 explicit transition diagnostics',len(re.findall(r'^#check explicit_step[0-4]\s*$',repair,re.M))==80)
check('16 scan diagnostics',len(re.findall(r'^#check explicit_five_scan\s*$',repair,re.M))==16)
check('no extra print-axioms diagnostics',len(re.findall(r'^#print axioms ',repair,re.M))==1)
e={'schema':'p196-seed-repair-pilot-author-static-evidence-v1','status':'PASS_NATIVE_PENDING','checks':checks,'count':len(checks),'mode':'AST and data comparison only; no runtime or monitor invoked','native_invocations':0,'decoder_invocations':0,'generator_invocations':0}
(R/'STATIC_EVIDENCE.json').write_text(json.dumps(e,indent=2)+'\n')
print(json.dumps({'status':e['status'],'checks':len(checks),'evidence_sha256':h(read(R/'STATIC_EVIDENCE.json')),'evidence_bytes':(R/'STATIC_EVIDENCE.json').stat().st_size}))
