#!/usr/bin/env python3
"""Build inert remaining4 controls only; no restoration/native execution."""
from pathlib import Path
import ast, copy, difflib, hashlib, json, re
ROOT=Path(__file__).resolve().parent
BASE=Path('/workspace/scratch/d13-x07-six-codecs-native/prepared')
SRC=BASE.parent/'inputs'; INPUT=ROOT/'inputs'; OUT=ROOT/'prepared'; OUT.mkdir(exist_ok=True)
OLDPKG='research/ci/d13_inherited_six_codecs'
PKG='research/ci/d13_inherited_codecs_remaining'
BRANCH='research/d13-inherited-codecs-remaining-ci'
WORKFLOW='.github/workflows/research-d13-inherited-codecs-remaining-ci.yml'
LANE='remaining'; PREFIX='d13-inherited-codecs-remaining-'; REPORT='InheritedCodecsRemaining'
PARENT='cc8d0453bac468ca38d386c47c053a37d336f832'
PARENT_TREE='9a17558159e69916e4fdc1f07c8e60a9aaf216a7'
def raw(p): return p.read_text()
def read(p): return json.loads(raw(p))
def dumps(x): return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def ident(s):
 b=s.encode(); return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def clean(x): return {k:x[k] for k in ['path','blob','sha256','bytes'] if k in x}
def digestpin(x): return {k:x[k] for k in ['sha256','bytes']}
old=read(BASE/'source_pins_codecs.json');ctx=read(INPUT/'CONTEXT547.json');base=read(BASE/'CONTEXT545.json')
old_table=read(BASE/'FILE_TABLE.json');old_manifest=read(BASE/'SOURCE_MANIFEST.json')
components=copy.deepcopy(old_manifest['components'][2:]);added=old['target_order'][:2];order=old['target_order'][2:]
binary=read(INPUT/'BINARY_MANIFEST.json');binary_peer=read(INPUT/'BINARY_ROOT_PEER.json')
components[0]['source']=binary['source'];components[0]['existing_source_peer']=ident(raw(INPUT/'BINARY_ROOT_PEER.json'))
components[0]['status']='SOURCE02_REPAIR_PEER_PASS_NATIVE_PENDING'
assert len(components)==4 and [x['module'] for x in components]==order
assert sum(x['audit_count'] for x in components)==20
assert binary_peer['status']=='PASS_SOURCE_REPAIR_NATIVE_PENDING' and binary_peer['source']==binary['source']
assert len(base['modules'])==545 and len(base['files'])==1270 and base['modules']==old['modules']
assert len(ctx['modules'])==547 and len(ctx['files'])==1274
assert set(ctx['modules'])==set(base['modules'])|set(added)
assert all(ctx['modules'][m]==v for m,v in base['modules'].items())
assert all(ctx['files'][n]==v for n,v in base['files'].items())
assert ctx['runtime']==base['runtime']
registry={r['path']:dict(r) for r in old_table['files']};basis_paths=set(registry)
assert len(registry)==len(old_table['files'])
for path,pin in old['public_files'].items():assert digestpin(registry[path])==pin
artifacts={}; text_by_path={}; checks=[]
def check(name,condition):
 checks.append({'name':name,'pass':bool(condition)})
 if not condition: raise AssertionError(name)
def register(pin):
 p=clean(pin)
 if p['path'] in registry: assert clean(registry[p['path']])==p,('path conflict',p['path'])
 else: registry[p['path']]={**p,'mode':'100644','role':'original_accepted_custody_alias'}
 return p
def add(name,s,role='new_control',repo_path=None):
 path=repo_path or PKG+'/'+name; pin={'path':path,**ident(s),'mode':'100644','role':role}
 assert path not in registry or clean(registry[path])==clean(pin),('new path conflict',path)
 registry[path]=pin; artifacts[name]=pin; text_by_path[path]=s
 dest=OUT/name;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_text(s)
 return clean(pin)
def addjson(name,x,role='new_control'):return add(name,dumps(x),role)
def visitpins(x):
 if isinstance(x,dict):
  if all(k in x for k in ['path','blob','sha256','bytes']):register(x)
  for v in x.values():visitpins(v)
 elif isinstance(x,list):
  for v in x:visitpins(v)
def delta(a,b,name,old_pin,new_pin):
 aa=a.splitlines(keepends=True);bb=b.splitlines(keepends=True);ops=[]
 for tag,i,j,k,l in difflib.SequenceMatcher(None,aa,bb,autojunk=False).get_opcodes():
  if tag!='equal':ops.append({'old_line_start':i,'new_line_start':k,'old':''.join(aa[i:j]),'new':''.join(bb[k:l])})
 def apply(s,reverse=False):
  lines=s.splitlines(keepends=True)
  for op in reversed(ops):
   i=op['new_line_start' if reverse else 'old_line_start'];x=op['new' if reverse else 'old'].splitlines(keepends=True);y=op['old' if reverse else 'new'].splitlines(keepends=True)
   assert lines[i:i+len(x)]==x;lines[i:i+len(x)]=y
  return ''.join(lines)
 check(name+' exact forward',apply(a)==b);check(name+' exact inverse',apply(b,True)==a)
 return {'schema':'p196-positional-control-delta.v1','name':name,'original':old_pin,'current':new_pin,'edit_groups':ops,'forward_exact':True,'inverse_exact':True}
def change(s,a,b,n=None):
 count=s.count(a);assert count>0 and (n is None or count==n),(a,count,n)
 return s.replace(a,b)
def assignment(s,name,value):
 pattern=r'^'+re.escape(name)+r' = .+$';m=re.search(pattern,s,re.M);assert m,name
 return s[:m.start()]+name+' = '+repr(value)+s[m.end():]

context_pin=add('CONTEXT547.json',raw(INPUT/'CONTEXT547.json'),'exact_actual_context')
base_context=copy.deepcopy(old['accepted_context']);base_helper=copy.deepcopy(old['restoration_helper'])
base_caller={'path':OLDPKG+'/source_pins_codecs.json',**ident(raw(BASE/'source_pins_codecs.json'))}
for p in [base_context,base_helper,base_caller]:register(p)
check('actual545 context exact',ident(raw(BASE/'CONTEXT545.json'))=={k:base_context[k] for k in ['blob','sha256','bytes']})
check('unchanged copy545 helper exact',ident(raw(BASE/'restore_accepted545.py'))=={k:base_helper[k] for k in ['blob','sha256','bytes']})
group=read(INPUT/'GROUP_ORIGINAL.json');group_pin=add('accepted/prefix2/ORIGINAL_GROUP.json',raw(INPUT/'GROUP_ORIGINAL.json'),'unchanged_original_partial_group')
visitpins(group)
check('original group accepted two only',group['modules']==added and group['original_dependency_count']==545 and group['original_master_status']=='failed')
check('original source and receipt exact',group['original_source_commit']=='d03c1ebc248bcf949f326777c16ffe7d2fb02baa' and group['original_receipt_commit']==PARENT)
check('original evidence list',isinstance(group['evidence'],list))
check('actual two pair identities',all(group['pairs'][m]['source']['sha256']==ctx['modules'][m]['source_sha256'] and group['pairs'][m]['object_sha256']==ctx['modules'][m]['object_sha256'] for m in added))
full_pin=add('accepted/prefix2/FULL_INTAKE.json',raw(INPUT/'FULL_INTAKE.json'),'original_intake_metadata')
byte_pin=add('accepted/prefix2/BYTE_INTAKE.json',raw(INPUT/'BYTE_INTAKE.json'),'original_byte_custody_metadata')
intake_pin=add('accepted/prefix2/INTAKE_HANDOFF.json',raw(INPUT/'INTAKE_HANDOFF.json'),'original_intake_handoff')
adoption_pin=addjson('GROUP_ADOPTION.json',{'schema':'p196-copy547-original-prefix-adoption.v1','original_group':group_pin,'full_intake':full_pin,'byte_intake':byte_pin,'handoff':intake_pin,'fields_changed':[],'original_group_exact':True,'original_master_status':'failed','accepted_order':added,'original_target_order':old['target_order'],'remaining_order':order,'qualification':'Only the original completed two targets are adopted; the failed Binary and three unstarted targets remain excluded.'})
plan={'schema':'p196-codecs-remaining-copy547-plan.v1','status':'COPY_ONLY_ORIGINAL_ACCEPTED547','accepted_context':context_pin,'base_context':base_context,'base545_caller':base_caller,'base545_helper':base_helper,'added_order':added,'original_target_order':old['target_order'],'groups':[{'group_pin':group_pin,'original_group_pin':group_pin,'group':group}],'cohorts':{LANE:{'target_order':order,'audit_count':20}},'current_output_prefix':PREFIX,'scope':'Copy exact original545, then the two actually accepted original codecs. Replace only four unaccepted staged source slots and compile four remaining sources.','original_new_objects_reintaken':0,'old_proof_calls':0,'original_receipts_rewritten':False}
plan_pin=addjson('COPY_PLAN.json',plan)
old_wrapper=raw(BASE/'restore_accepted545.py');wrapper=old_wrapper
wrapper=change(wrapper,wrapper.splitlines()[1],'"""Copy547 accepted pairs: exact545 delegate, original accepted two, remaining four sources."""',1)
wrapper=change(wrapper,'BASE541','BASE545');wrapper=change(wrapper,'base541','base545');wrapper=change(wrapper,'recovery541','recovery545')
wrapper=assignment(wrapper,'CONTEXT_SHA',context_pin['sha256']);wrapper=assignment(wrapper,'BASE545_SHA',base_context['sha256']);wrapper=assignment(wrapper,'BASE_HELPER_SHA',base_helper['sha256'])
a=wrapper.index('ADDED_ORDER = [');b=wrapper.index('\nADDED = ',a);wrapper=wrapper[:a]+'ADDED_ORDER = '+repr(added)+wrapper[b:]
wrapper=change(wrapper,"len(ctx['modules']) == 545","len(ctx['modules']) == 547",1)
wrapper=change(wrapper,"len(ctx['files']) == 1270","len(ctx['files']) == 1274",1)
wrapper=change(wrapper,"len(base545['modules']) == 541 and len(base545['files']) == 1262","len(base545['modules']) == 545 and len(base545['files']) == 1270",1)
wrapper=change(wrapper,'# Delegate the exact successful pilot caller, without any metadata rewrite.\n    # Its four accepted source slots are copied before their objects below.','# Delegate the exact original six-target caller without rewriting its metadata.\n    # Only its first two outputs were accepted; four source slots remain unaccepted.',1)
wrapper=change(wrapper,"group['original_dependency_count'] == 541","group['original_dependency_count'] == 545",1)
wrapper=change(wrapper,"group['original_master_status'] == 'passed'","group['original_master_status'] == 'failed'",1)
wrapper=change(wrapper,"old_plan['verified_dependency_count'] == 541","old_plan['verified_dependency_count'] == 545",1)
wrapper=change(wrapper,"    assert old_plan['target_order'] == groups[0]['group']['modules']\n    assert len(old_plan['target_order']) == len(old_plan['targets']) == 4\n    for module in old_plan['target_order']:\n", "    assert old_plan['target_order'] == copy_plan['original_target_order']\n    assert old_plan['target_order'][:2] == ADDED_ORDER\n    assert old_plan['target_order'][2:] == c['target_order']\n    assert len(old_plan['target_order']) == len(old_plan['targets']) == 6\n    for module in ADDED_ORDER:\n",1)
wrapper=change(wrapper,"run_name='unchanged_accepted541_original_pilot_source_staging'","run_name='unchanged_accepted545_original_six_source_staging'",1)
wrapper=change(wrapper,"recovery545['status'] == 'EXACT_541_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'","recovery545['status'] == 'EXACT_545_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'",1)
wrapper=change(wrapper,"base_recovery = recovery545['base538_recovery']","base_recovery = recovery545['base541_recovery']['base538_recovery']",1)
wrapper=change(wrapper,"assert pins['target_order'] == group['modules']","assert pins['target_order'] == copy_plan['original_target_order']",1)
cleanup="""    # Replace only four unaccepted source slots staged by the exact old caller.
    # Accepted source/object files and immutable repository files stay untouched.
    for module in old_plan['target_order'][2:]:
        before, after = old_plan['targets'][module], c['targets'][module]
        assert module not in ctx['modules']
        assert before['source'] == after['source'] and before['object'] == after['object']
        staged = payload / before['source']
        assert staged.is_file() and not staged.is_symlink()
        assert staged.stat().st_size == before['source_bytes']
        assert sha(staged) == before['source_sha256']
        assert not (payload / before['object']).exists()
        staged.unlink()
    # Stage only the four current sources after all accepted copies.
"""
wrapper=change(wrapper,'    # Stage only the current bounded missing-proof cohort after all original copies.\n',cleanup,1)
wrapper=change(wrapper,'len(expected_files) == 1270 +','len(expected_files) == 1274 +',1)
wrapper=change(wrapper,"'status': 'EXACT_545_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'","'status': 'EXACT_547_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'",1)
wrapper=change(wrapper,"'copied_original_pairs': 541","'copied_original_pairs': 545",1)
wrapper=change(wrapper,"'accepted545-recovery.json'","'accepted547-recovery.json'",1)
wrapper_pin=add('restore_accepted547.py',wrapper,'copy_only_actual547_wrapper')
wrapper_delta_pin=addjson('WRAPPER_DELTA.json',delta(old_wrapper,wrapper,'copy547',base_helper,wrapper_pin))
addjson('STAGING_SCOPE.json',{'schema':'p196-copy547-unaccepted-source-slots.v1','unchanged_delegate':base_helper,'unchanged_original_caller':base_caller,'accepted_prefix':added,'replaced_unaccepted_source_slots':[{'module':m,'before':old['targets'][m],'current_source':components[i]['source']} for i,m in enumerate(order)],'accepted_source_mutations':0,'accepted_object_mutations':0,'repository_file_mutations':0,'reason':'The exact old caller stages all six original sources. Hash-check and replace only its four unaccepted ephemeral source slots before staging current sources.'})
source_pins={};audit_pins={};peer_pins=[]
for i,comp in enumerate(components):
 key=comp['component'];m=comp['module'];s=raw(INPUT/'BINARY_SOURCE02.lean') if i==0 else raw(SRC/'sources'/Path(*m.split('.')).with_suffix('.lean'))
 a=raw(SRC/'audits'/(key+'.txt'));pr=raw(INPUT/'BINARY_ROOT_PEER.json') if i==0 else raw(SRC/'peers'/(key+'.json'))
 check(key+' exact source',ident(s)==comp['source']);check(key+' exact audit',ident(a)==comp['audit']);check(key+' exact source peer',ident(pr)==comp['existing_source_peer'])
 check(key+' exact imports',re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',s,re.M)==comp['imports'])
 check(key+' audit selectors exact',[x for x in a.splitlines() if x.strip()]==comp['endpoints'])
 check(key+' source endpoints exact',[n if '.' in n else comp['namespace']+'.'+n for n in re.findall(r'^#print axioms\s+(.+)$',s,re.M)]==comp['endpoints'])
 source_pins[m]=add('sources/'+m.replace('.','/')+'.lean',s,'frozen_new_source')
 audit_pins[m]=add('audits/'+m.rsplit('.',1)[1]+'.txt',a,'frozen_audit_selectors')
 peer_pins.append(add('source_peers/'+key+'.json',pr,'independent_source_peer'))
for name in ['BINARY_DELTA.json','BINARY_MANIFEST.json','BINARY_STATIC.json','BINARY_HANDOFF.json']:
 add('source_history/'+name,raw(INPUT/name),'preserved_source02_provenance')
manifest_pin=addjson('SOURCE_MANIFEST.json',{'schema':'p196-codecs-remaining-source-manifest.v1','status':'SOURCE_API_PEER_PASS_NATIVE_PENDING','original_manifest':ident(raw(BASE/'SOURCE_MANIFEST.json')),'components':components,'target_order':order,'targets':4,'audits':20,'accepted_prefix':added,'source02_adoption':{'original_manifest_status_historical':binary['status'],'actual_peer':peer_pins[0],'exact_source':source_pins[order[0]]},'unchanged_other_three_sources':True})
reached=set()
def reach(m):
 if m in reached:return
 assert m in ctx['modules'];reached.add(m)
 for dep in ctx['modules'][m]['imports']:
  if dep.startswith('P196.'):reach(dep)
for comp in components:
 for dep in comp['imports']:
  if dep.startswith('P196.'):reach(dep)
closure_names=sorted(reached)
closure_pin=addjson('ACCEPTED_CLOSURE.json',{'schema':'p196-codecs-remaining-accepted-closure.v1','accepted_context':context_pin,'target_order':order,'module_count':len(reached),'modules':{m:ctx['modules'][m] for m in closure_names},'actual_imports_only':True})
old_gate=raw(BASE/'gate.py');gate=change(old_gate,old_gate.splitlines()[1],'"""Four remaining inherited codecs; all547 accepted dependencies are copied only."""',1)
gate=change(gate,OLDPKG,PKG);gate=assignment(gate,'CONTEXT_SHA',context_pin['sha256'])
gate=assignment(gate,'TARGET_SOURCE_PINS',{m:source_pins[m]['sha256'] for m in order})
gate=assignment(gate,'TARGET_ENDPOINTS',{x['module']:x['endpoints'] for x in components})
gate=assignment(gate,'TARGET_AUDIT_NAMESPACES',{x['module']:x['namespace'] for x in components})
gate=assignment(gate,'LANE_TARGETS',{LANE:order})
gate=change(gate,"c['verified_dependency_count'] == 545","c['verified_dependency_count'] == 547",1)
gate=change(gate,'d13-inherited-six-codecs-',PREFIX,1)
gate=change(gate,"run_name='copy_only_accepted545'","run_name='copy_only_accepted547'",1)
gate=change(gate,'accepted545_recovery=recovery','accepted547_recovery=recovery',1)
gate=change(gate,"'verified_dependency_count': 545","'verified_dependency_count': 547",1)
gate_pin=add('gate.py',gate)
report=change(raw(BASE/'make_report.py'),"('codecs',)","('remaining',)")
report=change(report,'d13-inherited-six-codecs-',PREFIX);report=change(report,'InheritedSixCodecs',REPORT);report=change(report,OLDPKG,PKG)
report=change(report,"'accepted545-recovery.json',","'accepted545-recovery.json', 'accepted547-recovery.json',",1)
report_pin=add('make_report.py',report)
publisher=change(raw(BASE/'publish_lane.py'),'research/d13-inherited-six-codecs-ci',BRANCH)
publisher=change(publisher,"('codecs',)","('remaining',)");publisher=change(publisher,'InheritedSixCodecs',REPORT)
publisher=change(publisher,'Record actual six inherited codecs ','Record actual four remaining codecs ',1)
publisher=change(publisher,'d13-inherited-six-codecs-',PREFIX);publisher_pin=add('publish_lane.py',publisher)
controller_delta_pin=addjson('CONTROLLER_DELTA.json',{'schema':'p196-codecs-remaining-controller-deltas.v1','parts':[delta(raw(BASE/name),s,name,{'path':OLDPKG+'/'+name,**ident(raw(BASE/name))},pin) for name,s,pin in [('gate.py',gate,gate_pin),('make_report.py',report,report_pin),('publish_lane.py',publisher,publisher_pin)]],'native_calls':0,'ref_actions':0})
c=copy.deepcopy(old)
for k in ['target_order','source_split','current_source_factoring','copy_plan']:
 c['historical_original_six_'+k]=copy.deepcopy(c.get(k))
c.update(schema='p196-inherited-codecs-remaining-native-plan.v1',branch=BRANCH,parent_commit=PARENT,original_source_commit=group['original_source_commit'],verified_dependency_count=547,lane=LANE,target_order=order,targets={},modules=ctx['modules'],files=copy.deepcopy(ctx['files']),controller_sha256=gate_pin['sha256'],accepted_context=context_pin,restoration_helper=wrapper_pin,copy_plan=plan_pin,base545_context=base_context,base545_original_caller=base_caller,base545_restoration_helper=base_helper,scope='Compile only Binary SOURCE02 and unchanged three unstarted codecs; twenty audits. Copy547 actual accepted pairs. Preserve original failed six-target history. No accepted proof replay, object re-intake, query, monitor, solver or formatter call.',source_split={'version':'binary-source02-plus-original-unstarted3','target_count':4,'audits':20,'source_manifest':manifest_pin,'only_binary_proof_body_changes':True},current_source_factoring={'status':'SOURCE_API_REVIEWED_NATIVE_PENDING','accepted_dependencies':547,'target_count':4,'imported_audits':20,'source_peers':peer_pins,'controller_delta':controller_delta_pin,'actual_prefix_adoption':adoption_pin},target_reachable_project_dependencies=closure_names,target_reachable_project_dependency_count=len(closure_names))
for comp in components:
 m=comp['module'];p=source_pins[m]
 c['targets'][m]={'source':'sources/'+m.replace('.','/')+'.lean','object':'lib/'+m.replace('.','/')+'.olean','source_sha256':p['sha256'],'source_bytes':p['bytes'],'source_blob':p['blob'],'imports':comp['imports'],'endpoints':comp['endpoints'],'audit_namespace':comp['namespace'],'public_source_path':p['path']}
 c['files'][c['targets'][m]['source']]={'sha256':p['sha256'],'bytes':p['bytes']}
c['public_files']=copy.deepcopy(old['public_files'])
for path,pin in registry.items():
 if path in text_by_path or path not in basis_paths or path==base_caller['path']:
  if path in c['public_files']:assert c['public_files'][path]==digestpin(pin)
  c['public_files'][path]=digestpin(pin)
for pin in [base_context,base_helper,base_caller]:c['public_files'][pin['path']]=digestpin(pin)
pins_pin=add('source_pins_'+LANE+'.json',dumps(c),'current_caller')
old_workflow=raw(BASE/'workflow.yml');workflow=change(old_workflow,'d13-inherited-six-codecs','d13-inherited-codecs-remaining')
workflow=change(workflow,OLDPKG,PKG);workflow=change(workflow,'lane: codecs','lane: '+LANE,1)
for oldhash,newhash in [(base_caller['sha256'],pins_pin['sha256']),(ident(raw(BASE/'make_report.py'))['sha256'],report_pin['sha256']),(ident(raw(BASE/'publish_lane.py'))['sha256'],publisher_pin['sha256']),(old['current_source_factoring']['controller_delta']['sha256'],controller_delta_pin['sha256'])]:
 workflow=change(workflow,oldhash,newhash,1)
workflow=change(workflow,'Verify only the six inherited codec sources','Verify only the four remaining codec sources',1)
workflow_pin=add('workflow.yml',workflow,'inactive_workflow_template')
registry[WORKFLOW]={**workflow_pin,'path':WORKFLOW,'mode':'100644','role':'inactive_distinct_branch_workflow'}
addjson('WORKFLOW_DELTA.json',delta(old_workflow,workflow,'workflow',{'path':'.github/workflows/research-d13-inherited-six-codecs-ci.yml',**ident(old_workflow)},{**workflow_pin,'installed_path':WORKFLOW}))
ops=[]
for k in old:
 if k not in c:ops.append({'op':'remove','key':k,'old':old[k]})
 elif old[k]!=c[k]:
  if k in ['public_files','modules','files']:
   for sub in old[k]:
    if sub not in c[k]:ops.append({'op':'remove','key':k,'subkey':sub,'old':old[k][sub]})
    elif old[k][sub]!=c[k][sub]:ops.append({'op':'replace','key':k,'subkey':sub,'old':old[k][sub],'new':c[k][sub]})
   for sub in c[k]:
    if sub not in old[k]:ops.append({'op':'add','key':k,'subkey':sub,'new':c[k][sub]})
  else:ops.append({'op':'replace','key':k,'old':old[k],'new':c[k]})
for k in c:
 if k not in old:ops.append({'op':'add','key':k,'new':c[k]})
v=copy.deepcopy(old)
for op in ops:
 d=v[op['key']] if 'subkey' in op else v;k=op.get('subkey',op['key'])
 if op['op']!='add':assert d[k]==op['old']
 if op['op']=='remove':del d[k]
 else:d[k]=op['new']
assert v==c
for op in reversed(ops):
 d=v[op['key']] if 'subkey' in op else v;k=op.get('subkey',op['key'])
 if op['op']=='add':del d[k]
 else:d[k]=op['old']
assert v==old
addjson('PINS_DELTA.json',{'schema':'p196-ordered-json-caller-delta.v1','original':base_caller,'current':pins_pin,'operations':ops,'forward_exact':True,'inverse_exact':True,'old_keys_order':list(old),'current_keys_order':list(c),'comparison':'JSON value equality; exact source text pins retained separately'})

def functions(s):
 tree=ast.parse(s);lines=s.splitlines(keepends=True)
 return {n.name:''.join(lines[n.lineno-1:n.end_lineno]) for n in tree.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
of,nf=functions(old_gate),functions(gate);proof_names=[n for n in of if n not in ['validate_plan','main']]
check('ten unchanged proof routines',len(proof_names)==10 and all(of[n]==nf[n] for n in proof_names))
check('all original545 module rows exact',all(c['modules'][m]==v for m,v in old['modules'].items()))
check('all original1270 accepted files exact',all(c['files'][n]==v for n,v in base['files'].items()))
check('all original8093 public pins exact',len(old['public_files'])==8093 and all(c['public_files'][n]==v for n,v in old['public_files'].items()))
check('all547 actual module rows exact',c['modules']==ctx['modules'])
check('all1274 actual accepted files exact',all(c['files'][n]==v for n,v in ctx['files'].items()))
check('gate status exact literal',c['status']=='PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT' and repr(c['status']) in gate)
check('only four unaccepted current targets',list(c['targets'])==order and not set(order)&set(c['modules']))
check('exact1278 current inputs',len(c['files'])==1278)
check('exact20 endpoint inventories',sum(len(x['endpoints']) for x in c['targets'].values())==20)
check('distinct current original output roots','/home/runner/work/_temp/'+PREFIX+LANE!=group['original_output'])
check('current roots consistent',all(PREFIX in s for s in [gate,report,publisher,workflow]))
check('fixed runtime budgets',all(l in gate for l in old_gate.splitlines() if any(t in l for t in ['RLIMIT_','cpu = min(','wall=1210','warningAsError','LEAN_NUM_THREADS'])))
check('frozen original six caller preserved',base_caller['blob']=='b783e576fa0d89f7ecec88e8c005c68910aa4fc1')
check('full current import closure',set(closure_names)<=set(ctx['modules']) and len(closure_names)==len(set(closure_names)))
check('no changed definitions or audit in Binary',components[0]['audit']==old_manifest['components'][2]['audit'] and components[0]['imports']==old_manifest['components'][2]['imports'])
for i in range(1,4):check('unchanged original unstarted source '+str(i),components[i]['source']==old_manifest['components'][i+2]['source'])
validator_start="    for entry in groups:\n        group = entry['group']\n        label = group['label']"
validator_end='    assert set(recovered) == ADDED\n'
ov=old_wrapper[old_wrapper.index(validator_start):old_wrapper.index(validator_end)]
nv=wrapper[wrapper.index(validator_start):wrapper.index(validator_end)]
check('validator only original target-order binding differs',ov.replace("assert pins['target_order'] == group['modules']","assert pins['target_order'] == copy_plan['original_target_order']")==nv)
check('original group byte exact',ident(raw(OUT/'accepted/prefix2/ORIGINAL_GROUP.json'))==ident(raw(INPUT/'GROUP_ORIGINAL.json')))
check('unchanged copy545 delegate retained',base_helper['blob']=='8e08d01c55842c44482a49be72f9583fd0849b60')
check('unaccepted cleanup exactly one scoped loop',wrapper.count('staged.unlink()')==1 and cleanup in wrapper)
check('accepted sources outside cleanup',not set(added)&set(old['target_order'][2:]) and old['target_order'][2:]==order)
check('old delegate unchanged checks do not bind unaccepted slots',"for module in ADDED:" in old_wrapper[old_wrapper.index('    def unchanged():'):] and "for module in c['target_order']:" not in old_wrapper[old_wrapper.index('    def unchanged():'):])
for path,pin in c['public_files'].items():check('public '+path,path in registry and digestpin(registry[path])==pin)
for name,s in [('gate',gate),('report',report),('publisher',publisher),('copy547',wrapper),('unchanged copy545',old_wrapper)]:ast.parse(s);check(name+' AST only',True)
import yaml
wf=yaml.load(workflow,Loader=yaml.BaseLoader)
check('one exact workflow matrix',wf['jobs']['verify']['strategy']['matrix']['include']==[{'lane':LANE,'pins':pins_pin['sha256']}])
check('one exact workflow branch',wf['on']['push']['branches']==[BRANCH])
check('unchanged workflow resources',wf['jobs']['verify']['timeout-minutes']=='165' and wf['concurrency']['cancel-in-progress']=='false')
check('report publisher lane exact',"('remaining',)" in report and "('remaining',)" in publisher)
check('workflow pins all exact',all(p['sha256'] in workflow for p in [pins_pin,report_pin,publisher_pin,controller_delta_pin]))
check('all accepted pair files retained',all(c['files'][r['source']]['sha256']==r['source_sha256'] and c['files'][r['object']]['sha256']==r['object_sha256'] for r in ctx['modules'].values()))
addjson('SYNTAX.json',{'schema':'p196-inert-syntax-only.v1','status':'PASS','python_ast_only':['gate.py','make_report.py','publish_lane.py','restore_accepted547.py','unchanged restore_accepted545.py'],'workflow_yaml_parse':True,'restoration_calls':0,'compiler_calls':0,'proof_calls':0,'query_calls':0,'object_decodes':0})
counts={'accepted_modules':547,'accepted_files':1274,'input_files':1278,'reachable_accepted':len(closure_names),'targets':4,'audits':20,'old_public_pins':len(old['public_files']),'current_public_pins':len(c['public_files'])}
static={'schema':'p196-codecs-remaining-native-static.v1','status':'PASS','checks':checks,'passed':len(checks),'failed':0,'proof_routines':{n:ident(of[n]) for n in proof_names},'validator':{'original':ident(ov),'current':ident(nv),'only_changed_reference':'pins.target_order compared to original_target_order; completed_targets still equals the original accepted prefix'},'counts':counts,'scope':'Static metadata/string/AST/YAML checks only. No compiler, restoration helper, query, monitor or object decoder executed.'}
static_pin=addjson('STATIC.json',static)
runtime={'schema':'p196-codecs-remaining-native-runtime-index.v1','status':'RUNTIME_FROZEN_NATIVE_NOT_INVOKED','package':PKG,'branch':BRANCH,'lane':LANE,'parent_receipt':PARENT,'parent_tree':PARENT_TREE,'target_order':order,'counts':counts,'artifacts':artifacts.copy(),'source_peers':peer_pins,'accepted_context':context_pin,'base545_caller':base_caller,'base545_helper':base_helper,'current_output':'/home/runner/work/_temp/'+PREFIX+LANE,'original_output_roots':[group['original_output']],'native_calls':0,'restoration_calls':0,'ref_actions':0}
runtime_pin=addjson('RUNTIME_INDEX.json',runtime)
table={'schema':'p196-codecs-remaining-native-file-table.v1','status':'PREPARED_NO_REF_ACTION','basis_tree':PARENT_TREE,'basis_file_table':ident(raw(BASE/'FILE_TABLE.json')),'basis_preserved_paths':len(old_table['files']),'files':sorted(registry.values(),key=lambda r:r['path']),'public_files':c['public_files'],'new_target_order':order,'accepted_context':context_pin,'counts':counts}
table_pin=addjson('FILE_TABLE.json',table,'complete_declared_paths')
meta={'schema':'p196-codecs-remaining-local-builder-result.v1','directory':str(ROOT),'package':PKG,'branch':BRANCH,'lane':LANE,'parent':PARENT,'parent_tree':PARENT_TREE,'runtime_index':runtime_pin,'file_table':table_pin,'artifact_rows':artifacts,'tree_rows':sorted(registry.values(),key=lambda r:r['path']),'counts':counts,'passed_static_checks':len(checks),'native_calls':0,'object_decodes':0}
(ROOT/'BUILD_RESULT.json').write_text(dumps(meta))
print(json.dumps({k:meta[k] for k in ['runtime_index','file_table','counts','passed_static_checks','native_calls']},indent=2))
