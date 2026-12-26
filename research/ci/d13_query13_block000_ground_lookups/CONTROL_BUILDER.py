#!/usr/bin/env python3
"""Prepare inert controls and metadata only. No restoration or Lean action."""
from pathlib import Path
import ast, copy, difflib, hashlib, json, re

ROOT = Path(__file__).resolve().parent
BASE = ROOT / 'baseline'
INPUT = ROOT / 'inputs'
OUT = ROOT / 'prepared'
OUT.mkdir(exist_ok=True)
PKG = 'research/ci/d13_query13_block000_ground_lookups'
OLDPKG = 'research/ci/d13_query13_seed_zero_canonical'
BRANCH = 'research/d13-query13-block000-ground-lookups-ci'
WORKFLOW = '.github/workflows/research-d13-query13-block000-ground-lookups-ci.yml'
PARENT = '2e148ef3129450b8127a18d869edf770d8c25b33'
PARENT_TREE = '371bb7a098f5add1729c60845d120701cba8b22c'
LANE = 'block000'
PREFIX = 'd13-query13-block000-ground-lookups-'
MODULE = 'P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock000'
HELPER = 'P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedStepComposition'
CANONICAL = 'P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedZeroCanonicalLookup'
ENDPOINT = 'UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block000.certified'
NAMESPACE = ENDPOINT.rsplit('.',1)[0]

def raw(p): return p.read_text()
def read(p): return json.loads(raw(p))
def dumps(x): return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def ident(s):
 b=s.encode(); return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def clean(x): return {k:x[k] for k in ['path','blob','sha256','bytes'] if k in x}
def digestpin(x): return {k:x[k] for k in ['sha256','bytes']}

old=read(BASE/'source_pins_seedzero.json'); ctx=read(INPUT/'CONTEXT540.json'); base=read(INPUT/'CONTEXT538.json')
old_table=read(BASE/'FILE_TABLE.json'); source=raw(INPUT/'SOURCE03.lean'); audit=raw(INPUT/'AUDIT.txt')
source_handoff=read(INPUT/'SOURCE03_HANDOFF.json'); source_manifest=read(INPUT/'SOURCE03_MANIFEST.json')
closure=read(INPUT/'ACCEPTED_CLOSURE.json'); ids=read(INPUT/'IDENTITIES.json')
closure_names=sorted(x['module'] for x in closure['modules']) if isinstance(closure['modules'],list) else sorted(closure['modules'])
assert ident(source)==source_handoff['source']
assert ident(audit)==source_handoff['audit']
assert len(ctx['modules'])==540 and len(ctx['files'])==1260
assert len(base['modules'])==538 and len(base['files'])==1256
assert set(ctx['modules'])-set(base['modules'])=={HELPER,CANONICAL}
assert all(ctx['modules'][m]==v for m,v in base['modules'].items())
assert all(ctx['files'][m]==v for m,v in base['files'].items())
assert ctx['runtime']==base['runtime']
assert ident(raw(INPUT/'CONTEXT540.json'))==source_handoff['context540']

registry={r['path']:dict(r) for r in old_table['files']}
assert len(registry)==len(old_table['files'])
for path,pin in old['public_files'].items(): assert digestpin(registry[path])==pin
artifacts={}; text_by_path={}; checks=[]
def check(name,condition):
 checks.append({'name':name,'pass':bool(condition)})
 if not condition: raise AssertionError(name)
def register(pin):
 pin=clean(pin)
 if pin['path'] in registry:
  assert clean(registry[pin['path']])==pin, ('path conflict',pin['path'])
 else: registry[pin['path']]={**pin,'mode':'100644','role':'original_accepted_custody_alias'}
 return pin
def add(name,s,role='new_control',repo_path=None):
 path=repo_path or PKG+'/'+name
 pin={'path':path,**ident(s),'mode':'100644','role':role}
 assert path not in registry or clean(registry[path])==clean(pin), ('new path conflict',path)
 registry[path]=pin; artifacts[name]=pin; text_by_path[path]=s
 dest=OUT/name; dest.parent.mkdir(parents=True,exist_ok=True); dest.write_text(s)
 return clean(pin)
def addjson(name,obj,role='new_control'): return add(name,dumps(obj),role)
def visitpins(obj):
 if isinstance(obj,dict):
  if all(k in obj for k in ['path','blob','sha256','bytes']): register(obj)
  for value in obj.values(): visitpins(value)
 elif isinstance(obj,list):
  for value in obj: visitpins(value)
def delta(old_text,new_text,name,old_pin,new_pin):
 a=old_text.splitlines(keepends=True);b=new_text.splitlines(keepends=True)
 ops=[]
 for tag,i,j,k,l in difflib.SequenceMatcher(None,a,b,autojunk=False).get_opcodes():
  if tag!='equal': ops.append({'old_line_start':i,'new_line_start':k,'old':''.join(a[i:j]),'new':''.join(b[k:l])})
 def apply(text,reverse=False):
  lines=text.splitlines(keepends=True)
  for op in reversed(ops):
   i=op['new_line_start' if reverse else 'old_line_start']; x=op['new' if reverse else 'old'].splitlines(keepends=True); y=op['old' if reverse else 'new'].splitlines(keepends=True)
   assert lines[i:i+len(x)]==x
   lines[i:i+len(x)]=y
  return ''.join(lines)
 check(name+' exact forward',apply(old_text)==new_text)
 check(name+' exact inverse',apply(new_text,True)==old_text)
 return {'schema':'p196-positional-control-delta.v1','name':name,'original':old_pin,'current':new_pin,'edit_groups':ops,'forward_exact':True,'inverse_exact':True}
def change(s,a,b,n=None):
 count=s.count(a); assert count>0 and (n is None or count==n),(a,count,n)
 return s.replace(a,b)

context_pin=add('CONTEXT540.json',raw(INPUT/'CONTEXT540.json'),'exact_accepted_context')
base_context=clean(old['accepted_context']); base_helper=clean(old['restoration_helper'])
base_caller={'path':OLDPKG+'/source_pins_seedzero.json',**ident(raw(BASE/'source_pins_seedzero.json'))}
register(base_caller);register(base_context);register(base_helper)
group_entries=[];adapter_records=[]
for label,file,original_id in [
 ('composition','HELPER_GROUP_ORIGINAL.json',ids['prior_copy_group']),
 ('canonical','CANONICAL_GROUP_ORIGINAL.json',ids['canonical_copy_group'])]:
 original_raw=raw(INPUT/file); original=read(INPUT/file)
 assert ident(original_raw)==original_id
 original_pin=add('accepted/'+label+'/ORIGINAL_GROUP.json',original_raw,'unchanged_original_copy_group')
 adapter=copy.deepcopy(original); assert isinstance(adapter['evidence'],dict)
 adapter['evidence']=list(adapter['evidence'].values())
 assert set(adapter)==set(original) and all(adapter[k]==original[k] for k in original if k!='evidence')
 adapter_pin=addjson('accepted/'+label+'/GROUP_ADAPTER.json',adapter,'one_field_copy_group_adapter')
 group_entries.append({'group_pin':adapter_pin,'original_group_pin':original_pin,'group':adapter})
 adapter_records.append({'label':label,'original':original_pin,'adapter':adapter_pin,'changed_field':'evidence','old_type':'dictionary','new_type':'ordered values list','all_other_fields_exact':True})
 visitpins(adapter)
 check(label+' original completed targets',adapter['original_completed_targets']==adapter['modules'])
 check(label+' actual dependency basis',adapter['original_dependency_count']==538)
 check(label+' original root distinct',adapter['original_output']!='/home/runner/work/_temp/'+PREFIX+LANE)
 check(label+' original source and object',all(adapter['pairs'][m]['source']['sha256']==ctx['modules'][m]['source_sha256'] and adapter['pairs'][m]['object_sha256']==ctx['modules'][m]['object_sha256'] for m in adapter['modules']))
addjson('GROUP_ADAPTERS.json',{'schema':'p196-copy540-original-group-adapters.v1','adapters':adapter_records,'originals_unchanged':True})
plan={'schema':'p196-block000-copy540-plan.v1','status':'COPY_ONLY_ORIGINAL_ACCEPTED540','accepted_context':context_pin,'base_context':base_context,'base538_caller':base_caller,'base538_helper':base_helper,'added_order':[HELPER,CANONICAL],'groups':group_entries,'cohorts':{LANE:{'target_order':[MODULE],'audit_count':1}},'current_output_prefix':PREFIX,'scope':'Copy original538 unchanged, then only the accepted composition-helper and canonical-lookup pairs. Stage the new Block000 SOURCE03 only. Preserve the failed seed2 master.','old_proof_calls':0,'old_receipts_rewritten':False}
plan_pin=addjson('COPY_PLAN.json',plan)

old_wrapper=raw(BASE/'restore_accepted538.py'); wrapper=old_wrapper
wrapper=change(wrapper,wrapper.splitlines()[1],'"""Copy exact accepted540 through unchanged538 plus two original accepted pairs."""',1)
wrapper=change(wrapper,"CONTEXT_SHA = '"+base_context['sha256']+"'","CONTEXT_SHA = '"+context_pin['sha256']+"'",1)
wrapper=change(wrapper,"BASE534_SHA = '"+old['base534_context']['sha256']+"'","BASE538_SHA = '"+base_context['sha256']+"'",1)
wrapper=change(wrapper,"BASE_HELPER_SHA = '"+old['base534_restoration_helper']['sha256']+"'","BASE_HELPER_SHA = '"+base_helper['sha256']+"'",1)
a=wrapper.index('ADDED_ORDER = ['); b=wrapper.index('\nADDED = ',a)
wrapper=wrapper[:a]+'ADDED_ORDER = '+json.dumps([HELPER,CANONICAL],indent=2)+wrapper[b:]
wrapper=change(wrapper,'base534','base538');wrapper=change(wrapper,'BASE534','BASE538') if 'BASE534' in wrapper else wrapper
wrapper=change(wrapper,'recovery534','recovery538')
wrapper=change(wrapper,"len(ctx['modules']) == 538","len(ctx['modules']) == 540",1)
wrapper=change(wrapper,"len(ctx['files']) == 1256","len(ctx['files']) == 1260",1)
wrapper=change(wrapper,"len(base538['modules']) == 534 and len(base538['files']) == 1248","len(base538['modules']) == 538 and len(base538['files']) == 1256",1)
wrapper=change(wrapper,'# Its three accepted source slots are copied before their objects below.','# Its one canonical source slot is copied before its accepted object below.',1)
wrapper=change(wrapper,"assert group['original_dependency_count'] == 534","assert group['original_dependency_count'] == 538",1)
wrapper=change(wrapper,"assert group['original_master_status'] == 'passed'","assert group['original_master_status'] in {'passed', 'failed'}",1)
wrapper=change(wrapper,"old_plan['verified_dependency_count'] == 534","old_plan['verified_dependency_count'] == 538",1)
wrapper=change(wrapper,"len(old_plan['target_order']) == len(old_plan['targets']) == 3","len(old_plan['target_order']) == len(old_plan['targets']) == 1",1)
wrapper=change(wrapper,"run_name='unchanged_accepted534_original_pilot_source_staging'","run_name='unchanged_accepted538_original_canonical_source_staging'",1)
wrapper=change(wrapper,"recovery538['status'] == 'EXACT_534_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'","recovery538['status'] == 'EXACT_538_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'",1)
wrapper=change(wrapper,"base_recovery = recovery538['base296_recovery']","base_recovery = recovery538['base534_recovery']['base296_recovery']",1)
wrapper=change(wrapper,"assert master['completed_targets'] == group['modules']","assert master['completed_targets'] == group['original_completed_targets']",1)
wrapper=change(wrapper,"assert pins['target_order'] == group['modules']","assert pins['target_order'] == group['original_target_order']",1)
wrapper=change(wrapper,'len(expected_files) == 1256 + len(c[\'target_order\'])','len(expected_files) == 1260 + len(c[\'target_order\'])',1)
wrapper=change(wrapper,"'status': 'EXACT_538_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'","'status': 'EXACT_540_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS'",1)
wrapper=change(wrapper,"'copied_original_pairs': 534","'copied_original_pairs': 538",1)
wrapper=change(wrapper,"(out / 'accepted538-recovery.json')","(out / 'accepted540-recovery.json')",1)
wrapper_pin=add('restore_accepted540.py',wrapper)
wrapper_delta=delta(old_wrapper,wrapper,'copy540 wrapper',base_helper,wrapper_pin)
wrapper_delta['original_receipt_validator_qualification']='Only completed_targets and target_order references change to their exact original group fields; partial-master acceptance is not fabricated.'
addjson('WRAPPER_DELTA.json',wrapper_delta)

source_pin=add('sources/'+MODULE.replace('.','/')+'.lean',source,'new_uncompiled_source')
audit_pin=add('audits/RemainingSeedsBlock000.txt',audit,'one_exact_audit')
add('SOURCE_DELTA.json',raw(INPUT/'SOURCE03_DELTA.json'),'exact_source03_delta')
add('SOURCE_MANIFEST.json',raw(INPUT/'SOURCE03_MANIFEST.json'),'exact_source03_manifest')
add('SOURCE_HANDOFF.json',raw(INPUT/'SOURCE03_HANDOFF.json'),'exact_source03_handoff')
peer_pin=add('ROOT_SOURCE_PEER.json',raw(INPUT/'ROOT_SOURCE_PEER.json'),'independent_source_peer')
closure_pin=add('ACCEPTED_CLOSURE.json',raw(INPUT/'ACCEPTED_CLOSURE.json'),'accepted_import_closure')
original_failures={'schema':'p196-block000-ground-native-original-failures.v1','source01':{'blob':'3097cf94c73c676cd3ec72f4af260f1dede209e1','sha256':'6ac1432b3b6eb545f34b6138fdcad430c579d9bc6f6e29fe09511aaa5c9ae5a4','bytes':63385,'run_id':51857425442,'receipt_commit':'baae514f1990c19900dafd664411e95f493fe6fe'},'source02':source_handoff['original_failure'],'current_source03':source_handoff['source'],'old_failure_location':'UNKNOWN: first diagnostic absence cannot isolate lookup or monitor due to possible output buffering.','no_identical_retry':True,'old_failed_sources_preserved':True,'old_guard_reset':False,'context540_union':source_handoff['context540']}
addjson('ORIGINAL_FAILURES.json',original_failures)

old_gate=raw(BASE/'gate.py'); gate=old_gate
gate=change(gate,gate.splitlines()[1],'"""Block000 SOURCE03 changed-source pilot; all540 accepted pairs are copied only."""',1)
gate=change(gate,OLDPKG,PKG)
gate=change(gate,base_context['sha256'],context_pin['sha256'],1)
old_target=old['target_order'][0]
gate=change(gate,'TARGET_SOURCE_PINS = '+json.dumps({old_target:old['targets'][old_target]['source_sha256']},separators=(',',':')),'TARGET_SOURCE_PINS = '+json.dumps({MODULE:source_pin['sha256']},separators=(',',':')),1)
gate=change(gate,'TARGET_ENDPOINTS = '+json.dumps({old_target:old['targets'][old_target]['endpoints']},separators=(',',':')),'TARGET_ENDPOINTS = '+json.dumps({MODULE:[ENDPOINT]},separators=(',',':')),1)
gate=change(gate,'TARGET_AUDIT_NAMESPACES = '+json.dumps({old_target:old['targets'][old_target]['audit_namespace']},separators=(',',':')),'TARGET_AUDIT_NAMESPACES = '+json.dumps({MODULE:NAMESPACE},separators=(',',':')),1)
gate=change(gate,'LANE_TARGETS = '+json.dumps({'seedzero':[old_target]},separators=(',',':')),'LANE_TARGETS = '+json.dumps({LANE:[MODULE]},separators=(',',':')),1)
gate=change(gate,"c['verified_dependency_count'] == 538","c['verified_dependency_count'] == 540",1)
gate=change(gate,'d13-query13-seed-zero-canonical-',PREFIX,1)
gate=change(gate,"run_name='copy_only_accepted538'","run_name='copy_only_accepted540'",1)
gate=change(gate,'accepted538_recovery=recovery','accepted540_recovery=recovery',1)
gate=change(gate,"'verified_dependency_count': 538","'verified_dependency_count': 540",1)
gate_pin=add('gate.py',gate)
report=raw(BASE/'make_report.py')
report=change(report,"('seedzero',)","('block000',)")
report=change(report,'d13-query13-seed-zero-canonical-',PREFIX)
report=change(report,'Query13SeedZeroCanonical','Query13Block000GroundLookups')
report=change(report,OLDPKG,PKG)
report=change(report,"'accepted538-recovery.json',","'accepted538-recovery.json', 'accepted540-recovery.json',",1)
report_pin=add('make_report.py',report)
publisher=raw(BASE/'publish_lane.py')
publisher=change(publisher,'research/d13-query13-seed-zero-canonical-ci',BRANCH)
publisher=change(publisher,"('seedzero',)","('block000',)")
publisher=change(publisher,'Query13SeedZeroCanonical','Query13Block000GroundLookups')
publisher=change(publisher,'Record actual Query13 canonical Seed0 lookup ','Record actual Query13 Block000 ground-lookup source03 ',1)
publisher=change(publisher,'d13-query13-seed-zero-canonical-',PREFIX)
publisher_pin=add('publish_lane.py',publisher)
controller_delta={'schema':'p196-block000-controller-deltas.v1','parts':[delta(old_gate,gate,'gate',{'path':OLDPKG+'/gate.py',**ident(old_gate)},gate_pin),delta(raw(BASE/'make_report.py'),report,'report',{'path':OLDPKG+'/make_report.py',**ident(raw(BASE/'make_report.py'))},report_pin),delta(raw(BASE/'publish_lane.py'),publisher,'publisher',{'path':OLDPKG+'/publish_lane.py',**ident(raw(BASE/'publish_lane.py'))},publisher_pin)],'native_calls':0,'ref_actions':0}
controller_delta_pin=addjson('CONTROLLER_DELTA.json',controller_delta)

c=copy.deepcopy(old)
for k in ['target_order','source_split','current_source_factoring']:
 c['historical_canonical_'+k]=copy.deepcopy(c.get(k))
c.update(schema='p196-block000-ground-lookups-source03-native-plan.v1',branch=BRANCH,parent_commit=PARENT,original_source_commit='9deb11a41e73eaef56bd4b2185e358a0a22fb6df',verified_dependency_count=540,lane=LANE,target_order=[MODULE],targets={MODULE:{'source':'sources/'+MODULE.replace('.','/')+'.lean','object':'lib/'+MODULE.replace('.','/')+'.olean','source_sha256':source_pin['sha256'],'source_bytes':source_pin['bytes'],'source_blob':source_pin['blob'],'imports':source_handoff['imports'],'endpoints':[ENDPOINT],'audit_namespace':NAMESPACE,'public_source_path':source_pin['path']}},modules=ctx['modules'],files=copy.deepcopy(ctx['files']),controller_sha256=gate_pin['sha256'],accepted_context=context_pin,restoration_helper=wrapper_pin,copy_plan=plan_pin,base538_context=base_context,base538_original_caller=base_caller,base538_restoration_helper=base_helper,scope='Compile only the fresh changed-source Block000 SOURCE03 and audit its one certified endpoint. Copy exactly540 original accepted pairs. Preserve original failed sources and outcomes; no monitor/table/formatter evaluation, accepted proof replay, resource increase, or claimed failure localization.',source_split={'new_targets':1,'new_audits':1,'only_target':MODULE,'source03_manifest':source_manifest,'proof_region_changes':113,'closed_steps_unchanged':80,'boundary_rfl_unchanged':80,'diagnostic_checks_unchanged':96},current_source_factoring={'source03':source_pin,'canonical_zero_reused':CANONICAL,'composition_reused':HELPER,'root_source_peer':peer_pin,'old_failure_location':'unknown'},target_reachable_project_dependencies=closure_names,target_reachable_project_dependency_count=196)
c['files'][c['targets'][MODULE]['source']]={'sha256':source_pin['sha256'],'bytes':source_pin['bytes']}
assert len(c['files'])==1261
c['public_files']=copy.deepcopy(old['public_files'])
for path,pin in registry.items():
 if path in text_by_path or path not in {r['path'] for r in old_table['files']} or path==base_caller['path']:
  if path in c['public_files']: assert c['public_files'][path]==digestpin(pin)
  c['public_files'][path]=digestpin(pin)
for pin in [base_context,base_helper,base_caller]: c['public_files'][pin['path']]=digestpin(pin)
for entry in group_entries:
 def bindpins(x):
  if isinstance(x,dict):
   if all(k in x for k in ['path','blob','sha256','bytes']): c['public_files'][x['path']]=digestpin(x)
   for v in x.values():bindpins(v)
  elif isinstance(x,list):
   for v in x:bindpins(v)
 bindpins(entry)
pins_pin=add('source_pins_'+LANE+'.json',dumps(c),'current_caller')

old_workflow=raw(BASE/'workflow.yml'); workflow=old_workflow
workflow=change(workflow,'d13-query13-seed-zero-canonical','d13-query13-block000-ground-lookups')
workflow=change(workflow,OLDPKG,PKG)
workflow=change(workflow,'lane: seedzero','lane: '+LANE,1)
workflow=change(workflow,ident(raw(BASE/'source_pins_seedzero.json'))['sha256'],pins_pin['sha256'],1)
workflow=change(workflow,ident(raw(BASE/'make_report.py'))['sha256'],report_pin['sha256'],1)
workflow=change(workflow,ident(raw(BASE/'publish_lane.py'))['sha256'],publisher_pin['sha256'],1)
workflow=change(workflow,ident(raw(BASE/'CONTROLLER_DELTA.json'))['sha256'] if (BASE/'CONTROLLER_DELTA.json').exists() else '07c112d8202e4de11524a6d85e0b585947ef7fa25a9247f87203e131ede3c097',controller_delta_pin['sha256'],1)
workflow=change(workflow,'Verify only the new isolated canonical Seed0 lookup','Verify only changed-source Block000 ground lookups',1)
workflow_pin=add('workflow.yml',workflow,'inactive_workflow_template')
registry[WORKFLOW]={**workflow_pin,'path':WORKFLOW,'mode':'100644','role':'inactive_workflow_for_distinct_branch'}
addjson('WORKFLOW_DELTA.json',delta(old_workflow,workflow,'workflow',{'path':'.github/workflows/research-d13-query13-seed-zero-canonical-ci.yml',**ident(old_workflow)},{**workflow_pin,'installed_path':WORKFLOW}))

# Ordered top-level JSON changes retain the complete old caller and an exact inverse.
ops=[]
for k in old:
 if k not in c: ops.append({'op':'remove','key':k,'old':old[k]})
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
 d=v[op['key']] if 'subkey' in op else v; k=op.get('subkey',op['key'])
 if op['op']!='add':assert d[k]==op['old']
 if op['op']=='remove': del d[k]
 else:d[k]=op['new']
assert v==c
for op in reversed(ops):
 d=v[op['key']] if 'subkey' in op else v; k=op.get('subkey',op['key'])
 if op['op']=='add':del d[k]
 else:d[k]=op['old']
assert v==old
addjson('PINS_DELTA.json',{'schema':'p196-ordered-json-caller-delta.v1','original':base_caller,'current':pins_pin,'operations':ops,'forward_exact':True,'inverse_exact':True,'old_keys_order':list(old),'current_keys_order':list(c),'serialization':'ensure_ascii=False indent=2 newline'})

def functions(s):
 tree=ast.parse(s); lines=s.splitlines(keepends=True)
 return {n.name:''.join(lines[n.lineno-1:n.end_lineno]) for n in tree.body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
of,nf=functions(old_gate),functions(gate)
proof_names=[n for n in of if n not in ['validate_plan','main']]
check('ten unchanged proof routines',len(proof_names)==10 and all(of[n]==nf[n] for n in proof_names))
check('source exact reviewed bytes',ident(source)==source_handoff['source'])
check('source audit selector exact',audit.strip()==ENDPOINT and re.findall(r'^#print axioms\s+(.+)$',source,re.M)==[ENDPOINT])
check('source direct imports exact',re.findall(r'^import ([A-Za-z0-9_.]+)\s*$',source,re.M)==source_handoff['imports'])
check('old538 module rows exact',all(c['modules'][m]==v for m,v in old['modules'].items()))
check('old1256 accepted files exact',all(c['files'][m]==v for m,v in base['files'].items()))
check('old public pins exact',all(c['public_files'][m]==v for m,v in old['public_files'].items()))
check('gate status literal retained',c['status']=='PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT' and repr(c['status']) in gate)
check('only one target',list(c['targets'])==c['target_order']==[MODULE])
check('current target not accepted',MODULE not in c['modules'])
check('actual helper and canonical admitted',all(m in c['modules'] for m in [HELPER,CANONICAL]))
check('distinct current output roots',all('/home/runner/work/_temp/'+PREFIX+LANE!=e['group']['original_output'] for e in group_entries))
check('current report root consistent',all(PREFIX in s for s in [gate,report,publisher,workflow]))
check('compiler checker and resource constants exact',all(l in gate for l in old_gate.splitlines() if any(t in l for t in ['RLIMIT_','cpu = min(','wall=1210','warningAsError','LEAN_NUM_THREADS'])))
check('copy538 exact unchanged',ident(old_wrapper)=={k:base_helper[k] for k in ['blob','sha256','bytes']})
check('copy540 accepted pair selection exact',plan['added_order']==[HELPER,CANONICAL] and [x['group']['modules'] for x in group_entries]==[[HELPER],[CANONICAL]])
for entry in group_entries:
 g=entry['group']
 check(g['label']+' failed master qualified',g['original_master_status']==('failed' if HELPER in g['modules'] else 'passed'))
 check(g['label']+' original target order retained',g['original_target_order']==([HELPER,MODULE] if HELPER in g['modules'] else [CANONICAL]))
for name,s in [('gate',gate),('report',report),('publisher',publisher),('copy540',wrapper),('copy538',old_wrapper)]: ast.parse(s); check(name+' AST only',True)
import yaml
wf=yaml.load(workflow,Loader=yaml.BaseLoader)
check('one workflow matrix row',wf['jobs']['verify']['strategy']['matrix']['include']==[{'lane':LANE,'pins':pins_pin['sha256']}])
check('one workflow branch',wf['on']['push']['branches']==[BRANCH])
check('workflow resource and retry gates retained',wf['jobs']['verify']['timeout-minutes']=='165' and wf['concurrency']['cancel-in-progress']=='false')
check('finite input count',len(c['files'])==1261)
reached=set()
def reach(m):
 if m in reached:return
 assert m in c['modules'];reached.add(m)
 for d in c['modules'][m]['imports']:
  if d.startswith('P196.'):reach(d)
for d in source_handoff['imports']:reach(d)
check('closure196 exact',sorted(reached)==c['target_reachable_project_dependencies'] and len(reached)==196)
for path,pin in c['public_files'].items():check('public '+path,path in registry and digestpin(registry[path])==pin)
validator_start="    for entry in groups:\n        group = entry['group']\n        label = group['label']"
validator_end='    assert set(recovered) == ADDED\n'
ov=old_wrapper[old_wrapper.index(validator_start):old_wrapper.index(validator_end)]
nv=wrapper[wrapper.index(validator_start):wrapper.index(validator_end)]
check('validator only two exact references',nv.replace("group['original_completed_targets']","group['modules']").replace("group['original_target_order']","group['modules']")==ov)
syntax={'schema':'p196-inert-syntax-only.v1','status':'PASS','python_ast_only':['gate.py','make_report.py','publish_lane.py','restore_accepted540.py','unchanged restore_accepted538.py'],'workflow_yaml_parse':True,'restoration_calls':0,'compiler_calls':0,'proof_calls':0,'query_calls':0,'object_decodes':0}
addjson('SYNTAX.json',syntax)
static={'schema':'p196-block000-source03-native-static.v1','status':'PASS','checks':checks,'passed':len(checks),'failed':0,'proof_routines':{n:ident(of[n]) for n in proof_names},'validator':{'original':ident(ov),'current':ident(nv),'exact_changes':['master.completed_targets reference','pins.target_order reference'],'all_other_bytes_equal':True},'counts':{'accepted_modules':540,'accepted_files':1260,'input_files':1261,'reachable_accepted':196,'targets':1,'audits':1,'old_public_pins':len(old['public_files']),'current_public_pins':len(c['public_files'])},'scope':'Static data/string/AST checks only. No compiler, restoration helper, query, monitor or object decoder executed.'}
addjson('STATIC.json',static)
runtime={'schema':'p196-block000-source03-native-runtime-index.v1','status':'RUNTIME_FROZEN_NATIVE_NOT_INVOKED','package':PKG,'branch':BRANCH,'lane':LANE,'parent_receipt':PARENT,'parent_tree':PARENT_TREE,'target_order':[MODULE],'counts':static['counts'],'artifacts':artifacts.copy(),'source_root_peer':peer_pin,'source03':source_pin,'audit':audit_pin,'accepted_context':context_pin,'base538_caller':base_caller,'base538_helper':base_helper,'current_output':'/home/runner/work/_temp/'+PREFIX+LANE,'original_output_roots':[e['group']['original_output'] for e in group_entries],'native_calls':0,'restoration_calls':0,'ref_actions':0}
runtime_pin=addjson('RUNTIME_INDEX.json',runtime)
all_files=sorted(registry.values(),key=lambda r:r['path'])
table={'schema':'p196-block000-source03-native-file-table.v1','status':'PREPARED_NO_REF_ACTION','basis_tree':PARENT_TREE,'basis_file_table':ids['block000_baseline_filetable'],'basis_preserved_paths':len(old_table['files']),'files':all_files,'public_files':c['public_files'],'new_target_order':[MODULE],'accepted_context':context_pin,'counts':static['counts']}
table_pin=addjson('FILE_TABLE.json',table,'complete_declared_paths')
meta={'schema':'p196-block000-source03-local-builder-result.v1','directory':str(ROOT),'package':PKG,'branch':BRANCH,'lane':LANE,'parent':PARENT,'parent_tree':PARENT_TREE,'runtime_index':runtime_pin,'file_table':table_pin,'artifact_rows':artifacts,'tree_rows':sorted(registry.values(),key=lambda r:r['path']),'counts':static['counts'],'passed_static_checks':len(checks),'native_calls':0,'object_decodes':0}
(ROOT/'BUILD_RESULT.json').write_text(dumps(meta))
print(json.dumps({k:meta[k] for k in ['runtime_index','file_table','counts','passed_static_checks','native_calls']},indent=2))
