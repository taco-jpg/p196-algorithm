#!/usr/bin/env python3
"""Prepare inert copy353 controls and metadata. Never runs a control/proof body."""
import ast,copy,hashlib,json,re
from pathlib import Path
ROOT=Path(__file__).resolve().parent
BASE=ROOT/'baseline'
INVROOT=Path('/workspace/scratch/d13-depth11-bridge3-inventory/source01')
OUT=ROOT/'native'
OUT.mkdir(exist_ok=True)
PKG='research/ci/d13_query22_depth11_bridge3'
OLDPKG='research/ci/d13_query22_analytical16_left_source02'
SLUG='d13-query22-depth11-bridge3'
OLDSLUG='d13-query22-analytical16-left-source02'
BRANCH='research/'+SLUG+'-ci'
GUARD='query22_depth11_bridge3_native01'
REPORT='reports/research/Query22Depth11Bridge3'
OLDREPORT='reports/research/Query22Analytical16LeftSource02'
ROWS=[];REG={};PUBLIC={};LOCAL={}
def ck(name,ok,detail=None):
 ROWS.append({'check':name,'pass':bool(ok),'detail':detail})
 if not ok:raise AssertionError(name)
def jb(x):return (json.dumps(x,indent=2,ensure_ascii=False)+'\n').encode()
def pin(raw):return {'blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}
def clean(p):return {k:p[k] for k in ('blob','sha256','bytes')}
def register(path,p,public=True):
 entry={'path':path,**clean(p)}
 if path in REG:ck('same registered identity '+path,REG[path]==entry)
 REG[path]=entry
 if public:
  strict={k:p[k] for k in ('sha256','bytes')}
  if path in PUBLIC:ck('same public identity '+path,PUBLIC[path]==strict)
  PUBLIC[path]=strict
 return entry
def write(name,raw,public=True):
 if isinstance(raw,str):raw=raw.encode()
 f=OUT/name;f.parent.mkdir(parents=True,exist_ok=True)
 ck('new output absent '+name,not f.exists())
 f.write_bytes(raw);path=PKG+'/'+name;LOCAL[path]=str(f)
 return register(path,pin(raw),public)
def source_copy(src,name,expected,public=True):
 raw=Path(src).read_bytes();ck('exact local supplier '+str(src),pin(raw)==clean(expected))
 return write(name,raw,public)

invraw=(INVROOT/'BRIDGE3_INVENTORY.json').read_bytes();inv=json.loads(invraw)
ck('frozen bridge inventory',pin(invraw)=={'blob':'50ffcaa3d286758480a2ea361112cfa997ae4211','sha256':'55ed0ce1fcdcc616e0436397462529d8b8f89ce0c3226fc3a8c57b75ba60d43e','bytes':42564})
ctxraw=(INVROOT/'inputs/CONTEXT353.json').read_bytes();ctx=json.loads(ctxraw)
hraw=(INVROOT/'inputs/ACTUAL353_HANDOFF.json').read_bytes();handoff=json.loads(hraw)
graw=(INVROOT/'inputs/ACTUAL353_COPY_GROUP.json').read_bytes();group=json.loads(graw)
br=json.loads((INVROOT/'inputs/BASIS_RUNTIME16.json').read_bytes())
baseline_caller_raw=(BASE/'source_pins_chain.json').read_bytes();old= json.loads(baseline_caller_raw)
oldcp=json.loads((BASE/'COPY_PLAN.json').read_bytes());ft=json.loads((BASE/'FILE_TABLE.json').read_bytes())
closure=json.loads((INVROOT/'BRIDGE3_CLOSURE.json').read_bytes())
ck('actual353 context exact',pin(ctxraw)==clean(handoff['context']))
ck('actual353 group exact',pin(graw)==clean(handoff['copy_group']))
ck('actual353 closed four prefix',handoff['counts']['new_modules']==4 and handoff['counts']['new_audits']==9 and len(ctx['modules'])==353 and len(ctx['files'])==886)
ck('baseline349 caller exact',pin(baseline_caller_raw)==clean(br['controls']['caller']))
ck('baseline raw serialization preserved',jb(old)==baseline_caller_raw)
for key,name in [('wrapper','restore_accepted349.py'),('gate','gate.py'),('report','make_report.py'),('publisher','publish_lane.py'),('workflow','workflow.yml')]:
 ck('exact baseline '+key,pin((BASE/name).read_bytes())==clean(br['controls'][key]))
ck('baseline original groups14',len(old['accepted_after322_groups'])==14)
ck('baseline original groups disjoint root',group['original_output'] not in {g['original_output'] for g in old['accepted_after322_groups']})
ck('actual group complete source order',group['original_target_order']==old['target_order'])
ck('four exact passed prefix',group['modules']==group['original_completed_targets']==old['target_order'][:4])
for name,row in old['modules'].items():ck('preserve349module '+name,ctx['modules'][name]==row)
for path,p in json.loads((INVROOT/'inputs/CONTEXT349.json').read_bytes())['files'].items():ck('preserve878file '+path,ctx['files'][path]==p)
ck('four exact additions',set(ctx['modules'])-set(old['modules'])==set(group['modules']))
PUBLIC=copy.deepcopy(old['public_files'])
for x in ft['files']:REG[x['path']]={k:x[k] for k in ('path','blob','sha256','bytes')}
for field in ('file_table','prepared','path_readback'):
 p=handoff['restoration_reuse'][field];register(p['path'],p,False)
for key,p in br['controls'].items():register(p['path'],p,False)
baselinepins={}
for key,name in [('wrapper','restore_accepted349.py'),('gate','gate.py'),('report','make_report.py'),('publisher','publish_lane.py'),('caller','source_pins_chain.json'),('workflow','workflow.yml')]:
 baselinepins[key]=register(PKG+'/baseline/'+name,br['controls'][key])
baselinepins['runtime']=source_copy(INVROOT/'inputs/BASIS_RUNTIME16.json','baseline/RUNTIME_INDEX.json',handoff['restoration_reuse']['runtime_index'])
baselinepins['file_table']=register(PKG+'/baseline/FILE_TABLE.json',handoff['restoration_reuse']['file_table'])
baselinepins['copy_plan']=register(PKG+'/baseline/COPY_PLAN.json',br['copy_plan'])
context_pin=write('CONTEXT353.json',ctxraw)
group_pin=write('accepted/prefix4/ORIGINAL_GROUP.json',graw)
intake_pins={'handoff':write('accepted/prefix4/HANDOFF.json',hraw)}
for key,name,hkey in [('full','ACTUAL353_FULL.json','full_intake'),('byte','ACTUAL353_BYTE.json','byte_intake')]:
 intake_pins[key]=source_copy(INVROOT/'inputs'/name,'accepted/prefix4/'+('FULL_INTAKE.json' if key=='full' else 'BYTE_INTAKE.json'),handoff[hkey])
for p in list(group['records'].values())+list(group['evidence']):register(p['path'],p)
for spec in group['pairs'].values():
 for key in ('source','encoded_object'):register(spec[key]['path'],spec[key])
inventory_pin=write('BRIDGE3_INVENTORY.json',invraw)
closure_pin=write('IMPORT_CLOSURE.json',(INVROOT/'BRIDGE3_CLOSURE.json').read_bytes())
targets={};sources=[]
for t in inv['targets']:
 module=t['module'];leaf=module.rsplit('.',1)[1];directory=Path(t['directory'])
 sp=source_copy(directory/(leaf+'.lean'),'sources/'+module.replace('.','/')+'.lean',t['source'])
 ap=source_copy(directory/'AUDIT.txt','audits/'+leaf+'.txt',t['audit'])
 txt=(directory/(leaf+'.lean')).read_text();namespace=re.search(r'^namespace ([A-Za-z0-9_.]+)',txt,re.M).group(1)
 imports=re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',txt,re.M)
 names=re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',txt,re.M)
 names=[n if n.startswith(namespace+'.') else namespace+'.'+n for n in names]
 ck('target imports '+module,imports==t['imports']);ck('target audits '+module,names==t['endpoints'] and len(names)==t['expected_audits'])
 ck('source never accepted before '+module,module not in ctx['modules'])
 targets[module]={'source':t['source_input_path'],'object':t['output_object_path'],'source_blob':sp['blob'],'source_sha256':sp['sha256'],'source_bytes':sp['bytes'],'imports':imports,'endpoints':names,'audit':ap,'audit_namespace':namespace,'public_source_path':sp['path']}
 prov={k:register(PKG+'/source_provenance/'+leaf+'/'+k.upper()+'.json',t[k]) for k in ('manifest','handoff','peer')}
 sources.append({'module':module,'source':sp,'audit':ap,'endpoints':names,'imports':imports,'provenance':prov,'new_compilation':True,'native_acceptance':False})
order=inv['source_order']
ck('exact three order',order==list(targets) and len(order)==3)
ck('exact26audits',sum(len(t['endpoints']) for t in targets.values())==26)
reached=set()
def visit(n):
 if n in targets:
  for x in targets[n]['imports']:
   if x.startswith('P196.'):visit(x)
 else:
  ck('accepted import exists '+n,n in ctx['modules'])
  if n in reached:return
  reached.add(n)
  for x in ctx['modules'][n]['imports']:
   if x.startswith('P196.'):visit(x)
for n in order:visit(n)
ck('exact152acceptedclosure',len(reached)==152 and sorted(reached)==closure['accepted_modules'])
source_records_pin=write('SOURCE_RECORDS.json',jb({'scope':'Only three finite/linear source targets; all353 original accepted modules remain copy-only.','targets':sources,'source_order':order,'audit_count':26}))

class Edits:
 def __init__(self,text):self.original=text;self.text=text;self.groups=[]
 def change(self,before,after,label,count=1):
  ck('edit count '+label,self.text.count(before)==count,{'expected':count,'actual':self.text.count(before)})
  self.groups.append({'label':label,'before':before,'after':after,'occurrences':count});self.text=self.text.replace(before,after)
 def assignment(self,name,after):
  n=next(n for n in ast.parse(self.text).body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id==name)
  self.change(ast.get_source_segment(self.text,n),after,'assignment '+name)
 def close(self,label):
  s=self.text
  for g in reversed(self.groups):
   ck(label+' inverse count '+g['label'],s.count(g['after'])==g['occurrences']);s=s.replace(g['after'],g['before'])
  ck(label+' full inverse',s==self.original)
  return {'schema':'p196-exact-text-delta-v1','before':pin(self.original.encode()),'after':pin(self.text.encode()),'groups':self.groups,'forward_inverse_exact':True}
wrapper0=(BASE/'restore_accepted349.py').read_text();w=Edits(wrapper0)
added_node=next(n for n in ast.parse(wrapper0).body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='ADDED')
prior_added=ast.literal_eval(added_node.value.args[0]);added=prior_added+group['modules']
ck('exact31 additions after322',len(added)==31 and len(set(added))==31)
w.change('Copy-only349 from exact322 staging and twenty-seven original accepted pairs; only16 reviewed analytical sources are new.','Copy-only353 from exact322 staging and thirty-one original accepted pairs; only3 reviewed finite bridge sources are new.','wrapper description')
w.change("CONTEXT_SHA = '"+br['context']['sha256']+"'","CONTEXT_SHA = '"+context_pin['sha256']+"'",'context SHA')
w.change("BASE347_SHA = ","BASE349_SHA = '"+br['context']['sha256']+"'\nBASE347_SHA = ",'base349 SHA')
w.assignment('ADDED','ADDED = set('+json.dumps(added,indent=2)+')')
w.assignment('NEW','NEW = '+json.dumps(order,indent=2))
n=next(n for n in ast.parse(w.text).body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='PREFIX2')
prefix2=ast.get_source_segment(w.text,n)
w.change(prefix2,prefix2+'\nPREFIX4 = set('+json.dumps(group['modules'],indent=2)+')','new accepted prefix4')
w.change("    context_raw = public(c['accepted_context'])\n","    context_raw = public(c['accepted_context'])\n    base349_raw = public(c['base349_context'])\n    assert digest(base349_raw) == BASE349_SHA\n    base349 = json.loads(base349_raw)\n    assert len(base349['modules']) == 349 and len(base349['files']) == 878\n",'base349 independent full context')
w.change("len(ctx['modules']) == 349","len(ctx['modules']) == 353",'accepted module count')
w.change("len(ctx['files']) == 878","len(ctx['files']) == 886",'accepted file count')
w.change("    assert set(ctx['modules']) == set(base347['modules']) | PREFIX2","    assert set(base349['modules']) == set(base347['modules']) | PREFIX2\n    assert not PREFIX4 & set(base349['modules'])\n    assert set(ctx['modules']) == set(base349['modules']) | PREFIX4",'exact accepted four union')
w.change('profile334, base339, base342, base347):','profile334, base339, base342, base347, base349):','preserve complete349 context rows')
w.change('Copy those four originals and twenty-three further accepted model/API objects, then stage16 new sources.','Copy those four originals and twenty-seven further accepted model/API objects, then stage3 new sources.','copy-only comment')
w.change("len(c['accepted_after322_groups']) == 14","len(c['accepted_after322_groups']) == 15",'fifteen original groups',2)
w.change('All twenty-seven exact accepted additions are now restored.','All thirty-one exact accepted additions are now restored.','addition count comment')
w.change('Stage only the16 reviewed analytical sources.','Stage only the3 reviewed finite bridge sources.','new source comment')
w.change('len(expected_files) == 894','len(expected_files) == 889','staged file count')
w.change('EXACT_349_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS','EXACT_353_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS','recovery status')
w.change("        'base347_context_sha256': digest(base347_raw),","        'base349_context_sha256': digest(base349_raw),\n        'base347_context_sha256': digest(base347_raw),",'base349 recovery binding')
w.change("(out / 'accepted349-recovery.json')","(out / 'accepted353-recovery.json')",'recovery filename')
wd=w.close('wrapper');wrapper_pin=write('restore_accepted353.py',w.text)
validator=wrapper0[wrapper0.index("    for group in c['accepted_after322_groups']:"):wrapper0.index('    assert set(recovered) == ADDED')]
ck('complete8534 old validator pin',pin(validator.encode())['sha256']==oldcp['full_original_validator']['sha256'] and len(validator.encode())==8534)
ck('complete8534 validator unchanged',w.text.count(validator)==1)
wrapper_delta_pin=write('WRAPPER_DELTA.json',jb(wd))
gate0=(BASE/'gate.py').read_text();g=Edits(gate0)
g.change('Analytical16 sources only; all349 original accepted pairs remain copy-only.','Finite bridge3 sources only; all353 original accepted pairs remain copy-only.','gate description')
g.change(OLDPKG,PKG,'gate package')
g.change(br['context']['sha256'],context_pin['sha256'],'gate context SHA')
g.assignment('TARGET_SOURCE_PINS','TARGET_SOURCE_PINS = '+json.dumps({n:targets[n]['source_sha256'] for n in order},indent=2))
g.assignment('TARGET_ENDPOINTS','TARGET_ENDPOINTS = '+json.dumps({n:targets[n]['endpoints'] for n in order},indent=2))
g.assignment('TARGET_AUDIT_NAMESPACES','TARGET_AUDIT_NAMESPACES = '+json.dumps({n:targets[n]['audit_namespace'] for n in order},indent=2))
g.assignment('LANE_TARGETS','LANE_TARGETS = '+json.dumps({'chain':order},indent=2))
g.change("c['verified_dependency_count'] == 349","c['verified_dependency_count'] == 353",'validate_plan count only')
g.change(OLDSLUG,SLUG,'gate output directory')
g.change("run_name='copy_only_accepted349'","run_name='copy_only_accepted353'",'restorer invocation label')
g.change('accepted349_recovery=recovery','accepted353_recovery=recovery','current recovery key')
g.change("'verified_dependency_count': 349","'verified_dependency_count': 353",'preflight count')
gd=g.close('gate');gate_pin=write('gate.py',g.text)
report0=(BASE/'make_report.py').read_text();rp=Edits(report0)
rp.change(OLDSLUG,SLUG,'report output directory');rp.change(OLDREPORT,REPORT,'report directory');rp.change(OLDPKG,PKG,'report source package')
rp.change("'accepted349-recovery.json',","'accepted349-recovery.json', 'accepted353-recovery.json',",'preserve new recovery')
rd=rp.close('report');report_pin=write('make_report.py',rp.text)
publisher0=(BASE/'publish_lane.py').read_text();pub=Edits(publisher0)
pub.change('research/'+OLDSLUG+'-ci',BRANCH,'publisher branch')
pub.change(OLDREPORT,REPORT,'publisher report prefix')
pub.change('Record actual Query22 analytical16 Left SOURCE02 verification ','Record actual Query22 depth11 finite bridge3 verification ','publisher message')
pub.change("('"+OLDSLUG+"-' + lane)","('"+SLUG+"-' + lane)",'publisher runtime output')
pd=pub.close('publisher');publisher_pin=write('publish_lane.py',pub.text)
def func(text,name):
 n=next(n for n in ast.parse(text).body if isinstance(n,ast.FunctionDef) and n.name==name)
 return ast.get_source_segment(text,n)
verification_names=['sha','utc','atomic','query','imports','run','audit_axioms','download_pinned_artifact','verify_input_files','run_targets']
for n in verification_names:ck('unchanged complete routine '+n,func(gate0,n)==func(g.text,n))
ck('validate_plan only accepted count',func(gate0,'validate_plan').replace("c['verified_dependency_count'] == 349","c['verified_dependency_count'] == 353")==func(g.text,'validate_plan'))
controller_delta_pin=write('CONTROLLER_DELTA.json',jb({'schema':'p196-depth11-bridge3-controls-delta-v1','gate':gd,'report':rd,'publisher':pd,'unchanged_ten_routines':verification_names,'validator':oldcp['full_original_validator'],'execution_calls':0}))
groups=copy.deepcopy(old['accepted_after322_groups'])+[copy.deepcopy(group)]
ck('all prior14 groups exact',groups[:-1]==old['accepted_after322_groups'])
ck('new group exact',groups[-1]==group and isinstance(group['evidence'],list))
counts={'accepted_modules':353,'accepted_files':886,'staged_files':889,'accepted_imports':152,'targets':3,'audits':26,'original_copy_groups':15}
spec_pin=write('TARGET_SPEC.json',jb({'schema':'p196-depth11-bridge3-target-spec-v1','status':'SOURCE_REVIEWED_NATIVE_PENDING','target_order':order,'targets':targets,'accepted_context':context_pin,'counts':counts,'source_records':source_records_pin,'source_inventory':inventory_pin}))
copy_plan={'schema':'p196-copy353-original-pairs-plan-v1','status':'ACTUAL353_COPY_ONLY_NATIVE3_PENDING','context':context_pin,'base349':old['accepted_context'],'baseline_copy_plan':baselinepins['copy_plan'],'unchanged_base322_delegate':oldcp['unchanged_base322_delegate'],'accepted_after322_groups':groups,'additional_modules':added,'counts':counts,'newly_added_prefix':group['modules'],'original_prefix_group':group_pin,'original_prefix_custody':intake_pins,'native_targets':order,'full_original_validator':oldcp['full_original_validator'],'all_original_group_records_preserved':True,'all_original349_complete_rows_preserved':True,'original_calls':0,'helper_calls':0,'proof_calls':0,'native_calls':0,'ref_actions':0}
copy_plan_pin=write('COPY_PLAN.json',jb(copy_plan))
plan={'schema':'p196-depth11-bridge3-native-plan-v1','status':'INERT_EXACT_INPUTS_AND_SOURCES_PREPARED_NATIVE_PENDING','repository':'taco-jpg/p196-algorithm','package':PKG,'branch':BRANCH,'parent':handoff['receipt_commit'],'parent_tree':handoff['receipt_tree'],'original_source_commit':handoff['source_commit'],'guard_label_only':GUARD,'guard_created':False,'activation_owner':'Root','counts':counts,'accepted_context':context_pin,'original_group':group_pin,'closed_original_intake':intake_pins,'source_inventory':inventory_pin,'source_records':source_records_pin,'target_spec':spec_pin,'closure':closure_pin,'copy_plan':copy_plan_pin,'baseline':baselinepins,'wrapper_delta':wrapper_delta_pin,'controller_delta':controller_delta_pin,'limits':br['limits'],'scope':'Compile only FiniteBridge, FiniteRestriction and LinearEquivalence in order. Copy all353 accepted modules, including actual ShiftedTenthBoundary. Remaining12 and first17 are separate inactive queues. No solver call is part of this native cohort.','original_provider_calls':0,'proof_calls':0,'ref_actions':0}
plan_pin=write('PLAN.json',jb(plan))
c=copy.deepcopy(old)
c['schema']='p196-query22-depth11-bridge3-native.v1';c['branch']=BRANCH;c['parent_commit']=handoff['receipt_commit'];c['original_source_commit']=handoff['source_commit']
c['verified_dependency_count']=353;c['restoration_helper']=wrapper_pin;c['controller_sha256']=gate_pin['sha256']
c['accepted_context']=context_pin;c['base349_context']=copy.deepcopy(old['accepted_context'])
c['modules']=copy.deepcopy(ctx['modules']);c['files']=copy.deepcopy(ctx['files'])
c['target_order']=order;c['targets']=targets
for n in order:
 t=targets[n];ck('new target source absent '+n,t['source'] not in c['files'])
 c['files'][t['source']]={'sha256':t['source_sha256'],'bytes':t['source_bytes']}
c['target_reachable_project_dependencies']=sorted(reached);c['target_reachable_project_dependency_count']=152
c['accepted_after322_groups']=groups;c['scope']=plan['scope']
c['query22_depth11_bridge3_preparation']={'status':'PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT','plan':plan_pin,'context':context_pin,'base349_context':c['base349_context'],'copy_plan':copy_plan_pin,'target_spec':spec_pin,'import_closure':closure_pin,'closed_original':intake_pins,'source_records':source_records_pin,'wrapper_delta':wrapper_delta_pin,'controller_delta':controller_delta_pin,'baseline':baselinepins,'counts':counts,'guard_label_only':GUARD,'guard_created':False,'activation_owner':'Root','historical_last_source_delta_retained_as_provenance_only':True,'native_calls':0}
c['public_files']=copy.deepcopy(PUBLIC)
ck('all5841 old public records exact',len(old['public_files'])==5841 and all(c['public_files'][k]==v for k,v in old['public_files'].items()))
ck('all strict public shapes',all(set(v)=={'sha256','bytes'} for v in c['public_files'].values()))
ck('actual353 modules exact',c['modules']==ctx['modules']);ck('889 staged files',len(c['files'])==889)
ck('152 imports and3targets26audits',c['target_reachable_project_dependencies']==closure['accepted_modules'] and len(c['target_order'])==3 and sum(len(t['endpoints']) for t in c['targets'].values())==26)
caller_raw=jb(c);ck('caller below8MiB',len(caller_raw)<8*1024**2,len(caller_raw))
caller_pin=write('source_pins_chain.json',caller_raw,False)
ops=[];key_orders=[]
def diff(a,b,path=()):
 if isinstance(a,dict) and isinstance(b,dict):
  if list(a)!=list(b):key_orders.append({'path':list(path),'before':list(a),'after':list(b)})
  for k in a:
   if k not in b:ops.append({'op':'remove','path':list(path+(k,)),'before':a[k]})
   else:diff(a[k],b[k],path+(k,))
  for k in b:
   if k not in a:ops.append({'op':'add','path':list(path+(k,)),'after':b[k]})
 elif isinstance(a,list) and isinstance(b,list) and len(b)>=len(a) and b[:len(a)]==a:
  for i in range(len(a),len(b)):ops.append({'op':'add','path':list(path+(i,)),'after':b[i]})
 elif a!=b:ops.append({'op':'replace','path':list(path),'before':a,'after':b})
def at(doc,path):
 for k in path:doc=doc[k]
 return doc
def apply_ops(doc,reverse=False):
 doc=copy.deepcopy(doc)
 for i,o in enumerate(reversed(ops) if reverse else ops):
  parent=at(doc,o['path'][:-1]);k=o['path'][-1];kind=o['op']
  if kind=='replace':
   prior=o['after' if reverse else 'before'];new=o['before' if reverse else 'after']
   ck('caller replace precondition '+str((reverse,i)),parent[k]==prior);parent[k]=copy.deepcopy(new)
  elif (kind=='add') != reverse:
   new=o['after' if kind=='add' else 'before']
   ck('caller add precondition '+str((reverse,i)),k==len(parent) if isinstance(parent,list) else k not in parent)
   if isinstance(parent,list):parent.append(copy.deepcopy(new))
   else:parent[k]=copy.deepcopy(new)
  else:
   prior=o['before' if kind=='remove' else 'after']
   ck('caller remove precondition '+str((reverse,i)),parent[k]==prior);del parent[k]
 for rec in reversed(key_orders):
  d=at(doc,rec['path']);keys=rec['before' if reverse else 'after']
  ck('caller exact keyset '+str((reverse,rec['path'])),set(d)==set(keys))
  ordered={k:d[k] for k in keys};d.clear();d.update(ordered)
 return doc
diff(old,c)
ck('caller full UTF8 forward',jb(apply_ops(old))==caller_raw)
ck('caller full UTF8 inverse',jb(apply_ops(c,True))==baseline_caller_raw)
caller_delta_pin=write('CALLER_DELTA.json',jb({'schema':'p196-exact-json-caller-delta-v1','before':pin(baseline_caller_raw),'after':pin(caller_raw),'operations':ops,'key_orders':key_orders,'serialization':{'indent':2,'ensure_ascii':False,'final_newline':True},'forward_inverse_exact':True}),False)
workflow0=(BASE/'workflow.yml').read_text();wf=Edits(workflow0)
wf.change(OLDSLUG,SLUG,'workflow live cohort identifiers',12)
wf.change(OLDPKG,PKG,'workflow current package',5)
wf.change('Verify16 analytical sources with accepted dependencies','Verify3 finite bridge sources with accepted dependencies','workflow target label')
wf.change(br['controls']['caller']['sha256'],caller_pin['sha256'],'workflow caller hash')
wf.change(br['controls']['report']['sha256'],report_pin['sha256'],'workflow report hash')
wf.change(br['controls']['publisher']['sha256'],publisher_pin['sha256'],'workflow publisher hash')
wf.change(br['deltas']['controllers']['sha256'],controller_delta_pin['sha256'],'workflow controller delta hash')
wfd=wf.close('workflow')
workflow_path='.github/workflows/research-'+SLUG+'-ci.yml'
(OUT/'workflow.yml').write_text(wf.text)
workflow_pin=register(workflow_path,pin(wf.text.encode()),False);LOCAL[workflow_path]=str(OUT/'workflow.yml')
workflow_delta_pin=write('WORKFLOW_DELTA.json',jb(wfd),False)
ck('workflow no old runtime prefix',OLDSLUG not in wf.text and OLDPKG not in wf.text)
ck('workflow exact12 current identifiers',wf.text.count(SLUG)==12)
ck('workflow branch literal',('branches: ['+BRANCH+']') in wf.text)
ck('workflow exactly one lane',wf.text.count('- lane: chain')==1)
for name,text in [('gate',g.text),('report',rp.text),('publisher',pub.text)]:
 ck(name+' current runtime root',SLUG in text and OLDSLUG not in text)
ck('workflow original caps',all(s in wf.text for s in ['timeout-minutes: 165','timeout-minutes: 155','ulimit -v 8388608','LEAN_NUM_THREADS: "1"']))
ck('workflow does not alter old verifier body',wfd['before']==clean(br['controls']['workflow']))
required=[]
for key in sorted(set(re.findall(r"public\(c\['([^']+)'\]\)",w.text))):required.append(('caller.'+key,c[key]))
for i,gr in enumerate(groups):
 for key,p in gr['records'].items():required.append(('group'+str(i)+'.record.'+key,p))
 for j,p in enumerate(gr.get('evidence',[])):required.append(('group'+str(i)+'.evidence.'+str(j),p))
 for module,pair in gr['pairs'].items():
  for key in ('source','encoded_object'):required.append(('group'+str(i)+'.'+module+'.'+key,pair[key]))
for module,t in targets.items():required.append(('newsource.'+module,{'path':t['public_source_path'],'sha256':t['source_sha256'],'bytes':t['source_bytes']}))
for name,p in required:
 ck('wrapper exact public dictionary '+name,c['public_files'].get(p['path'])=={'sha256':p['sha256'],'bytes':p['bytes']})
ck('no source target accepted',not(set(order)&set(ctx['modules'])))
ck('all31 copied additions unique',set(added)=={m for gr in groups for m in gr['modules']} and len(added)==31)
ck('no repeated original output roots',len({gr['original_output'] for gr in groups})==15)
ck('original prefix order exact',groups[-1]['original_target_order']==old['target_order'])
ck('all original prior modules/records retained',groups[:-1]==old['accepted_after322_groups'])
null_pins={k:v for k,v in ctx['files'].items() if v['bytes'] is None}
ck('two original null lengths preserved',len(null_pins)==2 and all(c['files'][k]==v for k,v in null_pins.items()),null_pins)
for k,v in c['public_files'].items():
 ck('public strict shape '+k,set(v)=={'sha256','bytes'})
 ck('public exact registered pin '+k,k in REG and v=={q:REG[k][q] for q in ('sha256','bytes')})
for k,v in old['public_files'].items():ck('original public pin retained '+k,c['public_files'][k]==v)
for k,v in ctx['files'].items():ck('accepted input file exact '+k,c['files'][k]==v)
for n in order:
 for dep in targets[n]['imports']:
  if dep.startswith('P196.'):ck('topological new import '+n+' '+dep,dep in ctx['modules'] or dep in order[:order.index(n)])
ck('unchanged exact compiler checker publication inputs',all(c[k]==old[k] for k in ('expected_compiler_sha256','expected_checker_sha256','checker_source_commit','publication_helper')))
ck('all original caps unchanged',br['limits']=={'cpu_seconds':1200,'wall_seconds':1210,'address_space_bytes':8589934592,'threads':1,'object_limit_bytes':33554432,'publication_cap':32})
ck('unchanged 32MiB object guard','32 * 1024**2' in w.text)
ck('unchanged publication helper with inherited text cap',c['publication_helper']==old['publication_helper'] and c['publication_helper']['sha256']=='dc6a3e64ca95e12ddff476151d62ee91338085d60772de9459193670a06831a3')
syntax=[]
for name,text in [('restore_accepted353.py',w.text),('gate.py',g.text),('make_report.py',rp.text),('publish_lane.py',pub.text)]:
 tree=ast.parse(text,filename=name)
 syntax.append({'file':name,'sha256':pin(text.encode())['sha256'],'ast_nodes':sum(1 for _ in ast.walk(tree)),'status':'PASS_PARSE_ONLY_NO_BODY'})
import yaml
wy=yaml.safe_load(wf.text);on=wy.get('on',wy.get(True))
ck('YAML exact sole push branch',on['push']['branches']==[BRANCH] and set(on)=={'push'})
ck('YAML inherited job time limits',wy['jobs']['verify']['timeout-minutes']==165)
ck('YAML exact caller digest',wy['jobs']['verify']['strategy']['matrix']['include']==[{'lane':'chain','pins':caller_pin['sha256']}])
syntax.append({'file':'workflow.yml','sha256':workflow_pin['sha256'],'status':'PASS_YAML_PARSE_ONLY_NO_BODY'})
syntax_pin=write('SYNTAX_ONLY.json',jb({'status':'PASS','parses':syntax,'runtime_body_calls':0,'compiler_calls':0}),False)
counts.update(old_public_pins=len(old['public_files']),current_public_pins=len(c['public_files']))
checks_count=len(ROWS)
evidence_pin=write('STATIC_EVIDENCE.json',jb({'schema':'p196-bridge3-inert-static-evidence-v1','status':'PASS','checks':ROWS,'frozen_check_count':checks_count,'execution_scope':'Metadata transformations, exact comparison, AST/YAML parse only. No authored runtime/helper/proof body executed.'}),False)
static_pin=write('STATIC_CHECKS.json',jb({'status':'PASS','frozen_check_count':checks_count,'counts':counts,'deltas':{'wrapper_groups':len(wd['groups']),'gate_groups':len(gd['groups']),'report_groups':len(rd['groups']),'publisher_groups':len(pd['groups']),'workflow_groups':len(wfd['groups']),'caller_operations':len(ops),'caller_key_orders':len(key_orders)},'public_dictionary_comparisons':len(required),'unchanged_verifier_functions':verification_names,'validator_bytes':8534,'null_object_lengths_preserved':null_pins,'syntax':syntax_pin,'evidence':evidence_pin,'runtime_body_calls':0,'original_provider_calls':0,'carrier_reads':0,'decodes':0,'ref_actions':0}),False)
controls={'wrapper':wrapper_pin,'gate':gate_pin,'report':report_pin,'publisher':publisher_pin,'caller':caller_pin,'workflow':workflow_pin}
deltas={'wrapper':wrapper_delta_pin,'controllers':controller_delta_pin,'caller':caller_delta_pin,'workflow':workflow_delta_pin}
baseline_paths={x['path'] for x in ft['files']}
current_files=[v for k,v in REG.items() if k not in baseline_paths]
runtime={'schema':'p196-depth11-bridge3-native-runtime-v1','status':'FROZEN_INERT_NATIVE_PENDING','repository':plan['repository'],'package':PKG,'parent':plan['parent'],'parent_tree':plan['parent_tree'],'branch':BRANCH,'guard_label_only':GUARD,'guard_created':False,'output_prefix':SLUG,'report_prefix':REPORT,'counts':counts,'baseline':baselinepins,'context':context_pin,'copy_plan':copy_plan_pin,'closed_prefix_group':group_pin,'closure':closure_pin,'source_records':sources,'target_order':order,'targets':targets,'controls':controls,'deltas':deltas,'plan':plan_pin,'target_spec':spec_pin,'static':static_pin,'static_evidence':evidence_pin,'syntax':syntax_pin,'limits':br['limits'],'source_inventory':inventory_pin,'original_closed_intake':intake_pins,'original_closed_receipt':handoff['receipt_commit'],'unchanged':{'original_validator':oldcp['full_original_validator'],'ten_verifier_functions':verification_names,'validate_plan':'Only dependency count349 to353','all349_complete_module_records':True,'all878_prior_file_pins':True,'all5841_prior_public_records':True,'all14_prior_original_groups':True,'original_base322_delegate_and_caller':True,'publication_helper':old['publication_helper']},'files':current_files,'static_checks':checks_count,'remote_raw_readbacks_pending':True,'operations':{'runtime_helper':0,'proof':0,'compiler':0,'original_provider':0,'carrier_read':0,'decode':0,'solver':0,'ref':0},'activation_owner':'Root','independent_peer_may_bind_externally':True,'final_tree_binding_pending':True,'scope_exclusions':['remaining12/30','first17/54','local scalar leaf adoption']}
runtime_pin=write('RUNTIME_INDEX.json',jb(runtime),False)
request={'schema':'p196-depth11-bridge3-review-request-v1','runtime':runtime_pin,'scope':'Narrow copy353/caller/controller/workflow review. Reuse exact349 baseline and original353 closed custody; no original acquisition, helper or proof body.','counts':counts,'baseline':baselinepins,'controls':controls,'deltas':deltas,'static':static_pin,'source_peers':[s['provenance']['peer'] for s in sources],'candidate':None,'tree':None,'activation_owner':'Root','guard_created':False}
request_pin=write('REVIEW_REQUEST.json',jb(request),False)
registry={'schema':'p196-bridge3-publication-registry-v1','parent':plan['parent'],'parent_tree':plan['parent_tree'],'package':PKG,'runtime':runtime_pin,'review_request':request_pin,'files':list(REG.values()),'local_files':LOCAL,'public_files':c['public_files'],'counts':counts,'operations':runtime['operations']}
(ROOT/'PUBLICATION_REGISTRY.json').write_bytes(jb(registry))
(ROOT/'FROZEN_PINS.json').write_bytes(jb({'runtime':runtime_pin,'request':request_pin,'controls':controls,'deltas':deltas,'static':static_pin,'counts':counts,'registry_entries':len(REG),'local_files':len(LOCAL),'frozen_checks':checks_count}))
print(json.dumps({'status':'FROZEN_INERT','runtime':runtime_pin,'review_request':request_pin,'counts':counts,'checks':checks_count,'deltas':{'wrapper':len(wd['groups']),'gate':len(gd['groups']),'report':len(rd['groups']),'publisher':len(pd['groups']),'workflow':len(wfd['groups']),'caller':len(ops),'key_orders':len(key_orders)},'public_comparisons':len(required),'registry_entries':len(REG),'local_files':len(LOCAL)},indent=2))
