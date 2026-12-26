#!/usr/bin/env python3
"""Prepare SOURCE02 bridge controls as inert text/JSON, without runtime calls."""
import ast, copy, hashlib, json, re
from pathlib import Path
ROOT=Path(__file__).resolve().parent
BASE=Path('/workspace/scratch/d13-packet-depth11-bridge3-native/native')
REPAIR=Path('/workspace/scratch/d13-history-depth11-finite-bridge-source02')
OUT=ROOT/'native'; OUT.mkdir(parents=True,exist_ok=True)
OLDPKG='research/ci/d13_query22_depth11_bridge3'
PKG='research/ci/d13_query22_depth11_bridge3_source02'
OLDSLUG='d13-query22-depth11-bridge3'
SLUG='d13-query22-depth11-bridge3-source02'
OLDREPORT='reports/research/Query22Depth11Bridge3'
REPORT='reports/research/Query22Depth11Bridge3Source02'
BRANCH='research/'+SLUG+'-ci'
GUARD='query22_depth11_bridge3_source02_native01'
PARENT='6370806decb5096481dd2298afbb342b88d75711'
PARENT_TREE='2d81801ed2d2476ddebfe8bcc55e04f1eaea4dd9'
ORIGINAL='8808b7fbce87fd6dab49686b47ca70311d83bc5b'
ROWS=[]; REG={}; LOCAL={}
def ck(name,ok,detail=None):
 ROWS.append({'check':name,'pass':bool(ok),'detail':detail})
 if not ok:raise AssertionError(name)
def jb(x):return (json.dumps(x,indent=2,ensure_ascii=False)+'\n').encode()
def pin(raw):
 if isinstance(raw,str):raw=raw.encode()
 return {'blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}
def clean(p):return {k:p[k] for k in ('blob','sha256','bytes')}
def register(path,p,public=True):
 row={'path':path,**clean(p)}
 if path in REG:ck('same registered identity '+path,REG[path]==row)
 REG[path]=row
 if public:
  strict={k:p[k] for k in ('sha256','bytes')}
  if path in PUBLIC:ck('same public identity '+path,PUBLIC[path]==strict)
  PUBLIC[path]=strict
 return row
def write(name,raw,public=True):
 if isinstance(raw,str):raw=raw.encode()
 p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True)
 ck('new inert output absent '+name,not p.exists());p.write_bytes(raw)
 path=PKG+'/'+name;LOCAL[path]=str(p)
 return register(path,pin(raw),public)
class Edits:
 def __init__(self,text):self.original=text;self.text=text;self.groups=[]
 def change(self,before,after,label,count=1):
  ck('edit count '+label,self.text.count(before)==count,{'expected':count,'actual':self.text.count(before)})
  self.groups.append({'label':label,'before':before,'after':after,'occurrences':count});self.text=self.text.replace(before,after)
 def close(self,label):
  s=self.text
  for g in reversed(self.groups):
   ck(label+' inverse occurrence '+g['label'],s.count(g['after'])==g['occurrences']);s=s.replace(g['after'],g['before'])
  ck(label+' complete inverse',s==self.original)
  return {'schema':'p196-exact-text-delta-v1','before':pin(self.original),'after':pin(self.text),'groups':self.groups,'forward_inverse_exact':True}
def func(text,name):
 node=next(n for n in ast.parse(text).body if isinstance(n,ast.FunctionDef) and n.name==name)
 return ast.get_source_segment(text,node)
runtime=json.loads((BASE/'RUNTIME_INDEX.json').read_bytes())
handoff=json.loads((BASE/'HANDOFF.json').read_bytes())
oldraw=(BASE/'source_pins_chain.json').read_bytes();old=json.loads(oldraw)
context_raw=(BASE/'CONTEXT353.json').read_bytes();ctx=json.loads(context_raw)
ft_raw=(BASE/'FILE_TABLE.json').read_bytes();ft=json.loads(ft_raw)
cpraw=(BASE/'COPY_PLAN.json').read_bytes();cp=json.loads(cpraw)
source_records=json.loads((BASE/'SOURCE_RECORDS.json').read_bytes())
repair=json.loads((REPAIR/'HANDOFF.json').read_bytes())
PUBLIC=copy.deepcopy(old['public_files'])
ck('baseline caller exact',pin(oldraw)==clean(runtime['controls']['caller']))
ck('baseline caller serialization exact',jb(old)==oldraw)
ck('baseline runtime exact',pin((BASE/'RUNTIME_INDEX.json').read_bytes())==clean(handoff['runtime']))
ck('baseline file table exact',pin(ft_raw)==clean(handoff['file_table']))
ck('actual353 context exact',pin(context_raw)==clean(runtime['context'])==clean(repair['actual_input_context']))
ck('actual353 counts',len(ctx['modules'])==353 and len(ctx['files'])==886)
ck('actual353 module rows',old['modules']==ctx['modules'])
ck('copy plan exact',pin(cpraw)==clean(runtime['copy_plan']))
ck('original15 complete groups',len(old['accepted_after322_groups'])==15 and old['accepted_after322_groups']==cp['accepted_after322_groups'])
ck('original strict status',old['status']=='PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT')
ck('repair failure receipt',repair['receipt']==PARENT and repair['run']==52013844249)
for row in ft['files']:REG[row['path']]={k:row[k] for k in ('path','blob','sha256','bytes')}
for key in ('runtime','review_request','prepared','file_table','final_path_readback'):
 p=handoff[key];register(p['path'],p,False)
baseline={}
names={'wrapper':'restore_accepted353.py','gate':'gate.py','report':'make_report.py','publisher':'publish_lane.py','caller':'source_pins_chain.json','workflow':'workflow.yml'}
for key,name in names.items():
 raw=(BASE/name).read_bytes();ck('baseline control exact '+key,pin(raw)==clean(runtime['controls'][key]))
 baseline[key]=register(PKG+'/baseline/'+name,runtime['controls'][key])
baseline['runtime']=write('baseline/RUNTIME_INDEX.json',(BASE/'RUNTIME_INDEX.json').read_bytes())
baseline['copy_plan']=write('baseline/COPY_PLAN.json',cpraw)
baseline['file_table']=write('baseline/FILE_TABLE.json',ft_raw,False)
baseline['handoff']=write('baseline/HANDOFF.json',(BASE/'HANDOFF.json').read_bytes(),False)
expected=json.loads((ROOT/'inputs/EXPECTED.json').read_bytes());closed_pins={}
for name,p in expected.items():
 raw=(ROOT/'inputs'/name).read_bytes();ck('closed metadata exact '+name,pin(raw)==p)
 closed_pins[name]=write('closed_original/'+name,raw)
failed=json.loads((ROOT/'inputs/FAILED_HANDOFF.json').read_bytes())
ck('closed actual zero failure',failed['counts']['new_modules']==0 and failed['original_outcome']['accepted']==[] and failed['copy_group'] is None)
ck('closed parent actual identity',failed['receipt_commit']==PARENT and failed['receipt_tree']==PARENT_TREE and failed['source_commit']==ORIGINAL)
ck('closed actual353 unchanged',clean(failed['context'])==clean(runtime['context']) and failed['counts']['actual_modules']==353 and failed['counts']['actual_files']==886)
peer=json.loads((ROOT/'inputs/SOURCE02_ROOT_PEER.json').read_bytes())
ck('independent measured source peer exact',peer['source']==clean(repair['source']) and peer['status']=='PASS_MEASURED_SOURCE_REPAIR_NATIVE_PENDING')
repair_pins={}
for name in ['HANDOFF.json','MANIFEST.json','DELTA.json','AUTHOR_CHECKS.json','FAILURE_BINDING.json','API_READING.json','REPAIR.md','strict-build-0.saved.log']:
 repair_pins[name]=write('source02/'+name,(REPAIR/name).read_bytes())
repair_pins['ROOT_PEER.json']=closed_pins['SOURCE02_ROOT_PEER.json']
source0=old['target_order'][0];newsource=(REPAIR/'Query22DepthElevenFiniteBridge.lean').read_bytes()
ck('repaired source exact',pin(newsource)==clean(repair['source']))
sp=write('sources/'+source0.replace('.','/')+'.lean',newsource)
targets=copy.deepcopy(old['targets']);targets[source0].update(source_blob=sp['blob'],source_sha256=sp['sha256'],source_bytes=sp['bytes'],public_source_path=sp['path'])
order=copy.deepcopy(old['target_order'])
ck('exact original3 target order',len(order)==3 and order==source_records['source_order'])
for idx,module in enumerate(order):
 before=old['targets'][module];leaf=module.rsplit('.',1)[1];audit_raw=(BASE/'audits'/(leaf+'.txt')).read_bytes()
 ck('literal audit '+module,pin(audit_raw)==clean(before['audit']))
 text=newsource.decode() if idx==0 else (BASE/'sources'/Path(module.replace('.','/')+'.lean')).read_text()
 if idx:
  ck('unchanged source bytes '+module,pin(text)['blob']==before['source_blob'] and pin(text)['sha256']==before['source_sha256'] and pin(text)['bytes']==before['source_bytes'])
  ck('unchanged entire target record '+module,targets[module]==before)
 ck('unchanged imports '+module,re.findall(r'^import (\S+)$',text,re.M)==before['imports'])
 ck('unchanged inline and external audit selectors '+module,re.findall(r'^#print axioms (\S+)$',text,re.M)==before['endpoints']==audit_raw.decode().splitlines())
ck('exact26audits',sum(len(targets[m]['endpoints']) for m in order)==26)
ck('only four source0 pin fields changed',{k for k in targets[source0] if targets[source0][k]!=old['targets'][source0][k]}=={'source_blob','source_sha256','source_bytes','public_source_path'})
source_records['targets'][0]['source']=sp
source_records['targets'][0]['measured_source02_repair']=repair_pins
source_records['targets'][0]['source02_peer']=closed_pins['SOURCE02_ROOT_PEER.json']
source_records['original_failed_receipt']=PARENT;source_records['only_source_index_changed']=0
source_records_pin=write('SOURCE_RECORDS.json',jb(source_records))
wrapper0=(BASE/'restore_accepted353.py').read_text();wrapper_pin=write('restore_accepted353.py',wrapper0)
ck('entire wrapper unchanged',clean(wrapper_pin)==clean(runtime['controls']['wrapper']))
validator=wrapper0[wrapper0.index("    for group in c['accepted_after322_groups']:"):wrapper0.index('    assert set(recovered) == ADDED')]
ck('entire8534 validator unchanged',len(validator.encode())==8534 and pin(validator)['sha256']==cp['full_original_validator']['sha256'])
wrapper_delta_pin=write('WRAPPER_DELTA.json',jb({'schema':'p196-exact-text-delta-v1','before':pin(wrapper0),'after':pin(wrapper0),'groups':[],'forward_inverse_exact':True,'scope':'All copy353 restoration and original receipt-validation bytes remain exact.'}))
gate0=(BASE/'gate.py').read_text();g=Edits(gate0)
g.change(OLDPKG,PKG,'gate package')
g.change(old['targets'][source0]['source_sha256'],sp['sha256'],'source0 exact repair hash')
g.change(OLDSLUG,SLUG,'gate output prefix');gd=g.close('gate');gate_pin=write('gate.py',g.text)
report0=(BASE/'make_report.py').read_text();rp=Edits(report0)
rp.change(OLDSLUG,SLUG,'report output prefix');rp.change(OLDREPORT,REPORT,'report directory');rp.change(OLDPKG,PKG,'report source package')
rd=rp.close('report');report_pin=write('make_report.py',rp.text)
publisher0=(BASE/'publish_lane.py').read_text();pub=Edits(publisher0)
pub.change('research/'+OLDSLUG+'-ci',BRANCH,'publisher branch');pub.change(OLDREPORT,REPORT,'publisher report directory')
pub.change('Record actual Query22 depth11 finite bridge3 verification ','Record actual Query22 depth11 finite bridge3 SOURCE02 verification ','publisher message')
pub.change("('"+OLDSLUG+"-' + lane)","('"+SLUG+"-' + lane)",'publisher runtime output')
pd=pub.close('publisher');publisher_pin=write('publish_lane.py',pub.text)
routine_names=['sha','utc','atomic','query','imports','run','audit_axioms','download_pinned_artifact','verify_input_files','run_targets','validate_plan']
for name in routine_names:ck('whole verifier routine unchanged '+name,func(gate0,name)==func(g.text,name))
controller_delta_pin=write('CONTROLLER_DELTA.json',jb({'schema':'p196-depth11-bridge3-source02-controller-delta-v1','gate':gd,'report':rd,'publisher':pd,'unchanged_eleven_routines':routine_names,'unchanged_validator':cp['full_original_validator'],'runtime_body_calls':0}))
counts={'accepted_modules':353,'accepted_files':886,'staged_files':889,'accepted_imports':152,'targets':3,'audits':26,'original_copy_groups':15}
spec_pin=write('TARGET_SPEC.json',jb({'schema':'p196-depth11-bridge3-source02-target-spec-v1','status':'SOURCE02_PEER_PASS_NATIVE_PENDING','target_order':order,'targets':targets,'accepted_context':runtime['context'],'counts':counts,'source_records':source_records_pin,'all26_audits_unchanged':True,'unchanged_source_indices':[1,2]}))
limits=copy.deepcopy(runtime['limits'])
plan={'schema':'p196-depth11-bridge3-source02-native-plan-v1','status':'INERT_SOURCE02_ON_UNCHANGED_ACTUAL353','repository':'taco-jpg/p196-algorithm','package':PKG,'branch':BRANCH,'parent':PARENT,'parent_tree':PARENT_TREE,'original_source_commit':ORIGINAL,'guard_label_only':GUARD,'guard_created':False,'activation_owner':'Root','counts':counts,'accepted_context':runtime['context'],'copy_plan':runtime['copy_plan'],'closure':runtime['closure'],'closed_accepted_intake':runtime['original_closed_intake'],'closed_failed_original':closed_pins,'source_records':source_records_pin,'source_repair':repair_pins,'target_spec':spec_pin,'baseline':baseline,'baseline_root_peer':handoff['root_controls_peer'],'wrapper_delta':wrapper_delta_pin,'controller_delta':controller_delta_pin,'limits':limits,'scope':'Exactly the original three bridge modules in original order. Only source0 proof-local SOURCE02 changes; sources1-2 and all26 audits remain byte-exact. All353 accepted pairs and15 groups remain copy-only. Original failure had zero accepted targets. Remaining12, future prefix counts, first17 and additional mathematics are excluded.','original_provider_calls':0,'proof_calls':0,'ref_actions':0}
plan_pin=write('PLAN.json',jb(plan))
c=copy.deepcopy(old)
c['schema']='p196-query22-depth11-bridge3-source02-native.v1';c['branch']=BRANCH;c['parent_commit']=PARENT;c['original_source_commit']=ORIGINAL
c['restoration_helper']=wrapper_pin;c['controller_sha256']=gate_pin['sha256'];c['targets']=targets
c['files'][targets[source0]['source']]={k:sp[k] for k in ('sha256','bytes')}
c['scope']=plan['scope']
c['query22_depth11_bridge3_source02_preparation']={'status':'PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT','plan':plan_pin,'context':runtime['context'],'copy_plan':runtime['copy_plan'],'target_spec':spec_pin,'import_closure':runtime['closure'],'closed_accepted_original':runtime['original_closed_intake'],'closed_failed_original':closed_pins,'source02_repair':repair_pins,'source_records':source_records_pin,'wrapper_delta':wrapper_delta_pin,'controller_delta':controller_delta_pin,'baseline':baseline,'counts':counts,'guard_label_only':GUARD,'guard_created':False,'activation_owner':'Root','native_calls':0}
c['public_files']=copy.deepcopy(PUBLIC)
ck('caller strict status exact',c['status']=='PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT')
ck('whole accepted353 map exact',c['modules']==old['modules']==ctx['modules'])
ck('all original15 groups exact',c['accepted_after322_groups']==old['accepted_after322_groups'])
ck('only one staged file changes',{k for k in old['files'] if c['files'][k]!=old['files'][k]}=={targets[source0]['source']} and set(c['files'])==set(old['files']))
ck('source1-2 target records literal',all(c['targets'][m]==old['targets'][m] for m in order[1:]))
ck('whole152closure exact',c['target_reachable_project_dependencies']==old['target_reachable_project_dependencies'] and c['target_reachable_project_dependency_count']==152)
ck('unchanged context compiler checker publication bindings',all(c[k]==old[k] for k in ['accepted_context','expected_compiler_sha256','expected_checker_sha256','checker_source_commit','publication_helper','base349_context']))
ck('historical bridge preparation exact',c['query22_depth11_bridge3_preparation']==old['query22_depth11_bridge3_preparation'])
ck('all resource caps unchanged',limits=={'cpu_seconds':1200,'wall_seconds':1210,'address_space_bytes':8589934592,'threads':1,'object_limit_bytes':33554432,'publication_cap':32})
caller_raw=jb(c);ck('caller below8MiB',len(caller_raw)<8*1024**2,len(caller_raw))
caller_pin=write('source_pins_chain.json',caller_raw,False)
ops=[];orders=[]
def diff(a,b,path=()):
 if isinstance(a,dict) and isinstance(b,dict):
  if list(a)!=list(b):orders.append({'path':list(path),'before':list(a),'after':list(b)})
  for k in a:
   if k not in b:ops.append({'op':'remove','path':list(path+(k,)),'before':a[k]})
   else:diff(a[k],b[k],path+(k,))
  for k in b:
   if k not in a:ops.append({'op':'add','path':list(path+(k,)),'after':b[k]})
 elif a!=b:ops.append({'op':'replace','path':list(path),'before':a,'after':b})
def at(doc,path):
 for k in path:doc=doc[k]
 return doc
def apply_ops(doc,reverse=False):
 doc=copy.deepcopy(doc)
 for idx,op in enumerate(reversed(ops) if reverse else ops):
  parent=at(doc,op['path'][:-1]);key=op['path'][-1];kind=op['op']
  if kind=='replace':
   ck('caller replacement precondition '+str((reverse,idx)),parent[key]==op['after' if reverse else 'before']);parent[key]=copy.deepcopy(op['before' if reverse else 'after'])
  elif (kind=='add') != reverse:
   ck('caller addition precondition '+str((reverse,idx)),key not in parent);parent[key]=copy.deepcopy(op['after' if kind=='add' else 'before'])
  else:
   ck('caller removal precondition '+str((reverse,idx)),parent[key]==op['before' if kind=='remove' else 'after']);del parent[key]
 for rec in reversed(orders):
  dest=at(doc,rec['path']);keys=rec['before' if reverse else 'after'];ck('caller order keyset '+str((reverse,rec['path'])),set(dest)==set(keys))
  ordered={k:dest[k] for k in keys};dest.clear();dest.update(ordered)
 return doc
diff(old,c)
ck('complete caller UTF8 forward',jb(apply_ops(old))==caller_raw);ck('complete caller UTF8 inverse',jb(apply_ops(c,True))==oldraw)
caller_delta_pin=write('CALLER_DELTA.json',jb({'schema':'p196-exact-json-caller-delta-v1','before':pin(oldraw),'after':pin(caller_raw),'operations':ops,'key_orders':orders,'serialization':{'indent':2,'ensure_ascii':False,'final_newline':True},'forward_inverse_exact':True}),False)
wf0=(BASE/'workflow.yml').read_text();wf=Edits(wf0)
wf.change(OLDSLUG,SLUG,'workflow live cohort identifiers',12);wf.change(OLDPKG,PKG,'workflow current package',5)
wf.change(runtime['controls']['caller']['sha256'],caller_pin['sha256'],'workflow caller digest')
wf.change(runtime['controls']['report']['sha256'],report_pin['sha256'],'workflow report digest')
wf.change(runtime['controls']['publisher']['sha256'],publisher_pin['sha256'],'workflow publisher digest')
wf.change(runtime['deltas']['controllers']['sha256'],controller_delta_pin['sha256'],'workflow controller delta digest')
wfd=wf.close('workflow');workflow_path='.github/workflows/research-'+SLUG+'-ci.yml'
(OUT/'workflow.yml').write_text(wf.text);workflow_pin=register(workflow_path,pin(wf.text),False);LOCAL[workflow_path]=str(OUT/'workflow.yml')
workflow_delta_pin=write('WORKFLOW_DELTA.json',jb(wfd),False)
ck('workflow twelve live identifiers',wf.text.count(SLUG)==12)
ck('workflow exact current branch',('branches: ['+BRANCH+']') in wf.text)
ck('workflow old branch absent',('research/'+OLDSLUG+'-ci') not in wf.text)
ck('workflow old output directory absent',('"$RUNNER_TEMP/'+OLDSLUG+'-$P196_LANE"') not in wf.text)
ck('workflow all original caps retained',all(s in wf.text for s in ['timeout-minutes: 165','timeout-minutes: 155','ulimit -v 8388608','LEAN_NUM_THREADS: "1"']))
required=[]
for key in sorted(set(re.findall(r"public\(c\['([^']+)'\]\)",wrapper0))):required.append(('caller.'+key,c[key]))
for i,gr in enumerate(c['accepted_after322_groups']):
 for key,pinrow in gr['records'].items():required.append(('group'+str(i)+'.record.'+key,pinrow))
 for j,pinrow in enumerate(gr.get('evidence',[])):required.append(('group'+str(i)+'.evidence.'+str(j),pinrow))
 for module,pair in gr['pairs'].items():
  for key in ('source','encoded_object'):required.append(('group'+str(i)+'.'+module+'.'+key,pair[key]))
for module,t in targets.items():required.append(('newsource.'+module,{'path':t['public_source_path'],'sha256':t['source_sha256'],'bytes':t['source_bytes']}))
for name,pinrow in required:ck('wrapper exact public dictionary '+name,c['public_files'].get(pinrow['path'])=={k:pinrow[k] for k in ('sha256','bytes')})
for path,value in c['public_files'].items():
 ck('strict two-key public record '+path,set(value)=={'sha256','bytes'})
 ck('registered public identity '+path,path in REG and value=={k:REG[path][k] for k in ('sha256','bytes')})
for path,value in old['public_files'].items():ck('original6006 public record '+path,c['public_files'][path]==value)
for path,value in ctx['files'].items():ck('original886 accepted file '+path,c['files'][path]==value)
ck('exact889 inputs',len(c['files'])==889)
ck('no accepted target selected',not(set(order)&set(ctx['modules'])))
ck('15 unique original output roots',len({gr['original_output'] for gr in c['accepted_after322_groups']})==15)
nulls={k:v for k,v in ctx['files'].items() if v['bytes'] is None}
ck('two inherited null byte lengths retained',len(nulls)==2 and all(c['files'][k]==v for k,v in nulls.items()),nulls)
syntax=[]
for name,text in [('restore_accepted353.py',wrapper0),('gate.py',g.text),('make_report.py',rp.text),('publish_lane.py',pub.text)]:
 parsed=ast.parse(text,filename=name);syntax.append({'file':name,'sha256':pin(text)['sha256'],'ast_nodes':sum(1 for _ in ast.walk(parsed)),'status':'PASS_PARSE_ONLY_NO_BODY'})
import yaml
wy=yaml.safe_load(wf.text);on=wy.get('on',wy.get(True))
ck('YAML sole current push branch',on['push']['branches']==[BRANCH] and set(on)=={'push'})
ck('YAML one original chain lane',wy['jobs']['verify']['strategy']['matrix']['include']==[{'lane':'chain','pins':caller_pin['sha256']}])
ck('YAML original job cap',wy['jobs']['verify']['timeout-minutes']==165)
syntax.append({'file':'workflow.yml','sha256':workflow_pin['sha256'],'status':'PASS_YAML_PARSE_ONLY_NO_BODY'})
syntax_pin=write('SYNTAX_ONLY.json',jb({'status':'PASS','parses':syntax,'runtime_body_calls':0,'compiler_calls':0}),False)
counts.update(old_public_pins=len(old['public_files']),current_public_pins=len(c['public_files']))
check_count=len(ROWS)
evidence_pin=write('STATIC_EVIDENCE.json',jb({'schema':'p196-bridge3-source02-static-evidence-v1','status':'PASS','frozen_check_count':check_count,'checks':ROWS,'scope':'Exact inert metadata transformations, API identity and AST/YAML parsing only. No authored runtime/helper/proof body executed.'}),False)
static_pin=write('STATIC_CHECKS.json',jb({'status':'PASS','frozen_check_count':check_count,'counts':counts,'deltas':{'wrapper_groups':0,'gate_groups':len(gd['groups']),'report_groups':len(rd['groups']),'publisher_groups':len(pd['groups']),'workflow_groups':len(wfd['groups']),'caller_operations':len(ops),'caller_key_orders':len(orders)},'public_dictionary_comparisons':len(required),'unchanged_eleven_gate_routines':routine_names,'wrapper_bytes':wrapper_pin['bytes'],'validator_bytes':8534,'entire_copy_plan_unchanged':runtime['copy_plan'],'syntax':syntax_pin,'evidence':evidence_pin,'inherited_nulls':nulls,'runtime_body_calls':0,'original_calls':0,'ref_actions':0}),False)
controls={'wrapper':wrapper_pin,'gate':gate_pin,'report':report_pin,'publisher':publisher_pin,'caller':caller_pin,'workflow':workflow_pin}
deltas={'wrapper':wrapper_delta_pin,'controllers':controller_delta_pin,'caller':caller_delta_pin,'workflow':workflow_delta_pin}
baseline_paths={x['path'] for x in ft['files']}
current={'schema':'p196-depth11-bridge3-source02-runtime-v1','status':'FROZEN_INERT_SOURCE_PEER_PASS_CONTROLS_PEER_PENDING','repository':plan['repository'],'package':PKG,'parent':PARENT,'parent_tree':PARENT_TREE,'branch':BRANCH,'guard_label_only':GUARD,'guard_created':False,'output_prefix':SLUG,'report_prefix':REPORT,'counts':counts,'baseline':baseline,'baseline_runtime':handoff['runtime'],'baseline_root_controls_peer':handoff['root_controls_peer'],'context':runtime['context'],'copy_plan':runtime['copy_plan'],'closed_prefix_group':runtime['closed_prefix_group'],'closure':runtime['closure'],'source_records':source_records['targets'],'target_order':order,'targets':targets,'controls':controls,'deltas':deltas,'plan':plan_pin,'target_spec':spec_pin,'source_repair':repair_pins,'source02_root_peer':closed_pins['SOURCE02_ROOT_PEER.json'],'closed_failed_original':closed_pins,'static':static_pin,'static_evidence':evidence_pin,'syntax':syntax_pin,'limits':limits,'original_closed_accepted_intake':runtime['original_closed_intake'],'original_failed_receipt':PARENT,'unchanged':{'entire_wrapper':clean(runtime['controls']['wrapper']),'entire_copy_plan':runtime['copy_plan'],'complete_validator':cp['full_original_validator'],'eleven_gate_routines':routine_names,'all353_module_records':True,'all886_accepted_file_pins':True,'all6006_old_public_records':True,'all15_original_groups':True,'source_indices_1_and_2_and_all26_audits':True,'publication_helper':old['publication_helper']},'files':[row for path,row in REG.items() if path not in baseline_paths],'static_checks':check_count,'remote_raw_readbacks_pending':True,'operations':{'runtime_helper':0,'proof':0,'compiler':0,'original_provider':0,'carrier_read':0,'decode':0,'solver':0,'guard':0,'ref':0},'activation_owner':'Root','independent_peers_may_bind_externally':True,'final_tree_binding_pending':True,'scope_exclusions':['remaining12 and future accepted prefixes','first17/54','new analytical sources','any solver']}
runtime_pin=write('RUNTIME_INDEX.json',jb(current),False)
request_pin=write('REVIEW_REQUEST.json',jb({'schema':'p196-depth11-bridge3-source02-review-request-v1','runtime':runtime_pin,'scope':'Narrow source0 pin/caller/controller/workflow derivative on exact existing353. Full wrapper, copy plan and eleven gate routines are unchanged. No old proof or original-object work.','counts':counts,'baseline':baseline,'controls':controls,'deltas':deltas,'source_repair':repair_pins,'static':static_pin,'candidate':None,'tree':None,'activation_owner':'Root','guard_created':False}),False)
registry={'schema':'p196-bridge3-source02-publication-registry-v1','parent':PARENT,'parent_tree':PARENT_TREE,'package':PKG,'runtime':runtime_pin,'review_request':request_pin,'files':list(REG.values()),'local_files':LOCAL,'public_files':c['public_files'],'counts':counts,'operations':current['operations']}
(ROOT/'PUBLICATION_REGISTRY.json').write_bytes(jb(registry))
(ROOT/'FROZEN_PINS.json').write_bytes(jb({'runtime':runtime_pin,'request':request_pin,'controls':controls,'deltas':deltas,'static':static_pin,'counts':counts,'registry_entries':len(REG),'local_files':len(LOCAL),'frozen_checks':check_count}))
print(json.dumps({'status':'FROZEN_INERT_SOURCE02','runtime':runtime_pin,'review_request':request_pin,'counts':counts,'checks':check_count,'deltas':{'wrapper':0,'gate':len(gd['groups']),'report':len(rd['groups']),'publisher':len(pd['groups']),'workflow':len(wfd['groups']),'caller':len(ops),'key_orders':len(orders)},'public_comparisons':len(required),'registry_entries':len(REG),'local_files':len(LOCAL)},indent=2))
