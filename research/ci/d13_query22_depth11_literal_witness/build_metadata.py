#!/usr/bin/env python3
"""Prepare exact copy356 literal-witness controls; no runtime or proof body."""
import ast,copy,hashlib,json,re
from pathlib import Path
ROOT=Path(__file__).resolve().parent
BASE=Path('/workspace/scratch/d13-history-depth11-bridge3-source02-native/native')
OLDFLAT=Path('/workspace/scratch/d13-packet-depth11-bridge3-native/native')
INPUT=ROOT/'inputs'
SOURCE=Path('/workspace/scratch/d13daec297ef/research_drafts/depth11_literal_witness')
PEER=Path('/workspace/scratch/d13-packet-depth11-literal-witness-peer/source01')
OUT=ROOT/'native'
OUT.mkdir(exist_ok=False)
PKG='research/ci/d13_query22_depth11_literal_witness'
OLDPKG='research/ci/d13_query22_depth11_bridge3_source02'
SLUG='d13-query22-depth11-literal-witness'
OLDSLUG='d13-query22-depth11-bridge3-source02'
BRANCH='research/'+SLUG+'-ci'
GUARD='query22_depth11_literal_witness_native01'
REPORT='reports/research/Query22Depth11LiteralWitness'
OLDREPORT='reports/research/Query22Depth11Bridge3Source02'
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
def func(text,name):
 n=next(n for n in ast.parse(text).body if isinstance(n,ast.FunctionDef) and n.name==name)
 return ast.get_source_segment(text,n)
expected=json.loads((INPUT/'EXPECTED.json').read_bytes())
for name,p in expected.items():ck('exact closed metadata '+name,pin((INPUT/name).read_bytes())==clean(p))
hraw=(INPUT/'ACTUAL356_HANDOFF.json').read_bytes();handoff=json.loads(hraw)
ctxraw=(INPUT/'CONTEXT356.json').read_bytes();ctx=json.loads(ctxraw)
graw=(INPUT/'ACTUAL356_GROUP.json').read_bytes();group=json.loads(graw)
brraw=(BASE/'RUNTIME_INDEX.json').read_bytes();br=json.loads(brraw)
bhraw=(BASE/'HANDOFF.json').read_bytes();bh=json.loads(bhraw)
oldraw=(BASE/'source_pins_chain.json').read_bytes();old=json.loads(oldraw)
oldctxraw=(OLDFLAT/'CONTEXT353.json').read_bytes();oldctx=json.loads(oldctxraw)
oldcpraw=(OLDFLAT/'COPY_PLAN.json').read_bytes();oldcp=json.loads(oldcpraw)
ftraw=(BASE/'FILE_TABLE.json').read_bytes();ft=json.loads(ftraw)
ck('closed actual356 identity',handoff['status']=='CLOSED_THREE_ACTUAL_ACCEPTED_COPY_READY' and pin(ctxraw)==clean(handoff['context']))
ck('closed custody no new acquisitions',handoff['original_custody']=={'log':1,'carriers':3,'decodes':3,'new_object_bytes':6027784,'all_closed':True,'no_reacquisition_needed':True})
ck('actual356 exact counts',len(ctx['modules'])==356 and len(ctx['files'])==892)
ck('baseline runtime exact',pin(brraw)==clean(handoff['restoration_reuse']['runtime']))
ck('baseline handoff exact',pin(bhraw)==clean(handoff['restoration_reuse']['candidate_handoff']))
ck('baseline file table exact',pin(ftraw)==clean(bh['file_table']))
ck('baseline caller exact',pin(oldraw)==clean(br['controls']['caller']) and jb(old)==oldraw)
ck('baseline copy plan exact',pin(oldcpraw)==clean(br['copy_plan']))
ck('baseline actual353 exact',pin(oldctxraw)==clean(br['context'])==clean(handoff['input_context']))
ck('exact original prefix target order',group['original_target_order']==group['original_completed_targets']==group['modules']==old['target_order'])
ck('three accepted targets only',len(group['modules'])==3 and group['unaccepted_targets']==[] and group['blocked_targets']==[] and group['failed_target'] is None)
ck('original passed master receipt retained',group['original_master_status']=='passed' and group['original_receipt_commit']==handoff['receipt_commit'] and group['original_source_commit']==handoff['source_commit'])
ck('three module additions only',set(ctx['modules'])-set(old['modules'])==set(group['modules']))
ck('accepted input353 modules literal',old['modules']==oldctx['modules'])
for name,row in old['modules'].items():ck('old353 complete row '+name,ctx['modules'][name]==row)
for path,row in oldctx['files'].items():ck('old886 input record '+path,ctx['files'][path]==row)
for path,row in old['files'].items():ck('all889 former staged inputs retained '+path,ctx['files'][path]==row)
ck('no sibling357 module additions',len(set(ctx['modules'])-set(old['modules']))==3)
ck('fifteen old groups exact',len(old['accepted_after322_groups'])==15 and old['accepted_after322_groups']==oldcp['accepted_after322_groups'])
PUBLIC=copy.deepcopy(old['public_files'])
for row in ft['files']:REG[row['path']]={k:row[k] for k in ('path','blob','sha256','bytes')}
for key in ('runtime','review_request','prepared','file_table','stage_path_readback','final_path_readback'):
 p=bh[key];register(p['path'],p,False)
baselinepins={}
for key,name in [('wrapper','restore_accepted353.py'),('gate','gate.py'),('report','make_report.py'),('publisher','publish_lane.py'),('caller','source_pins_chain.json'),('workflow','workflow.yml')]:
 raw=(BASE/name).read_bytes();ck('exact baseline control '+key,pin(raw)==clean(br['controls'][key]))
 baselinepins[key]=register(PKG+'/baseline/'+name,br['controls'][key]);LOCAL[baselinepins[key]['path']]=str(BASE/name)
baselinepins['runtime']=write('baseline/RUNTIME_INDEX.json',brraw)
baselinepins['handoff']=write('baseline/HANDOFF.json',bhraw,False)
baselinepins['file_table']=write('baseline/FILE_TABLE.json',ftraw,False)
baselinepins['copy_plan']=write('baseline/COPY_PLAN.json',oldcpraw)
context_pin=write('CONTEXT356.json',ctxraw)
group_pin=write('accepted/bridge3/ORIGINAL_GROUP.json',graw)
intake_pins={'handoff':write('accepted/bridge3/HANDOFF.json',hraw)}
for name,key in [('ACTUAL356_FULL.json','full'),('ACTUAL356_BYTE.json','byte'),('ACTUAL356_ENTRIES.json','entries'),('ACTUAL356_PRESERVATION.json','preservation'),('ACTUAL356_INVENTORY.json','inventory')]:
 intake_pins[key]=write('accepted/bridge3/'+name,(INPUT/name).read_bytes())
for p in list(group['records'].values())+list(group['evidence']):register(p['path'],p)
for row in group['pairs'].values():
 for key in ('source','encoded_object'):register(row[key]['path'],row[key])
source_handoff_raw=(SOURCE/'HANDOFF.json').read_bytes();sh=json.loads(source_handoff_raw)
ck('literal source handoff exact',pin(source_handoff_raw)=={'blob':'087da953d0c3fad76db1306a440a2024b1b026f4','sha256':'51f3c015ac40c8c5d84c7ee127fc61648c2d7df2e4fc9bfb9426638495d1d574','bytes':4182})
peer_raw=(PEER/'PEER.json').read_bytes()
ck('literal source peer exact',pin(peer_raw)=={'blob':'fde3dde9a3422bb8aaa80276efde6e3c0b202561','sha256':'166249d3f4a58d88ed56335250d6d2d24e245d359e0ebc2f7f21a6cc4e980974','bytes':4822})
module=sh['module'];leaf=module.rsplit('.',1)[1];order=[module]
source_raw=(SOURCE/(leaf+'.lean')).read_bytes();audit_raw=(SOURCE/(leaf+'.audit')).read_bytes()
ck('literal source exact',pin(source_raw)==clean(sh['source']))
ck('literal audit exact',pin(audit_raw)==clean(sh['audit']))
text=source_raw.decode();imports=re.findall(r'^import (\S+)$',text,re.M)
endpoints=re.findall(r'^#print axioms (\S+)$',text,re.M)
ck('exact one accepted supplier',imports==sh['source_imports']==['P196.UniformSixRelaxationProbe.Query22DepthElevenFiniteBridge'])
ck('four exact endpoints',endpoints==sh['public_endpoints']==audit_raw.decode().splitlines() and len(endpoints)==4)
ck('target source never accepted',module not in ctx['modules'])
supplier=ctx['modules'][imports[0]]
ck('actual exact accepted FiniteBridge source',supplier['source_sha256']==sh['supplier']['source']['sha256'] and supplier['source_bytes']==sh['supplier']['source']['bytes'])
sp=write('sources/'+module.replace('.','/')+'.lean',source_raw)
ap=write('audits/'+leaf+'.txt',audit_raw)
provenance={'handoff':write('source_provenance/HANDOFF.json',source_handoff_raw),
            'peer':write('source_provenance/PEER.json',peer_raw)}
for name,key in [('LITERAL_VECTOR.json','literal_vector'),('AUTHOR_CHECKS.json','author_checks')]:
 raw=(SOURCE/name).read_bytes();ck('source provenance exact '+name,pin(raw)==clean(sh[key]))
 provenance[key]=write('source_provenance/'+name,raw)
for key in ('original_result','original_capture','original_system'):
 provenance[key]=register(PKG+'/source_provenance/'+key.upper()+'.json',sh[key])
targets={module:{'source':'sources/'+module.replace('.','/')+'.lean','object':'lib/'+module.replace('.','/')+'.olean',
 'source_blob':sp['blob'],'source_sha256':sp['sha256'],'source_bytes':sp['bytes'],'imports':imports,
 'endpoints':endpoints,'audit':ap,'audit_namespace':sh['namespace'],'public_source_path':sp['path']}}
sources=[{'module':module,'source':sp,'audit':ap,'endpoints':endpoints,'imports':imports,'provenance':provenance,
 'new_compilation':True,'native_acceptance':False,'historical_source_supplier_status_preserved':True,
 'actual_supplier_adoption':{'context':context_pin,'group':group_pin,'closed_intake':intake_pins,'selected_supplier':imports[0]}}]
reached=set()
def visit(name):
 ck('accepted import exists '+name,name in ctx['modules'])
 if name in reached:return
 reached.add(name)
 for dep in ctx['modules'][name]['imports']:
  if dep.startswith('P196.'):visit(dep)
for name in imports:visit(name)
ck('exact153 accepted closure',len(reached)==153 and reached==set(old['target_reachable_project_dependencies'])|{imports[0]})
closure={'schema':'p196-depth11-literal-accepted-closure-v1','roots':imports,'accepted_modules':sorted(reached),
 'accepted_module_records':{name:ctx['modules'][name] for name in sorted(reached)},'accepted_context':context_pin,
 'count':153,'targets':order,'all_dependencies_actual':True,'new_dependency_compilations':0}
closure_pin=write('IMPORT_CLOSURE.json',jb(closure))
source_records_pin=write('SOURCE_RECORDS.json',jb({'scope':'One exact literal Nat witness target; all356 accepted modules remain copy-only.','targets':sources,'source_order':order,'audit_count':4}))
wrapper0=(BASE/'restore_accepted353.py').read_text();w=Edits(wrapper0)
added_node=next(n for n in ast.parse(wrapper0).body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='ADDED')
prior_added=ast.literal_eval(added_node.value.args[0]);added=prior_added+group['modules']
ck('thirty-four accepted additions after322',len(added)==len(set(added))==34)
w.change('Copy-only353 from exact322 staging and thirty-one original accepted pairs; only3 reviewed finite bridge sources are new.',
         'Copy-only356 from exact322 staging and thirty-four original accepted pairs; only1 reviewed literal witness source is new.','wrapper description')
w.change("CONTEXT_SHA = '"+br['context']['sha256']+"'","CONTEXT_SHA = '"+context_pin['sha256']+"'",'context SHA')
w.change('BASE349_SHA = ',"BASE353_SHA = '"+br['context']['sha256']+"'\nBASE349_SHA = ",'base353 SHA')
w.assignment('ADDED','ADDED = set('+json.dumps(added,indent=2)+')')
w.assignment('NEW','NEW = '+json.dumps(order,indent=2))
n=next(n for n in ast.parse(w.text).body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='PREFIX4')
prefix4=ast.get_source_segment(w.text,n)
w.change(prefix4,prefix4+'\nPREFIX3 = set('+json.dumps(group['modules'],indent=2)+')','new accepted bridge prefix3')
w.change("    context_raw = public(c['accepted_context'])\n",
 "    context_raw = public(c['accepted_context'])\n    base353_raw = public(c['base353_context'])\n    assert digest(base353_raw) == BASE353_SHA\n    base353 = json.loads(base353_raw)\n    assert len(base353['modules']) == 353 and len(base353['files']) == 886\n",'base353 independent full context')
w.change("len(ctx['modules']) == 353","len(ctx['modules']) == 356",'accepted module count')
w.change("len(ctx['files']) == 886","len(ctx['files']) == 892",'accepted file count')
w.change("    assert set(ctx['modules']) == set(base349['modules']) | PREFIX4",
 "    assert set(base353['modules']) == set(base349['modules']) | PREFIX4\n    assert not PREFIX3 & set(base353['modules'])\n    assert set(ctx['modules']) == set(base353['modules']) | PREFIX3",'exact three accepted module union')
w.change('profile334, base339, base342, base347, base349):','profile334, base339, base342, base347, base349, base353):','preserve complete353 context rows')
w.change('Copy those four originals and twenty-seven further accepted model/API objects, then stage3 new sources.',
 'Copy those four originals and thirty further accepted model/API objects, then stage1 new source.','copy-only comment')
w.change("len(c['accepted_after322_groups']) == 15","len(c['accepted_after322_groups']) == 16",'sixteen original groups',2)
w.change('All thirty-one exact accepted additions are now restored.','All thirty-four exact accepted additions are now restored.','addition count comment')
w.change('Stage only the3 reviewed finite bridge sources.','Stage only the1 reviewed literal witness source.','new source comment')
w.change('len(expected_files) == 889','len(expected_files) == 893','staged file count')
w.change('EXACT_353_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS','EXACT_356_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS','recovery status')
w.change("        'base349_context_sha256': digest(base349_raw),","        'base353_context_sha256': digest(base353_raw),\n        'base349_context_sha256': digest(base349_raw),",'base353 recovery binding')
w.change("(out / 'accepted353-recovery.json')","(out / 'accepted356-recovery.json')",'recovery filename')
wd=w.close('wrapper');wrapper_pin=write('restore_accepted356.py',w.text)
validator=wrapper0[wrapper0.index("    for group in c['accepted_after322_groups']:"):wrapper0.index('    assert set(recovered) == ADDED')]
ck('complete8534 validator identity',len(validator.encode())==8534 and pin(validator.encode())['sha256']==oldcp['full_original_validator']['sha256'])
ck('complete8534 validator unchanged',w.text.count(validator)==1)
wrapper_delta_pin=write('WRAPPER_DELTA.json',jb(wd))
gate0=(BASE/'gate.py').read_text();g=Edits(gate0)
g.change('Finite bridge3 sources only; all353 original accepted pairs remain copy-only.','Literal witness1 source only; all356 original accepted pairs remain copy-only.','gate description')
g.change(OLDPKG,PKG,'gate package')
g.change(br['context']['sha256'],context_pin['sha256'],'gate context SHA')
g.assignment('TARGET_SOURCE_PINS','TARGET_SOURCE_PINS = '+json.dumps({n:targets[n]['source_sha256'] for n in order},indent=2))
g.assignment('TARGET_ENDPOINTS','TARGET_ENDPOINTS = '+json.dumps({n:targets[n]['endpoints'] for n in order},indent=2))
g.assignment('TARGET_AUDIT_NAMESPACES','TARGET_AUDIT_NAMESPACES = '+json.dumps({n:targets[n]['audit_namespace'] for n in order},indent=2))
g.assignment('LANE_TARGETS','LANE_TARGETS = '+json.dumps({'chain':order},indent=2))
g.change("c['verified_dependency_count'] == 353","c['verified_dependency_count'] == 356",'validate_plan count only')
g.change(OLDSLUG,SLUG,'gate output directory')
g.change("run_name='copy_only_accepted353'","run_name='copy_only_accepted356'",'restorer invocation label')
g.change('accepted353_recovery=recovery','accepted356_recovery=recovery','current recovery key')
g.change("'verified_dependency_count': 353","'verified_dependency_count': 356",'preflight count')
gd=g.close('gate');gate_pin=write('gate.py',g.text)
report0=(BASE/'make_report.py').read_text();rp=Edits(report0)
rp.change(OLDSLUG,SLUG,'report output directory');rp.change(OLDREPORT,REPORT,'report directory');rp.change(OLDPKG,PKG,'report source package')
rp.change("'accepted353-recovery.json',","'accepted353-recovery.json', 'accepted356-recovery.json',",'preserve new recovery')
rd=rp.close('report');report_pin=write('make_report.py',rp.text)
publisher0=(BASE/'publish_lane.py').read_text();pub=Edits(publisher0)
pub.change('research/'+OLDSLUG+'-ci',BRANCH,'publisher branch')
pub.change(OLDREPORT,REPORT,'publisher report prefix')
pub.change('Record actual Query22 depth11 finite bridge3 SOURCE02 verification ','Record actual Query22 depth11 literal witness verification ','publisher message')
pub.change("('"+OLDSLUG+"-' + lane)","('"+SLUG+"-' + lane)",'publisher runtime output')
pd=pub.close('publisher');publisher_pin=write('publish_lane.py',pub.text)
verification_names=['sha','utc','atomic','query','imports','run','audit_axioms','download_pinned_artifact','verify_input_files','run_targets']
for name in verification_names:ck('unchanged complete proof routine '+name,func(gate0,name)==func(g.text,name))
ck('validate_plan only count353 to356',func(gate0,'validate_plan').replace("c['verified_dependency_count'] == 353","c['verified_dependency_count'] == 356")==func(g.text,'validate_plan'))
controller_delta_pin=write('CONTROLLER_DELTA.json',jb({'schema':'p196-depth11-literal-controls-delta-v1','gate':gd,'report':rd,'publisher':pd,'unchanged_ten_routines':verification_names,'validator':oldcp['full_original_validator'],'execution_calls':0}))
groups=copy.deepcopy(old['accepted_after322_groups'])+[copy.deepcopy(group)]
ck('all fifteen prior groups exact',groups[:-1]==old['accepted_after322_groups'])
counts={'accepted_modules':356,'accepted_files':892,'staged_files':893,'accepted_imports':153,'targets':1,'audits':4,'original_copy_groups':16}
spec_pin=write('TARGET_SPEC.json',jb({'schema':'p196-depth11-literal-target-spec-v1','status':'SOURCE_REVIEWED_NATIVE_PENDING','target_order':order,'targets':targets,'accepted_context':context_pin,'counts':counts,'source_records':source_records_pin}))
copy_plan={'schema':'p196-copy356-original-pairs-plan-v1','status':'ACTUAL356_COPY_ONLY_NATIVE1_PENDING','context':context_pin,'base353':old['accepted_context'],'baseline_copy_plan':baselinepins['copy_plan'],'unchanged_base322_delegate':oldcp['unchanged_base322_delegate'],'accepted_after322_groups':groups,'additional_modules':added,'counts':counts,'newly_added_prefix':group['modules'],'original_prefix_group':group_pin,'original_prefix_custody':intake_pins,'native_targets':order,'full_original_validator':oldcp['full_original_validator'],'all_original_group_records_preserved':True,'all_original353_complete_rows_preserved':True,'original_calls':0,'helper_calls':0,'proof_calls':0,'native_calls':0,'ref_actions':0}
copy_plan_pin=write('COPY_PLAN.json',jb(copy_plan))
plan={'schema':'p196-depth11-literal-native-plan-v1','status':'INERT_EXACT_INPUTS_AND_SOURCE_PREPARED_NATIVE_PENDING','repository':'taco-jpg/p196-algorithm','package':PKG,'branch':BRANCH,'parent':handoff['receipt_commit'],'parent_tree':handoff['receipt_tree'],'original_source_commit':handoff['source_commit'],'guard_label_only':GUARD,'guard_created':False,'activation_owner':'Root','counts':counts,'accepted_context':context_pin,'original_group':group_pin,'closed_original_intake':intake_pins,'source_records':source_records_pin,'target_spec':spec_pin,'closure':closure_pin,'copy_plan':copy_plan_pin,'baseline':baselinepins,'wrapper_delta':wrapper_delta_pin,'controller_delta':controller_delta_pin,'limits':br['limits'],'scope':'Compile only the exact saved Nat literal witness with four imported audits. Copy all356 accepted modules, including all three original bridge outputs; no analytical357 sibling union. First17, remaining8, outerpair and depth12 preparation remain separate. No solver call is part of this cohort.','original_provider_calls':0,'proof_calls':0,'ref_actions':0}
plan_pin=write('PLAN.json',jb(plan))
c=copy.deepcopy(old)
c['schema']='p196-query22-depth11-literal-native.v1';c['branch']=BRANCH;c['parent_commit']=handoff['receipt_commit'];c['original_source_commit']=handoff['source_commit']
c['verified_dependency_count']=356;c['restoration_helper']=wrapper_pin;c['controller_sha256']=gate_pin['sha256']
c['accepted_context']=context_pin;c['base353_context']=copy.deepcopy(old['accepted_context'])
c['modules']=copy.deepcopy(ctx['modules']);c['files']=copy.deepcopy(ctx['files'])
c['target_order']=order;c['targets']=targets
for name in order:
 t=targets[name];ck('new witness source absent '+name,t['source'] not in c['files'])
 c['files'][t['source']]={'sha256':t['source_sha256'],'bytes':t['source_bytes']}
c['target_reachable_project_dependencies']=sorted(reached);c['target_reachable_project_dependency_count']=153
c['accepted_after322_groups']=groups;c['scope']=plan['scope']
c['query22_depth11_literal_preparation']={'status':'PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT','plan':plan_pin,'context':context_pin,'base353_context':c['base353_context'],'copy_plan':copy_plan_pin,'target_spec':spec_pin,'import_closure':closure_pin,'closed_original':intake_pins,'source_records':source_records_pin,'wrapper_delta':wrapper_delta_pin,'controller_delta':controller_delta_pin,'baseline':baselinepins,'counts':counts,'guard_label_only':GUARD,'guard_created':False,'activation_owner':'Root','historical_source_supplier_pending_status_preserved':True,'native_calls':0}
c['public_files']=copy.deepcopy(PUBLIC)
ck('all6036 previous public records exact',len(old['public_files'])==6036 and all(c['public_files'][key]==value for key,value in old['public_files'].items()))
ck('all strict public shapes',all(set(value)=={'sha256','bytes'} for value in c['public_files'].values()))
ck('actual356 modules exact',c['modules']==ctx['modules'])
ck('893 staged files',len(c['files'])==893)
ck('four audits and153 accepted imports',len(c['target_order'])==1 and sum(len(t['endpoints']) for t in c['targets'].values())==4 and len(reached)==153)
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
ck('caller full UTF8 inverse',jb(apply_ops(c,True))==oldraw)
caller_delta_pin=write('CALLER_DELTA.json',jb({'schema':'p196-exact-json-caller-delta-v1','before':pin(oldraw),'after':pin(caller_raw),'operations':ops,'key_orders':key_orders,'serialization':{'indent':2,'ensure_ascii':False,'final_newline':True},'forward_inverse_exact':True}),False)
workflow0=(BASE/'workflow.yml').read_text();wf=Edits(workflow0)
wf.change(OLDSLUG,SLUG,'workflow current cohort identifiers',12)
wf.change(OLDPKG,PKG,'workflow current package paths',5)
wf.change('Verify3 finite bridge sources with accepted dependencies','Verify1 literal witness source with accepted dependencies','workflow target label')
wf.change(br['controls']['caller']['sha256'],caller_pin['sha256'],'workflow caller hash')
wf.change(br['controls']['report']['sha256'],report_pin['sha256'],'workflow report hash')
wf.change(br['controls']['publisher']['sha256'],publisher_pin['sha256'],'workflow publisher hash')
wf.change(br['deltas']['controllers']['sha256'],controller_delta_pin['sha256'],'workflow controller delta hash')
wfd=wf.close('workflow')
workflow_path='.github/workflows/research-'+SLUG+'-ci.yml'
(OUT/'workflow.yml').write_text(wf.text)
workflow_pin=register(workflow_path,pin(wf.text.encode()),False);LOCAL[workflow_path]=str(OUT/'workflow.yml')
workflow_delta_pin=write('WORKFLOW_DELTA.json',jb(wfd),False)
ck('workflow no stale runtime prefix',OLDSLUG not in wf.text and OLDPKG not in wf.text)
ck('workflow exact twelve current identifiers',wf.text.count(SLUG)==12)
ck('workflow branch literal',('branches: ['+BRANCH+']') in wf.text)
ck('workflow single lane',wf.text.count('- lane: chain')==1)
for name,text in [('gate',g.text),('report',rp.text),('publisher',pub.text)]:ck(name+' exact current runtime prefix',SLUG in text and OLDSLUG not in text)
ck('workflow original caps',all(s in wf.text for s in ['timeout-minutes: 165','timeout-minutes: 155','ulimit -v 8388608','LEAN_NUM_THREADS: "1"']))
ck('workflow baseline identity',wfd['before']==clean(br['controls']['workflow']))
required=[]
for key in sorted(set(re.findall(r"public\(c\['([^']+)'\]\)",w.text))):required.append(('caller.'+key,c[key]))
for i,gr in enumerate(groups):
 for key,p in gr['records'].items():required.append(('group'+str(i)+'.record.'+key,p))
 for j,p in enumerate(gr.get('evidence',[])):required.append(('group'+str(i)+'.evidence.'+str(j),p))
 for name,pair in gr['pairs'].items():
  for key in ('source','encoded_object'):required.append(('group'+str(i)+'.'+name+'.'+key,pair[key]))
for name,t in targets.items():required.append(('newsource.'+name,{'path':t['public_source_path'],'sha256':t['source_sha256'],'bytes':t['source_bytes']}))
for name,p in required:ck('wrapper exact public dictionary '+name,c['public_files'].get(p['path'])=={'sha256':p['sha256'],'bytes':p['bytes']})
ck('no target already accepted',not(set(order)&set(ctx['modules'])))
ck('all thirty-four copied additions unique',set(added)=={m for gr in groups for m in gr['modules']} and len(added)==34)
ck('sixteen distinct original output roots',len({gr['original_output'] for gr in groups})==16)
ck('new accepted group preserves entire old order',groups[-1]['original_target_order']==old['target_order'])
ck('fifteen old groups literal',groups[:-1]==old['accepted_after322_groups'])
null_pins={k:value for k,value in ctx['files'].items() if value['bytes'] is None}
ck('two inherited unknown object lengths retained',len(null_pins)==2 and all(c['files'][k]==value for k,value in null_pins.items()),null_pins)
for path,value in c['public_files'].items():
 ck('strict public shape '+path,set(value)=={'sha256','bytes'})
 ck('public exact registered identity '+path,path in REG and value=={q:REG[path][q] for q in ('sha256','bytes')})
for path,value in old['public_files'].items():ck('old6036 public record retained '+path,c['public_files'][path]==value)
for path,value in ctx['files'].items():ck('actual892 input record exact '+path,c['files'][path]==value)
for name in order:
 for dep in targets[name]['imports']:
  if dep.startswith('P196.'):ck('topological accepted supplier '+name+' '+dep,dep in ctx['modules'])
ck('compiler checker publication bindings exact',all(c[k]==old[k] for k in ('expected_compiler_sha256','expected_checker_sha256','checker_source_commit','publication_helper')))
ck('resource limits exact',br['limits']=={'cpu_seconds':1200,'wall_seconds':1210,'address_space_bytes':8589934592,'threads':1,'object_limit_bytes':33554432,'publication_cap':32})
ck('32MiB object guard exact','32 * 1024**2' in w.text)
ck('publication helper exact',c['publication_helper']==old['publication_helper'] and c['publication_helper']['sha256']=='dc6a3e64ca95e12ddff476151d62ee91338085d60772de9459193670a06831a3')
for key in ('query22_depth11_bridge3_preparation','query22_depth11_bridge3_source02_preparation'):
 ck('historical preparation record retained '+key,c[key]==old[key])
syntax=[]
for name,text in [('restore_accepted356.py',w.text),('gate.py',g.text),('make_report.py',rp.text),('publish_lane.py',pub.text)]:
 tree=ast.parse(text,filename=name)
 syntax.append({'file':name,'sha256':pin(text.encode())['sha256'],'ast_nodes':sum(1 for _ in ast.walk(tree)),'status':'PASS_PARSE_ONLY_NO_BODY'})
import yaml
wy=yaml.safe_load(wf.text);on=wy.get('on',wy.get(True))
ck('YAML exact sole push branch',on['push']['branches']==[BRANCH] and set(on)=={'push'})
ck('YAML inherited job cap',wy['jobs']['verify']['timeout-minutes']==165)
ck('YAML exact caller digest',wy['jobs']['verify']['strategy']['matrix']['include']==[{'lane':'chain','pins':caller_pin['sha256']}])
syntax.append({'file':'workflow.yml','sha256':workflow_pin['sha256'],'status':'PASS_YAML_PARSE_ONLY_NO_BODY'})
syntax_pin=write('SYNTAX_ONLY.json',jb({'status':'PASS','parses':syntax,'runtime_body_calls':0,'compiler_calls':0}),False)
counts.update(old_public_pins=len(old['public_files']),current_public_pins=len(c['public_files']))
checks_count=len(ROWS)
evidence_pin=write('STATIC_EVIDENCE.json',jb({'schema':'p196-literal-inert-static-evidence-v1','status':'PASS','checks':ROWS,'frozen_check_count':checks_count,'execution_scope':'Metadata transformations, exact comparison, AST/YAML parsing only. No runtime/helper/proof body executed.'}),False)
static_pin=write('STATIC_CHECKS.json',jb({'status':'PASS','frozen_check_count':checks_count,'counts':counts,'deltas':{'wrapper_groups':len(wd['groups']),'gate_groups':len(gd['groups']),'report_groups':len(rd['groups']),'publisher_groups':len(pd['groups']),'workflow_groups':len(wfd['groups']),'caller_operations':len(ops),'caller_key_orders':len(key_orders)},'public_dictionary_comparisons':len(required),'unchanged_verifier_functions':verification_names,'validator_bytes':8534,'null_object_lengths_preserved':null_pins,'syntax':syntax_pin,'evidence':evidence_pin,'runtime_body_calls':0,'original_provider_calls':0,'carrier_reads':0,'decodes':0,'ref_actions':0}),False)
controls={'wrapper':wrapper_pin,'gate':gate_pin,'report':report_pin,'publisher':publisher_pin,'caller':caller_pin,'workflow':workflow_pin}
deltas={'wrapper':wrapper_delta_pin,'controllers':controller_delta_pin,'caller':caller_delta_pin,'workflow':workflow_delta_pin}
baseline_paths={row['path'] for row in ft['files']}
current_files=[row for path,row in REG.items() if path not in baseline_paths]
runtime={'schema':'p196-depth11-literal-native-runtime-v1','status':'FROZEN_INERT_NATIVE_PENDING','repository':plan['repository'],'package':PKG,'parent':plan['parent'],'parent_tree':plan['parent_tree'],'branch':BRANCH,'guard_label_only':GUARD,'guard_created':False,'output_prefix':SLUG,'report_prefix':REPORT,'counts':counts,'baseline':baselinepins,'context':context_pin,'copy_plan':copy_plan_pin,'closed_prefix_group':group_pin,'closure':closure_pin,'source_records':sources,'target_order':order,'targets':targets,'controls':controls,'deltas':deltas,'plan':plan_pin,'target_spec':spec_pin,'static':static_pin,'static_evidence':evidence_pin,'syntax':syntax_pin,'limits':br['limits'],'original_closed_intake':intake_pins,'original_closed_receipt':handoff['receipt_commit'],'unchanged':{'original_validator':oldcp['full_original_validator'],'ten_verifier_functions':verification_names,'validate_plan':'Only dependency count353 to356','all353_complete_module_records':True,'all886_prior_file_pins':True,'all6036_prior_public_records':True,'all15_prior_original_groups':True,'original_base322_delegate_and_caller':True,'publication_helper':old['publication_helper']},'files':current_files,'static_checks':checks_count,'remote_raw_readbacks_pending':True,'operations':{'runtime_helper':0,'proof':0,'compiler':0,'original_provider':0,'carrier_read':0,'decode':0,'solver':0,'ref':0},'activation_owner':'Root','independent_peer_may_bind_externally':True,'final_tree_binding_pending':True,'scope_exclusions':['sibling actual357 union','remaining8/20','first17/54','outerpair24','depth12 diagnostic']}
runtime_pin=write('RUNTIME_INDEX.json',jb(runtime),False)
request={'schema':'p196-depth11-literal-review-request-v1','runtime':runtime_pin,'scope':'Copy356/caller/controller/workflow review on exact accepted353 plus the closed original bridge3 outputs. Literal source and four audits remain exact; no original acquisition, helper or proof body.','counts':counts,'baseline':baselinepins,'controls':controls,'deltas':deltas,'static':static_pin,'source_peer':provenance['peer'],'candidate':None,'tree':None,'activation_owner':'Root','guard_created':False}
request_pin=write('REVIEW_REQUEST.json',jb(request),False)
registry={'schema':'p196-literal-publication-registry-v1','parent':plan['parent'],'parent_tree':plan['parent_tree'],'package':PKG,'runtime':runtime_pin,'review_request':request_pin,'files':list(REG.values()),'local_files':LOCAL,'public_files':c['public_files'],'counts':counts,'operations':runtime['operations']}
(ROOT/'PUBLICATION_REGISTRY.json').write_bytes(jb(registry))
(ROOT/'FROZEN_PINS.json').write_bytes(jb({'runtime':runtime_pin,'request':request_pin,'controls':controls,'deltas':deltas,'static':static_pin,'counts':counts,'registry_entries':len(REG),'local_files':len(LOCAL),'frozen_checks':checks_count}))
print(json.dumps({'status':'FROZEN_INERT','runtime':runtime_pin,'review_request':request_pin,'counts':counts,'checks':checks_count,'deltas':{'wrapper':len(wd['groups']),'gate':len(gd['groups']),'report':len(rd['groups']),'publisher':len(pd['groups']),'workflow':len(wfd['groups']),'caller':len(ops),'key_orders':len(key_orders)},'public_comparisons':len(required),'registry_entries':len(REG),'local_files':len(LOCAL)},indent=2))
