from pathlib import Path
import json,hashlib,shutil,copy,stat,ast
base=Path('/home/agent/cap_eight18_repair1_gate_f3_0001')
oldbase=Path('/home/agent/cap_eight18_repair1_gate_0001')
prior=oldbase/'packet'
packet=base/'packet'
C=json.loads((base/'CONSTANTS.json').read_text())
olddata=json.loads((oldbase/'FINAL_DATA_BINDINGS.json').read_text())
oldrows=olddata['files']
assert not packet.exists()
shutil.copytree(prior,packet)
def body(p): return (packet/p).read_bytes()
def obj(p): return json.loads(body(p))
def stamp(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(p,v):
 b=v if isinstance(v,bytes) else (v.encode() if isinstance(v,str) else (json.dumps(v,indent=2,ensure_ascii=False)+'\n').encode())
 dest=packet/p;dest.parent.mkdir(parents=True,exist_ok=True)
 temp=dest.with_name(dest.name+'.f3-tmp');temp.write_bytes(b);temp.chmod(0o644);temp.replace(dest)
def rows(ex=()):
 return {p.relative_to(packet).as_posix():stamp(p.read_bytes()) for p in sorted(packet.rglob('*')) if p.is_file() and p.relative_to(packet).as_posix() not in ex}
checks=[]
def check(name,ok):
 checks.append({'check':name,'pass':bool(ok)})
 if not ok:raise AssertionError(name)
for p,r in oldrows.items():
 check('exact original disabled fence2 body '+p,stamp(body(p))==r)
changed=['ACTUAL_NATIVE_CLAIM.json','CLAIM_QUALIFICATION.json','SCOPE.json','CONTROL_REVIEW_REQUIREMENTS.json','FINALIZATION_CONTRACT.json','PACKAGE.json','PROVENANCE.json','CONTROLLER_DELTA.json','REPAIR1_CHANGE_INVENTORY.json','AUTHOR_STATIC_CHECKS.json','CONFIG_DELTA.json','SOURCE_MANIFEST.json','BODY_BINDINGS.json','gate_pins.json','preparation/AUTHORING_HISTORY.json']
hist='prior/repair1_fence2_9c037'
for p in changed:write(hist+'/'+p,body(p))
added=['FENCE3_DELTA.json','FENCE3_CHANGE_INVENTORY.json','FENCE3_BODY_PRESERVATION.json','FENCE3_AUTHOR_CHECKS.json','preparation/FENCE2_SOURCE_READBACK.json','authoring/FENCE3_METADATA_SUCCESSOR.py','preparation/FENCE3_ROOT_CLAIM_RECEIPT.json']
known=set(oldrows)|{hist+'/'+p for p in changed}|set(added)
newcount=len(known)
task=C['task']
assert task['fence']==3
write('ACTUAL_NATIVE_CLAIM.json',{'task':task})
write('preparation/FENCE3_ROOT_CLAIM_RECEIPT.json',{'schema':1,'task':task,'source':'Exact root-supplied successful same-owner recovery-claim structured snapshot, after prior renewal returned INVALID_ARGUMENT. No new claim was invoked by this author.','prior_fence':2,'prior_claim':hist+'/ACTUAL_NATIVE_CLAIM.json','snapshot_not_current_TTL_assertion':True,'root_live_renewal_required_before_activation':True})
q=obj('CLAIM_QUALIFICATION.json');q['task']=task;q['historical_previous_fence2_claim']=hist+'/ACTUAL_NATIVE_CLAIM.json';q['expiry_recovery']='Root reported expiry of fence2, failed renewal INVALID_ARGUMENT, and successful same-owner recovery claim fence3.';write('CLAIM_QUALIFICATION.json',q)
q=obj('SCOPE.json');q['fence']=3;write('SCOPE.json',q)
q=obj('CONTROL_REVIEW_REQUIREMENTS.json');q['frozen_current_fence']=3;q['current_task_snapshot']=task;write('CONTROL_REVIEW_REQUIREMENTS.json',q)
q=obj('FINALIZATION_CONTRACT.json');q['sole_candidate_parent']=C['parent'];q['current_fence']=3;q['original_disabled_fence2_preserved']=hist+'/';write('FINALIZATION_CONTRACT.json',q)
q=obj('PACKAGE.json');q['parent']=C['parent'];q['native_task_fence']=3;q['current_body_count']=newcount;q['fence_successor']={'base_disabled_commit':C['parent'],'base_packet_tree':'b75cd66c84173c8b244ea62d83f6b6e59e906fb6','old_fence':2,'new_fence':3,'changed_metadata_files':len(changed),'new_metadata_and_history_files':len(known)-len(oldrows),'code_changes':0,'source_changes':0};write('PACKAGE.json',q)
q=obj('PROVENANCE.json');q['fence3_successor']={'base_disabled_commit':C['parent'],'prior_complete_readback':'preparation/FENCE2_SOURCE_READBACK.json','current_claim':'preparation/FENCE3_ROOT_CLAIM_RECEIPT.json','exact_delta':'FENCE3_DELTA.json','prior_original_bodies':hist+'/','only_metadata_changed':True,'live_TTL_not_asserted':True};write('PROVENANCE.json',q)
q=obj('CONTROLLER_DELTA.json');oldguard=q['strict_fence_guard'];assert 'bothfence2' in oldguard;q['strict_fence_guard']=oldguard.replace('bothfence2','bothfence3');write('CONTROLLER_DELTA.json',q)
q=obj('REPAIR1_CHANGE_INVENTORY.json');q['current_parent']=C['parent'];q['current_complete_count']=newcount;q['fence3_successor']='FENCE3_CHANGE_INVENTORY.json';write('REPAIR1_CHANGE_INVENTORY.json',q)
q=obj('preparation/AUTHORING_HISTORY.json');q['new_issuance_fence']=3;q['prior_disabled_fence2_commit']=C['parent'];q['prior_fence2_history']=hist+'/preparation/AUTHORING_HISTORY.json';q['fence3_metadata_delta']='FENCE3_DELTA.json';write('preparation/AUTHORING_HISTORY.json',q)
write('preparation/FENCE2_SOURCE_READBACK.json',(base/'FENCE2_SOURCE_READBACK.json').read_bytes())
write('authoring/FENCE3_METADATA_SUCCESSOR.py',Path(__file__).read_bytes())
core={k:v for k,v in obj('gate_pins.json').items() if k!='files'};core['native_task_fence']=3
def diff(a,b,path=''):
 if type(a) is dict and type(b) is dict:
  out=[]
  for k in sorted(set(a)|set(b)):
   p=path+'/'+k.replace('~','~0').replace('/','~1')
   if k not in a:out.append({'path':p,'op':'add','after':b[k]})
   elif k not in b:out.append({'path':p,'op':'remove','before':a[k]})
   else:out+=diff(a[k],b[k],p)
  return out
 return [] if type(a)==type(b) and a==b else [{'path':path,'op':'replace','before':a,'after':b}]
def apply(o,ds,rev=False):
 out=copy.deepcopy(o)
 for d in reversed(ds) if rev else ds:
  parts=[k.replace('~1','/').replace('~0','~') for k in d['path'].split('/')[1:]]
  p=out
  for k in parts[:-1]:p=p[k]
  k=parts[-1]
  if (d['op']=='add' and rev) or (d['op']=='remove' and not rev):del p[k]
  else:p[k]=copy.deepcopy(d['before'] if rev else d['after'])
 return out
configs=[]
for e in json.loads((prior/'CONFIG_DELTA.json').read_text())['files']:
 p=e['file'];a=json.loads((oldbase/'baseline'/p).read_text())
 if p=='gate_pins.json':
  a={k:v for k,v in a.items() if k!='files'};b=core
 else:b=obj(p)
 ds=diff(a,b);check('original failed baseline config inverse '+p,apply(a,ds)==b and apply(b,ds,True)==a)
 row={'file':p,'before':stamp((oldbase/'baseline'/p).read_bytes()),'groups':ds,'complete_forward_inverse':True}
 if p=='gate_pins.json':row.update(projection='All fields except generated files map',files_map_rule='Exact SHA256 of every current file except gate_pins.json. Original maps retained under both prior roots; current final readback binds the full map.')
 else:row['after']=stamp(body(p))
 configs.append(row)
write('CONFIG_DELTA.json',{'schema':1,'status':'EXACT_CONFIG_FORWARD_AND_INVERSE','files':configs,'generated_maps':obj(hist+'/CONFIG_DELTA.json')['generated_maps'],'all_overwritten_originals':'BASELINE_PRESERVATION.json','fence3_prior_delta':'FENCE3_DELTA.json'})
fenced=[]
for p in changed:
 if p in ['AUTHOR_STATIC_CHECKS.json','CONFIG_DELTA.json','SOURCE_MANIFEST.json','BODY_BINDINGS.json','gate_pins.json']:continue
 a=json.loads((prior/p).read_text());b=obj(p);ds=diff(a,b)
 check('fence3 exact json forward inverse '+p,apply(a,ds)==b and apply(b,ds,True)==a)
 fenced.append({'file':p,'before':stamp((prior/p).read_bytes()),'after':stamp(body(p)),'groups':ds,'complete_forward_inverse':True})
a={k:v for k,v in json.loads((prior/'gate_pins.json').read_text()).items() if k!='files'}
ds=diff(a,core);check('only pinned native_task_fence changed in pins core',ds==[{'path':'/native_task_fence','op':'replace','before':2,'after':3}])
fenced.append({'file':'gate_pins.json','projection':'All fields except generated files map','groups':ds,'complete_core_forward_inverse':apply(a,ds)==core and apply(core,ds,True)==a})
write('FENCE3_DELTA.json',{'schema':1,'status':'EXACT_METADATA_ONLY_FENCE3_FORWARD_AND_INVERSE','baseline_commit':C['parent'],'previous_fence':2,'current_fence':3,'files':fenced,'generated_metadata':['CONFIG_DELTA.json','AUTHOR_STATIC_CHECKS.json','SOURCE_MANIFEST.json','BODY_BINDINGS.json','gate_pins.json:files'],'complete_inverse_rule':'Restore every changed original body from '+hist+'/ and remove only the listed additions in FENCE3_CHANGE_INVENTORY.json. No code or selected source changes.','current_claim':'preparation/FENCE3_ROOT_CLAIM_RECEIPT.json','source_or_control_approval_promoted':False})
write('FENCE3_CHANGE_INVENTORY.json',{'schema':1,'baseline_commit':C['parent'],'baseline_files':len(oldrows),'current_files':newcount,'modified':changed,'added':sorted(known-set(oldrows)),'removed':[],'preserved_original_root':hist,'current_scope':C['scope'],'code_changed':False,'workflow_changed':False,'mathematical_source_changed':False,'controller_guard_qualification':'Existing positive integer + claim/pins equality is unchanged. No hardcoded fence2 comparison or code edit is required.','independent_control_review':'PENDING'})
preserved={p:{'retained_path':hist+'/'+p if p in changed else p,**r} for p,r in oldrows.items()}
write('FENCE3_BODY_PRESERVATION.json',{'schema':1,'baseline_commit':C['parent'],'baseline_tree':C['parent_tree'],'baseline_packet_tree':'b75cd66c84173c8b244ea62d83f6b6e59e906fb6','count':len(oldrows),'changed_copies':len(changed),'records':preserved,'all_original_bodies_unchanged_at_retained_paths':True,'original881_remain_retained':True,'source_of_authority':'Complete previous1012-byte verification/current Git tree and32 fresh unique whole-body readbacks plus980 exact authenticated reuses, preserved under preparation/FENCE2_SOURCE_READBACK.json.'})
for p in ['run_gate.py','WORKFLOW.yml','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','accepted_imports.json','runtime_manifest.json','sources/OuterElevenTenEightFourNineEighteen.lean.txt','audits/OuterElevenTenEightFourNineEighteen.lean.txt','source_reviews/OuterElevenTenEightFourNineEighteen.json','CONTROLLER_DELTA.json']:
 if p!='CONTROLLER_DELTA.json':check('exact frozen unchanged operative body '+p,body(p)==(prior/p).read_bytes())
check('pending two-field control descriptor unchanged',core['control_review']==json.loads((prior/'gate_pins.json').read_text())['control_review'] and set(core['control_review'])=={'file','sha256'})
check('disabled unchanged blockers',core['enabled'] is False and len(core['activation_blockers'])==2)
check('same limits and43/1/1/3',core['new_scope']==C['scope'] and core['limits']==C['limits'])
check('all source review/schema bindings unchanged',core['source_authorities']==json.loads((prior/'gate_pins.json').read_text())['source_authorities'])
oldchecks=obj(hist+'/AUTHOR_STATIC_CHECKS.json')
write('FENCE3_AUTHOR_CHECKS.json',{'schema':1,'status':'PASS_DATA_ONLY_METADATA_AMENDMENT_NOT_INDEPENDENT_REVIEW','checks':checks,'check_count':len(checks),'all_pass':True,'prior_authored_checks':oldchecks['check_count'],'prior_receipt':hist+'/AUTHOR_STATIC_CHECKS.json','no_controller_helper_Lean_model_provider_ref_action':True,'no_new_Library_rematerialization':True,'final_generated_map_checks':'Whole final-body readback receipt covers generated map closure.'})
outchecks=copy.deepcopy(oldchecks);outchecks['check_count']=oldchecks['check_count']+len(checks);outchecks['checks']=oldchecks['checks']+checks;outchecks['fence3_metadata_amendment']='FENCE3_AUTHOR_CHECKS.json';outchecks['prior_check_count']=oldchecks['check_count'];write('AUTHOR_STATIC_CHECKS.json',outchecks)
source_ex=obj('SOURCE_MANIFEST.json')['excludes'];write('SOURCE_MANIFEST.json',{'schema':1,'scope':C['scope'],'rows':rows(source_ex),'excludes':source_ex,'cycles':'Manifest then body bindings then gate pins; external independent review excludes only its current receipt.'})
body_ex=obj('BODY_BINDINGS.json')['excludes'];write('BODY_BINDINGS.json',{'schema':1,'rows':rows(body_ex),'excludes':body_ex})
core['files']={p:r['sha256'] for p,r in rows(['gate_pins.json']).items()};write('gate_pins.json',core)
final=rows()
assert set(final)==known
for p,r in preserved.items():assert stamp(body(r['retained_path']))=={k:v for k,v in r.items() if k!='retained_path'}
for p,h in core['files'].items():assert final[p]['sha256']==h
assert len(core['files'])==newcount-1 and set(core['files'])==set(final)-{'gate_pins.json'}
for n in ['SOURCE_MANIFEST.json','BODY_BINDINGS.json']:
 j=obj(n);assert j['rows']=={k:v for k,v in final.items() if k not in j['excludes']}
actualchanged=[p for p in oldrows if final[p]!=oldrows[p]]
assert set(actualchanged)==set(changed)
assert core['native_task_fence']==obj('ACTUAL_NATIVE_CLAIM.json')['task']['fence']==obj('SCOPE.json')['fence']==obj('CONTROL_REVIEW_REQUIREMENTS.json')['current_task_snapshot']['fence']==3
assert core['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':final['INDEPENDENT_CONTROL_REVIEW.json']['sha256']}
assert core['closure']=={'file':'accepted_imports.json','sha256':final['accepted_imports.json']['sha256'],'expected_import_count':43}
for p in packet.rglob('*'):
 if p.is_file():assert not p.is_symlink() and stat.S_IMODE(p.lstat().st_mode)==0o644
for p,r in oldrows.items():assert stamp((prior/p).read_bytes())==r
out={'schema':1,'status':'PASS_DISABLED_FENCE3_COMPLETE_DATA_BINDING','constants':C,'packet':str(packet),'files':final,'count':len(final),'bytes':sum(r['bytes'] for r in final.values()),'pins':len(core['files']),'immutable_approval':len(core['files'])-1,'overwritten':actualchanged,'added':sorted(set(final)-set(oldrows)),'removed':[],'source_control_native_workflow_changes':0,'fence3_checks':len(checks),'previous_author_checks':oldchecks['check_count'],'checks':outchecks['check_count'],'all_previous1012_and_original881_retained':True,'runtime_or_old_accepted_input_admission':False,'controller_helper_Lean_model_provider_ref_actions':0}
(base/'FINAL_DATA_BINDINGS.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k not in ['files','constants','overwritten','added']}))

