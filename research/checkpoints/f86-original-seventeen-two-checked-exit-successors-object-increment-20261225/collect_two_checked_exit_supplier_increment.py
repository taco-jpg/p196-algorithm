from pathlib import Path
import json,hashlib,re,shutil,ast
R=Path('/home/agent/audit-two-checked-exit-supplier-increment-0001');R.mkdir(exist_ok=True)
B=Path('/workspace/scratch/root468-original-u26-one-sevenrows49-full151')
S=Path('/home/agent/audit-original-seventeen-two-checked-exit-successors-0001')
old=json.loads((B/'EXTRA_CHECKED_OBJECTS.json').read_text());byold={v['module']:v for v in old['objects'].values()}
accepted_path=Path('/workspace/scratch/root64-middle-local-diagnostic102/ROOT_PREPARATION_REVIEW.json');accepted=json.loads(accepted_path.read_text())['accepted_objects'];base={p.removesuffix('.olean').replace('/','.'):v for p,v in accepted.items()}
u=json.loads((S/'EXACT_SOURCE_CLOSURE.json').read_text())['checked_supplier_union']['rows'];u_by={x['module']:x for x in u};scan=json.loads((R/'RECEIPT_LOCATOR_SCAN.json').read_text())
def fpb(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
cache={}
def fp(p):
 p=Path(p)
 if str(p)not in cache:cache[str(p)]=fpb(p.read_bytes())
 return cache[str(p)]
def matches(p,pin):return all(fp(p)[k]==v for k,v in pin.items()if k in ['bytes','sha256','git_blob_sha1','mode'])
checks=[];gaps=[];qualifications=[];rows=[]
def ck(n,v):checks.append({'check':n,'pass':bool(v)});assert v,n
def put(n,obj):(R/n).write_text(json.dumps(obj,indent=2)+'\n')
def copy_exact(src,rel):
 src=Path(src);dst=R/'evidence'/rel;dst.parent.mkdir(parents=True,exist_ok=True)
 if dst.exists():assert dst.read_bytes()==src.read_bytes(),str(dst)
 else:shutil.copyfile(src,dst)
 return {'original_path':str(src),'saved_path':str(dst),'identity':fp(src),'whole_body_exact':True}
def find_exact(pin,candidates,extra_roots=(),filename=None):
 seen=set();observed=[]
 for p in list(candidates)+[p for root in extra_roots if root.is_dir() for p in root.rglob(filename or '*') if p.is_file()]:
  p=Path(p)
  if str(p)in seen or not p.is_file():continue
  seen.add(str(p));observed.append({'path':str(p),'identity':fp(p)})
  if matches(p,pin):return p,observed
 return None,observed
ck('prior_registry_exact',fp(B/'EXTRA_CHECKED_OBJECTS.json')['sha256']=='dd1a994b73033a969d7d211e2e654abc260874a8632407bcd376913f2c014f03')
ck('prior98',old['supplier_count']==98 and old['saved_successful_stages']==294 and old['failed']==0)
ck('source_union84',len(u)==84)
new=[x for x in u if x['module']not in byold and x['module']not in base]
ck('exact49_additions',len(new)==49)
known={k:v['binding']for k,v in byold.items()};known.update(base)
for x in new:known[x['module']]=x['binding']
for x in u:ck('supplier_union_join:'+x['module'],all(known[x['module']][k]==v for k,v in x['binding'].items()if k in ['bytes','sha256','git_blob_sha1','mode']))
for x in new:
 m=x['module'];sr=next(y for y in scan if y['module']==m);d=Path(sr['directory']);cand=[z for z in sr['receipts']if z['matches_object'] and z['status'].startswith('PASS_')]
 cand.sort(key=lambda z:('/packet/'not in z['path'],z['path']));ck('saved_receipt_available:'+m,bool(cand));rp=Path(cand[0]['path']);rec=json.loads(rp.read_text());dirs=list(dict.fromkeys([rp.parent,d,Path(x['paths'][0]).parent]));pfx=m+'/'
 ck('object:'+m,matches(x['paths'][0],x['binding']) and all(rec['object'][k]==v for k,v in x['binding'].items()))
 ck('three_successful_stages:'+m,len(rec['stages'])==3 and [z['stage']for z in rec['stages']]==['compile','official_replay','imported_audit'] and all(z['returncode']==0 and z['timed_out']is False and (z.get('object')==rec['object'] if 'object'in z else m=='UpperTenSmallPhaseSuccessor' and z['stage']=='imported_audit' and z.get('all_input_object_source_audit_and_runtime_bindings_unchanged')is True)for z in rec['stages']))
 ck('foundation:'+m,rec['foundation']['sha256']==old['foundation']['sha256'])
 ck('runtime:'+m,rec['runtime']['compiler']['sha256']==old['runtime']['compiler']['sha256'] and rec['runtime']['checker']['sha256']==old['runtime']['checker']['sha256'])
 ck('recorded_limits:'+m,rec['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864})
 ck('standard_axioms:'+m,set(rec['axioms'])<={'propext','Classical.choice','Quot.sound'})
 if m=='UpperTenSmallPhaseSuccessor':
  srj=json.loads((d/'AUDIT_OVERLAY_STREAMING_RESULT.json').read_text());ck('streaming_audit_object_and_same_stages',srj['object']==rec['object'] and srj['stages']==rec['stages'][2:] and srj['compile_or_replay_repeated'] is False)
  qualifications.append({'module':m,'classification':'EXISTING_STREAMING_AUDIT_STAGE_OBJECT_SCOPE','top_level_result_object':srj['object'],'stage_object_field_absent':True,'unchanged_bindings_boolean':rec['stages'][2]['all_input_object_source_audit_and_runtime_bindings_unchanged'],'original_stage_not_modified':True,'result_evidence':copy_exact(d/'AUDIT_OVERLAY_STREAMING_RESULT.json',pfx+'AUDIT_OVERLAY_STREAMING_RESULT.json')})
 row={'module':m,'object_path':x['paths'][0],**x['binding'],'receipt_path':str(rp),'receipt_identity':fp(rp),'saved_receipt':rec,'receipt_evidence':copy_exact(rp,pfx+'LEAN_VERIFICATION.json'),'stages':[],'dependency_manifest_candidates':[],'existing_qualifications':[]}
 for role,n in [('source',m+'.lean'),('audit',m+'Audit.lean')]:
  pin=rec[role];paths=[q/n for q in dirs];found,observed=find_exact(pin,paths,dirs,n)
  if found:
   e=copy_exact(found,pfx+role+'.lean');row[role]={'original_local_path':str(paths[0]),'exact_pinned_body_path':str(found),'receipt_identity':pin,'receipt_body_exact':True,'evidence':e}
   if observed and observed[0]['identity']['sha256']!=pin['sha256']:qualifications.append({'module':m,'role':role,'classification':'EXISTING_EXACT_SAVED_BODY_SELECTED','observed_candidates':observed,'selected':str(found),'original_modified':False})
  else:
   gaps.append({'module':m,'role':role,'expected':pin,'candidates':observed});row[role]={'unresolved':True,'receipt_identity':pin,'observed_candidates':observed}
 for z in rec['stages']:
  st=z['stage'];cwd=Path(z['cwd']);logpin=z.get('log_binding',{'sha256':z.get('log_sha256')});lp=z['log'];paths=[rp.parent/lp,d/lp,cwd/lp,cwd/Path(lp).name]
  found,obs=find_exact(logpin,paths,dirs,Path(lp).name)
  stage=dict(z)
  if found:stage['log_evidence']=copy_exact(found,pfx+st+'.log')
  else:gaps.append({'module':m,'role':st+' log','expected':logpin,'candidates':obs})
  rpin=z.get('resource_receipt',z.get('resource_evidence_binding'));rn=z.get('resource_receipt_file',st+'.resource.json');paths=[rp.parent/rn,d/rn,cwd/rn,cwd/Path(rn).name]
  if rpin:
   found,obs=find_exact(rpin,paths,dirs,Path(rn).name)
   if found:stage['resource_evidence_saved']=copy_exact(found,pfx+st+'.resource.json');stage['resource_body']=json.loads(found.read_text());stage['resource_receipt_bound']=True
   else:gaps.append({'module':m,'role':st+' resource','expected':rpin,'candidates':obs})
  else:
   available=next((p for p in paths if p.is_file()),None);stage['resource_receipt_bound']=False
   if available:stage['resource_evidence_saved']=copy_exact(available,pfx+st+'.resource.json');stage['resource_body']=json.loads(available.read_text());stage['resource_qualification']='Available saved resource body has no separate hash field in this historical stage receipt; no new native measurement is inferred.'
   else:stage['resource_qualification']='Historical receipt records limits and native command but no separate measured resource file is present at its retained paths.'
  row['stages'].append(stage)
 rows.append(row)
put('INCREMENT_COLLECTION_PARTIAL.json',{'schema':1,'status':'PARTIAL_BINDING_COLLECTION','baseline':{'path':str(B/'EXTRA_CHECKED_OBJECTS.json'),'identity':fp(B/'EXTRA_CHECKED_OBJECTS.json')},'rows':rows,'checks':checks,'gaps':gaps,'qualifications':qualifications,'native_reruns':0,'historical_checker_reruns':0})
print(json.dumps({'rows':len(rows),'checks':len(checks),'gaps':gaps,'qualifications':qualifications},indent=2))
