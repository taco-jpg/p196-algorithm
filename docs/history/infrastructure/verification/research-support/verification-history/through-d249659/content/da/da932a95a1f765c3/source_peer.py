"""Bind the retained whole846/18 peer and two independently reviewed normalization deltas."""
from pathlib import PurePosixPath
import importlib.util,json,re

EXPECTED = {
 '289': ('681bc2cb8db66d727c55e2ab0b6c311c04a9bb50','c6b2d996731a1ed5937155c1ce8137ef90067317','efcc6cb429842d4fb44023c4c70513ad529a32f8',65,13),
 '1510': ('e6dc25547e0cc1a29012a867224a767d25172300','3fc9ed59d8d0d7f524edb487bd609baa42085ece','fe874f82c1ab2978124771321152b67250b8faac',28,11)
}
def norm(x):return {k:x[k] for k in ('bytes','sha256','git_blob')}
def verify_source_peers(C,W,exact,need):
 need([x['short'] for x in C['targets']]==['289','1510'],'fixed independent retry order')
 old=C['original_whole_review'];OR=W/old['root']
 for x in (old['config'],old['helper']):exact((W/x['relative_path']).read_bytes(),x)
 oldC=json.loads((W/old['config']['relative_path']).read_bytes())
 spec=importlib.util.spec_from_file_location('retained_original_2891510_source_review',W/old['helper']['relative_path'])
 m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
 result=m.verify_source_peers(oldC,OR,exact,need)
 need(result['full_theorems']==5 and result['predicates']==0 and result['endpoints']==5,'retained original complete whole peer')
 need(len(C['repair_authorities'])==2,'two distinct source delta bindings')
 for r,t,ot in zip(C['repair_authorities'],C['targets'],oldC['targets']):
  key=t['short'];mp,dp,sp,delta,count=EXPECTED[key]
  need(r['short']==key and r['map']['git_blob']==mp and r['root_delta']['git_blob']==dp and t['source']['git_blob']==sp,'exact reviewed selected delta pins')
  raw=(W/r['map']['relative_path']).read_bytes();exact(raw,r['map']);packet=json.loads(raw);files={}
  for row in packet['files']:
   rel=PurePosixPath(row['relative_path']);need(not rel.is_absolute() and '..' not in rel.parts,'owned repair relative path')
   data=(W/r['root']/rel).read_bytes();exact(data,row);files[row['relative_path']]=data
  for k in ('source','audit'):need(norm(packet[k])==norm(t[k]),'selected packet '+k)
  need(norm(packet['dependency_plan'])==norm(t['plan']),'selected plan exact packet')
  oldsrc=(OR/ot['source_path']).read_bytes();oldaud=(OR/ot['audit_path']).read_bytes();oldplan=json.loads((OR/ot['source_plan_path']).read_bytes())
  src=(W/t['source_path']).read_bytes();aud=(W/t['audit_path']).read_bytes();pr=(W/t['source_plan_path']).read_bytes()
  for data,p in [(src,t['source']),(aud,t['audit']),(pr,t['plan'])]:exact(data,p)
  need(src==files[packet['source']['relative_path']] and aud==oldaud==files[packet['audit']['relative_path']],'whole selected source and literal old audit')
  repair=json.loads(files[packet['repair']['relative_path']]);need(repair['byte_delta']==len(src)-len(oldsrc)==delta,'exact measured source byte delta')
  need(norm(repair['original_source'])==norm(ot['source']) and norm(repair['selected_source'])==norm(t['source']),'repair source endpoints')
  forward=oldsrc.decode()
  for edit in repair['edits']:
   need(forward.count(edit['old'])==1,'unique complete forward replacement')
   forward=forward.replace(edit['old'],edit['new'])
  need(forward.encode()==src,'whole exact source forward transform')
  inverse=src.decode()
  for edit in reversed(repair['edits']):
   need(inverse.count(edit['new'])==1,'unique complete inverse replacement')
   inverse=inverse.replace(edit['new'],edit['old'])
  need(inverse.encode()==oldsrc,'whole exact source inverse')
  plan=json.loads(pr)
  for k in ('providers','graph','topological_order','accepted_provider_count','pending_provider_count','node_count','standard_runtime_roots'):
   need(plan[k]==oldplan[k],'literal old plan '+k)
  for k in ('module','audit','imports','theorem_endpoints','definition_endpoints'):
   need(plan['target'][k]==oldplan['target'][k],'literal complete public contract '+k)
  need(plan['target']['source']==norm(t['source']),'selected new plan source identity')
  for contract in plan['target']['theorem_endpoints']:
   name=contract['name'];local=name.rsplit('.',1)[1];typ=contract['raw_type']
   need('theorem '+local+typ+' := by' in src.decode(),'selected complete theorem type '+name)
   need('example'+typ+' :=\n  _root_.'+name+' '+' '.join(contract['callers']) in aud.decode(),'literal full imported audit '+name)
  for data,label in ((src,'source'),(aud,'audit')):
   need(re.findall(r'^#print axioms (\S+)\s*$',data.decode(),re.M)==t['endpoints'],'selected exact '+label+' endpoint order')
  rb=(W/r['root_delta']['relative_path']).read_bytes();exact(rb,r['root_delta']);review=json.loads(rb)
  need(review['reviewer']=='/root' and review.get('source_author',review.get('author'))=='/root/issue_frontier','distinct delta review roles')
  need(review['status']=='SOURCE_REPAIR_REVIEWED_NATIVE_PENDING' and review['passed']==count and review['failed']==0 and len(review['checks'])==count and all(x['pass'] is True for x in review['checks']),'all actual distinct delta comparisons')
  need(review['original_complete_mathematical_peer']=='2fd272d6f33bdd8853897f16f96465e4ff29781d' and review['native_actions']==0,'whole prior peer retained and delta native0')
  need(review.get('new_source',review.get('source'))==sp and review.get('old_source',review.get('original_source'))==ot['source']['git_blob'],'independent exact old/new sources')
  need(review.get('new_plan',review.get('plan'))==t['plan']['git_blob'],'independent selected plan')
  for x in (r['failed_outcome'],r['failed_log']):exact((W/x['relative_path']).read_bytes(),x)
  failure=json.loads((W/r['failed_outcome']['relative_path']).read_bytes())
  need(r['failed_outcome']['git_blob']==r['original_failure_outcome'] and r['failed_log']['git_blob']==r['original_failure_log'],'actual failure custody pins')
  need(failure['status']=='FAILED_PRESERVED' and failure['module']==t['module'] and norm(failure['source'])==norm(ot['source']) and norm(failure['audit'])==norm(ot['audit']),'original failed source and audit preserved')
  need(len(failure['actions'])==1 and failure['actions'][0]['name']=='strict-build' and failure['actions'][0]['status']=='failed' and failure['actions'][0]['exit_code']==1 and not failure['actions'][0]['wall_timeout'],'original strict-only failure preserved')
  need(failure['actions'][0]['log_sha256']==r['failed_log']['sha256'],'actual complete failure log identity')
 return {'status':'RETAINED_WHOLE_PEER_AND_TWO_DISTINCT_DELTAS_BOUND','full_theorems':5,'predicates':0,'endpoints':5,'original_whole_checks':846,'original_assessments':18,'delta_checks':[13,11],'native_actions':0}
