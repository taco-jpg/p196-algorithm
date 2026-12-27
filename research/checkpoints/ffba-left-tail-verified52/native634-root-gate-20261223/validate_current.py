from pathlib import Path
import hashlib,json,re
root=Path('/workspace/scratch/ffba608bf883/ffba_recovery91')
here=root/'native634_root_peer'
checks=[]
def check(label,value):
 checks.append({'id':label,'pass':bool(value)})
def sha(s):return hashlib.sha256(s.encode()).hexdigest()
def git(s):
 b=s.encode();return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def exact(s,r):
 return len(s.encode())==r['bytes'] and sha(s)==r['sha256'] and git(s)==r.get('computed_git_blob',r.get('git_blob_computed',r.get('git_blob')))
def read(p):return (root/p).read_text()
def audits(s):
 stack=[];out=[]
 for line in s.splitlines():
  n=re.fullmatch(r'namespace ([A-Za-z0-9_.]+)',line.strip())
  e=re.fullmatch(r'end(?: ([A-Za-z0-9_.]+))?',line.strip())
  a=re.fullmatch(r'#print axioms ([A-Za-z0-9_.]+)',line.strip())
  if n:stack.append(n.group(1))
  elif e and stack:stack.pop()
  elif a:
   name=a.group(1)
   out.append(name if name.startswith('UniformCapLeftTailDynamics.') else '.'.join(stack+[name]))
 return out
mt=read('native634/COMPLETE_RECOVERY_MAP.json');m=json.loads(mt)
old=json.loads(read('native633/COMPLETE_RECOVERY_MAP.json'))
p=m['sections']['provider']['files'];c=m['sections']['controls']['files'];a=m['sections']['preparation']['files']
oc=old['sections']['controls']['files'];op=old['sections']['provider']['files']
check('complete sealed author map',sha(mt)=='f201a2e6236de4e701b9362906d692651bc4795c13fb9cdfd39710567d4d9d76' and len(mt.encode())==6501202)
bt=read('native634/LOCAL_BINDING.json')
check('complete local binding',exact(bt,m['binding_identity']) and bt==m['binding_text'])
for row in m['binding']['files']:
 s=m['sections'][row['section']]['files'][row['path']]
 check('bound and materialized '+row['section']+'/'+row['path'],exact(s,row) and Path(row['local_path']).read_bytes()==s.encode())
check('exact109 complete files',len(m['binding']['files'])==109 and sum(len(v['files']) for v in m['sections'].values())==109)
plan=json.loads(c['target_plan.json']);scope=json.loads(c['root_authority/ROOT_SCOPE.json'])
prev=json.loads(oc['target_plan.json']);spec=json.loads(p['copy633_spec.json'])
core=json.loads(read('native633_original_intake/core645.json'))
preliminary=json.loads(read('native633_original_intake/remaining8_accepted310_scope.json'))
check('exact authoritative core645',c['core645.json']==p['core645.json']==read('native633_original_intake/core645.json'))
check('actual acceptance body',c['adopted_authority/current_native_acceptance.json']==p['original633_acceptance.json']==read('native633_original_intake/acceptance645.json'))
check('fixed immutable parent',scope['candidate_parent']=='1094d26a54f9fa650ec6b1413d8babaf385e964c' and scope['candidate_parent_tree']=='7524827d61dd206fd507002a7f59c9f3310a76f3')
check('fixed8/39/310',len(plan['targets'])==8 and sum(len(t['expected_audits']) for t in plan['targets'])==39 and plan['authority']['accepted_pairs']==310)
check('literal later7 target records',plan['targets'][1:]==prev['targets'][2:])
for key in ['module','direct_imports','expected_audits','theorem_body_count','autoImplicit_false','max_heartbeats','source_file']:
 check('first repair preserves '+key,plan['targets'][0][key]==prev['targets'][1][key])
repair=read('phase42_preimages_repair926395/RootEightPhaseFortyThreeSevenPhaseFortyTwoPreimages.lean')
check('exact first repaired source',c[plan['targets'][0]['source_file']]==repair and sha(repair)=='ae1c4976fa370d2baaaf4ee0938c8df81212d67343a9c6ec004cbde5d2619a30')
check('exact Cap89 full repair authority',c['adopted_peers/target_01_repair_cap_peer.json']==read('phase42_preimages_repair926395_cap_peer/review.json') and c['adopted_peers/target_01_repair_cap_binding.json']==read('phase42_preimages_repair926395_cap_peer/LOCAL_BINDING.json'))
for i,t in enumerate(plan['targets']):
 s=c[t['source_file']]
 check('target identity '+t['module'],sha(s)==t['source_sha256'] and git(s)==t['source_git_blob'] and len(s.encode())==t['source_bytes'])
 check('target exact imports '+t['module'],re.findall(r'^import ([^\s]+)$',s,re.M)==t['direct_imports'])
 check('target exact audits '+t['module'],audits(s)==t['expected_audits'])
 if i:check('later source literal '+t['module'],s==oc[prev['targets'][i+1]['source_file']])
check('total74064 source bytes',sum(t['source_bytes'] for t in plan['targets'])==74064)
closure_wrapper=json.loads(c['accepted310_closure.json'])
check('closure wrapper current authority',closure_wrapper['accepted_count']==645 and closure_wrapper['core_sha256']==sha(c['core645.json']))
closure=closure_wrapper['pairs']
check('closure exactly original intake selection',closure==scope['accepted_closure']==preliminary['accepted_closure'])
check('closure unique310',len(closure)==len({r['module'] for r in closure})==310)
for x in closure:
 check('accepted tuple literal '+x['module'],{k:v for k,v in x.items() if k!='ordinal'}==core['pairs'][x['ordinal']-1])
accepted={x['module']:x for x in closure};targets={x['module']:x for x in plan['targets']}
seen=set()
def visit(name):
 if name in targets:
  for v in targets[name]['direct_imports']:visit(v)
 elif name in accepted:
  if name not in seen:
   seen.add(name)
   for v in accepted[name]['imports']:visit(v)
 elif name.startswith('P196.'):
  raise AssertionError('missing project import '+name)
for n in targets:visit(n)
check('selected310 exact reachable closure',seen==set(accepted))
check('accepted modules never targets',not set(accepted).intersection(targets))
check('all native limits literal',plan['resources']==prev['resources'])
check('artifact633 exact terminal identity',spec['artifact']['id']==17941749672 and spec['artifact']['size_in_bytes']==1019885159 and spec['artifact']['sha256']=='113b1c5de6f27ca0b7c36123cd615662a15985268c85f3794963081391cb7de8')
check('exact620proof621total selection',spec['selected_pairs']==310 and spec['selected_source_object_members']==620 and spec['opened_member_body_limit']==621 and spec['selected_pair_bytes']==226184290 and spec['selected_total_bytes']==786600868)
check('all old consoles closed in scope',scope['closed_original_consoles']==[627,628,629,630,631,632,633])
check('additional research excluded',scope['additional_research_sources']==0)
delta=json.loads(a['execution_delta.json'])
def inverse(label,before,after,d):
 check(label+' baseline identity',exact(before,d['before']))
 check(label+' successor identity',exact(after,d['after']))
 lines=before.splitlines(keepends=True);rev=after.splitlines(keepends=True)
 check(label+' line count',len(lines)==len(rev))
 for e in d['edits']:
  j=e['line']-1
  check(label+' exact changed line '+str(j+1),lines[j]==e['before'] and rev[j]==e['after'])
  lines[j]=e['after'];rev[j]=e['before']
 check(label+' whole forward and inverse',''.join(lines)==after and ''.join(rev)==before)
for n,d in delta['files'].items():inverse(n,oc[n],c[n],d)
pd=json.loads(p['source_delta.json'])
inverse('provider',op['copy_original632_selected309.py'],p['copy_original633_selected310.py'],pd['line_inverse'])
for n in delta['unchanged_execution_files']:check('unchanged trusted execution '+n,c[n]==oc[n])
check('original633 full Cap2830 reused',c['adopted_peers/native633_cap_full_review.json']==read('native633_cap_peer/review.json'))
ws=json.loads((here/'actual_base_workflow_texts.json').read_text())
inv=json.loads((here/'actual_base_workflow_inventory.json').read_text());lookup={x['path']:x for x in inv}
check('actual base66 cardinality',len(ws)==len(inv)==66)
for w in ws:check('actual inherited workflow '+w['path'],git(w['text'])==lookup[w['path']]['sha'] and len(w['text'].encode())==lookup[w['path']]['size'])
tr=json.loads((here/'trigger_check.json').read_text())
check('all66 inherited selectors exclude634',tr['status']=='PASS' and tr['count']==66 and all(not r['native634_triggered'] for r in tr['workflows']))
report={'schema':'p196-native634-root-static-continuation/v1','status':'PASS' if all(r['pass'] for r in checks) else 'FAIL','checks':checks,'scope':m['binding']['scope'],'authority':645,'parent':scope['candidate_parent'],'source_only_peer':89,'prior_full_control_peer':2830,'changed_execution_lines_read':{'provider':81,'harness':42,'runtime':10,'workflow':32},'execution':{'proof':0,'provider':0,'original_endpoint':0,'ref':0},'qualification':'Data/identity/scope checks; complete new control peer and actual candidate gate remain required.'}
(here/'static_validation.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'failures':[r for r in checks if not r['pass']]}))
