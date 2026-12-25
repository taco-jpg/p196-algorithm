from pathlib import Path
import hashlib,json,re,importlib.util,time
T=time.monotonic()
W=Path('/dev/shm/p196-exact506-completion37')
S=Path('/tmp/p196-completion37-native-checkout/research/checkpoints/ffba-left-tail-verified52/completion37-source-20261224')
D=Path('/tmp/p196-native509-checkpoint')
O=Path('/tmp/p196-accepted509-preparation')
checks=[];pins={}
def H(b):return hashlib.sha256(b).hexdigest()
def check(n,v):
 checks.append({'id':n,'passed':bool(v)})
 assert v,n
def read(p,h=None):
 p=Path(p);check('regular '+str(p),p.is_file() and not p.is_symlink());b=p.read_bytes()
 if h:check('hash '+str(p),H(b)==h)
 pins[str(p)]={'sha256':H(b),'bytes':len(b)}
 return b
def J(b):return json.loads(b)
def E(x):return (json.dumps(x,sort_keys=True,indent=2)+'\n').encode()
def put(rel,b):
 p=D/rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b);check('copy '+rel,H(p.read_bytes())==H(b))
graw=read(W/'new_target_gate/receipt.json','ce2fbc7afab9bddd2b47d02e82283effa3e59af947797243ce7822c9b3241360');g=J(graw)
iraw=read(W/'intake.json','6cfb049c17fd08ffe54fb66a54081dba881d6f7313105dbfcc05869ceba0a6e3');i=J(iraw)
praw=read(W/'plan.json','ed63b356414ccf09cdb6cd5d5872f8407e268513b7409fa54f6ba6d12be3380a');p=J(praw)
araw=read(W/'accepted506.json',i['accepted_manifest_sha256']);old=J(araw)
craw=read('/workspace/scratch/ffba608bf883/p196-runtime/root35/original36_acceptance/accepted506_core.json','cca8c6d63a224f00abb825f96c45bfce19d46fec775cb708a0a0171d39e2dc57')
mraw=read(S/'manifest.json','81a4c69bf377a9b879f913ecfeac991d6b59c0a6f82580775e8b4ddb112fbcf5');m=J(mraw)
rraw=read(S/'registry.json','56d89fde88a964e21b9ae2a605b02986495c00f9b43f8fe75441ff19af651a30');reg=J(rraw)['Completion37']
project=lambda rs:[{k:r[k] for k in ['module','source_sha256','object_sha256','imports']} for r in rs]
check('terminal',g['status']=='FAILED_INDIVIDUAL_RESULTS_PRESERVED' and 'finished_utc' in g)
check('exact prior506',len(old)==506 and project(old)==J(craw)['pairs'])
check('plan source and prior',p['accepted']==old and p['new_targets']==m['targets'])
names=[x['module'] for x in m['targets']]
check('exact36 order',len(names)==36 and reg['modules']==names==g['requested_new_modules']==[x['module'] for x in g['targets']])
check('exact83 endpoints',reg['endpoints']==[e for x in m['targets'] for e in x['endpoints']] and len(reg['endpoints'])==len(set(reg['endpoints']))==83)
check('unchanged old zero proofs',g['accepted_object_pairs_unchanged']==506 and g['accepted_dependency_compilations_in_this_gate']==g['accepted_dependency_replays']==i['accepted_source_compilations']==i['accepted_object_replays']==0)
passed=[x for x in g['targets'] if x['status']=='PASSED'];failed=[x for x in g['targets'] if x['status']=='FAILED_NOT_ACCEPTED'];blocked=[x for x in g['targets'] if x['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS']
check('partition',(len(passed),len(failed),len(blocked),g['endpoint_audits_checked'],g['new_objects_checked'])==(3,3,30,6,3))
check('failed blocked lists',[x['module'] for x in failed]==g['failed_modules'] and [x['module'] for x in blocked]==g['blocked_modules'])
check('fresh snapshot',not D.exists());D.mkdir()
for rel,b in [('gate.json',graw),('intake506.json',iraw),('plan.json',praw),('accepted506.json',araw),('accepted506_core.json',craw),('source_manifest.json',mraw),('registry.json',rraw)]:put('evidence/original37/'+rel,b)
parserpath=W/'evidence/helpers/lean_source.py'
read(parserpath,'95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764')
spec=importlib.util.spec_from_file_location('p196_accept37_parser',parserpath);parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
def axioms(t):
 a={n:[s.strip() for s in x.split(',') if s.strip()] for n,x in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",t)}
 for n in re.findall(r"'([^']+)' does not depend on any axioms",t):a[n]=[]
 return a
accepted=list(old);have={x['module'] for x in old};new=[]
by={x['module']:x for x in m['targets']}
for x in g['targets']:
 name=x['module'];q=by[name]
 check('target '+name,x['source_sha256']==q['source_sha256'] and x['endpoints']==q['endpoints'])
 obj=W/'lean'/(name.replace('.','/')+'.olean')
 if x['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS':
  check('blocked object absent '+name,not obj.exists());continue
 rb=read(x['builder_receipt'],x['builder_receipt_sha256']);b=J(rb)
 check('builder identity '+name,b['module']==name and b['source_sha256']==q['source_sha256'])
 sb=read(b['source_snapshot'],q['source_sha256'])
 check('snapshot frozen '+name,sb==read(S/q['source_path'],q['source_sha256']))
 rel='evidence/original37/targets/'+name.replace('.','_')+'/'
 put(rel+'receipt.json',rb)
 for step in b['steps']:put(rel+step['name']+'.log',read(step['log'],step['log_sha256']))
 if x['status']=='FAILED_NOT_ACCEPTED':
  check('failed unaccepted '+name,b['passed'] is False and not obj.exists());continue
 check('native stages '+name,b['passed'] is True and b['source_unchanged'] is True and b['axiom_audit_passed'] is True and [z['name'] for z in b['steps']]==['compile','official_kernel_replay'] and all(z['exit_code']==0 for z in b['steps']))
 check('native tools '+name,b['lean_sha256']==i['lean_sha256'] and b['checker_sha256']==i['checker_sha256'])
 check('object pin '+name,b['olean_sha256']==x['object_sha256'])
 check('source imports '+name,parser.imports(sb.decode())==q['imports'] and all(not d.startswith('P196.') or d in have for d in q['imports']))
 a=x['imported_endpoint_audit'];al=read(a['log'],a['log_sha256']);put(rel+'imported_audit.log',al)
 check('audit success '+name,a['exit_code']==0 and a['error_class'] is None)
 aa=axioms(al.decode());ca=axioms(Path(b['steps'][0]['log']).read_text())
 check('audit endpoints '+name,set(aa)==set(q['endpoints']) and aa==x['imported_endpoint_axioms'] and all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in aa.values()))
 check('compile axioms '+name,ca==b['axioms'] and all(e in ca and ca[e]==aa[e] for e in q['endpoints']) and all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in ca.values()))
 ab=read(a['command'][-1]);put(rel+'imported_audit.lean.txt',ab)
 check('audit script '+name,parser.imports(ab.decode())==[name] and re.findall(r'^#print axioms\s+(\S+)\s*$',ab.decode(),re.M)==q['endpoints'])
 row={'module':name,'source_relative':name.replace('.','/')+'.lean','object_relative':name.replace('.','/')+'.olean','source_sha256':x['source_sha256'],'object_sha256':x['object_sha256'],'imports':q['imports'],'source_path':'native37/'+name.replace('.','/')+'.lean','object_status':'EXACT_NATIVE37_PASSED_OBJECT','recovery_action':'EXACT_NATIVE_BYTES_REUSED_NO_PROOF_EXECUTION','original_acceptance':{'kind':'native37_individual_pass','gate_receipt_sha256':H(graw),'builder_receipt_sha256':H(rb),'imported_audit_log_sha256':H(al),'endpoints':q['endpoints'],'axioms':aa},'source_origins':[q['provenance']['origin']]}
 accepted.append(row);new.append(row);have.add(name)
check('exact ordered509',len(accepted)==len(have)==509 and accepted[:506]==old)
for row in accepted:
 for kind,suffix in [('source','.lean'),('object','.olean')]:
  rel=row['module'].replace('.','/')+suffix
  check('canonical '+kind+row['module'],row[kind+'_relative']==rel)
  put('lean/'+rel,read(W/'lean'/rel,row[kind+'_sha256']))
check('only accepted objects',{f.relative_to(D/'lean').as_posix() for f in (D/'lean').rglob('*.olean')}=={x['object_relative'] for x in accepted})
for f in sorted((W/'evidence/helpers').glob('*.py')):put('evidence/helpers/'+f.name,read(f))
builder=read(W/'trusted_build.py',i['trusted_build_sha256']);put('trusted_build.py',builder)
check('same builder helper',builder==(D/'evidence/helpers/build.py').read_bytes())
core={'schema':'p196-exact509-core-from-native37/v1','previous_accepted_count':506,'previous_core_sha256':H(craw),'individual_passes':3,'individual_endpoint_audits':6,'whole_original_gate_passed':False,'original_gate_receipt_sha256':H(graw),'original_intake_sha256':H(iraw),'original_plan_sha256':H(praw),'original_controller_commit':'8c93e10e14569a86a1f0cd4a08969cff65b638dd','execution_context':'LOCAL_NATIVE_ORIGINAL37','pairs':project(accepted)}
put('accepted509.json',E(accepted));put('accepted509_core.json',E(core));put('accepted_new3.json',E(new))
check('terminal still exact',read(W/'new_target_gate/receipt.json',H(graw))==graw and read(W/'intake.json',H(iraw))==iraw and read(W/'plan.json',H(praw))==praw)
manifest={'schema':'p196-native509-direct-local-checkpoint/v1','status':'VERIFIED_ACCEPTED_SOURCE_OBJECT_SNAPSHOT_NO_PROOF_EXECUTION','source_work':str(W),'accepted_count':509,'previous_accepted_count':506,'individual_passes':3,'individual_endpoint_audits':6,'original_failed_count':3,'original_blocked_count':30,'whole_original_gate_passed':False,'gate_sha256':H(graw),'intake_sha256':H(iraw),'plan_sha256':H(praw),'accepted_core_sha256':H(E(core)),'accepted_manifest_sha256':H(E(accepted)),'original_archive_reopened':False,'source_compilations':0,'object_replays':0,'endpoint_audits_executed':0,'files':{}}
for f in sorted(D.rglob('*')):
 if f.is_file():v=f.read_bytes();manifest['files'][f.relative_to(D).as_posix()]={'bytes':len(v),'sha256':H(v)}
manifest['file_count']=len(manifest['files']);manifest['total_bytes']=sum(v['bytes'] for v in manifest['files'].values())
(D/'checkpoint_manifest.json').write_bytes(E(manifest))
report={'schema':'p196-native37-independent-acceptance-and-native509-snapshot/v1','status':'PASS','check_count':len(checks),'previous_pairs_unchanged':506,'new_passes':3,'new_endpoint_audits':6,'accepted_count':509,'failed':3,'blocked':30,'original_whole_gate_passed':False,'checkpoint':str(D),'checkpoint_manifest_sha256':H(E(manifest)),'accepted509_core_sha256':H(E(core)),'accepted509_manifest_sha256':H(E(accepted)),'accepted_source_object_files':1018,'snapshot_file_count':manifest['file_count'],'snapshot_total_bytes':manifest['total_bytes'],'elapsed_seconds':time.monotonic()-T,'source_compilations':0,'object_replays':0,'endpoint_audits_executed':0,'archive_reads':0,'historical_receipts_reaudited':False,'current_original_receipts_reaudited':True,'new_mathematical_acceptance_is_original_execution_only':True}
O.mkdir(exist_ok=True)
(O/'acceptance_checks.json').write_bytes(E({'checks':checks,'input_pins':pins}))
(O/'independent_acceptance.json').write_bytes(E(report));(O/'accepted509_core.json').write_bytes(E(core));(O/'accepted_new3.json').write_bytes(E(new))
print(json.dumps(report,sort_keys=True))
