from pathlib import Path
import hashlib, json, os, re
ROOT=Path('/workspace/scratch/494839441414')
BASE=ROOT/'runtime_pending/actual_continuation/seven_row_projection'
ATT=BASE/'local_seven_row_projection_attempt01'
ALLOWED={'propext','Classical.choice','Quot.sound'}
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,b):
 with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
 assert p.read_bytes()==b
 return pin(b)
checks=[]
def ck(n,v):checks.append({'check':n,'pass':bool(v)});assert v,n
assert not (BASE/'AUTHENTICATION.json').exists(),'authentication exists; reconcile rather than repeating copies'
cfg=read(BASE/'CONFIG.json');imp=read(BASE/'IMPORTS.json');g=read(ATT/'RESULT.json');batch=read(ATT/'BATCH_CONSUMED.json')
ck('one current source outcome',len(g['results'])==len(cfg['sources'])==1)
ck('config exact',g['config']==pin((BASE/'CONFIG.json').read_bytes()))
ck('original imports exact',g['hydration']==pin((BASE/'IMPORTS.json').read_bytes()))
ck('consumed batch exact',g['batch_consumed']==pin((ATT/'BATCH_CONSUMED.json').read_bytes()) and batch['status']=='CONSUMED_BEFORE_FIRST_COMPILER_INVOCATION')
tool=read(ROOT/'runtime_cache/OFFICIAL_LEAN_RUNTIME_IDENTITY.json')
ck('official compiler full bytes',g['executable']==tool['executable']==pin(Path(tool['executable_path']).read_bytes()) if 'executable_path' in tool else g['executable']==tool['executable'])
ck('official runtime record',g['toolchain']==pin((ROOT/'runtime_cache/OFFICIAL_LEAN_RUNTIME_IDENTITY.json').read_bytes()))
ck('limits unchanged',cfg['limits']=={'wall_seconds_per_source':1200,'address_space_bytes':6442450944,'threads':1})
history={'source_scope':cfg['authorization']['source_scope'],'subject_sources':[x['pin'] for x in cfg['sources']],'prior_current_subject_invocations':0}
ck('exact source pin',[x['pin']['git_blob'] for x in cfg['sources']]==['aa81c29f91c19b8d4814f669299a4637e8a40f4b'])
ck('two unique originals',len(imp['installed'])==len({x['module'] for x in imp['installed']})==2)
for row in imp['installed']:
 p=Path(row['path']);q=ATT/'objects'/Path(*row['module'].split('.')).with_suffix('.olean')
 ck('unchanged read-only original '+row['module'],pin(p.read_bytes())==row['object']==pin(q.read_bytes()) and p.stat().st_mode&0o222==q.stat().st_mode&0o222==0)
observed=[];accepted=[]
for i,subject in enumerate(cfg['sources']):
 globalrow=g['results'][i];e=ATT/('source_'+str(i))
 ck(str(i)+':exact scope source',globalrow['module']==subject['module'] and globalrow['source']==subject['pin'])
 if globalrow['status']=='BLOCKED_NOT_INVOKED':
  ck(str(i)+':blocked never invoked',globalrow['compiler_invocations']==0 and not e.exists())
  observed.append(globalrow);continue
 r=read(e/'RESULT.json');intent=read(e/'CONSUMED.json');source=(e/'SOURCE.lean.txt').read_bytes();out=(e/'STDOUT.txt').read_bytes();err=(e/'STDERR.txt').read_bytes()
 ck(str(i)+':complete global source record',globalrow==dict(r,result_pin=pin((e/'RESULT.json').read_bytes())))
 ck(str(i)+':one original source process',r['compiler_invocations']==1 and r['limits']==cfg['limits'])
 ck(str(i)+':source exact',pin(source)==subject['pin']==r['source'])
 ck(str(i)+':source consumed first',r['consumed']==pin((e/'CONSUMED.json').read_bytes()) and intent['status']=='CONSUMED_BEFORE_COMPILER_INVOCATION' and intent['batch']==g['batch_consumed'])
 ck(str(i)+':official command',r['command']==intent['command'] and r['cwd']==intent['cwd'] and r['command'][1]=='-j1' and pin(Path(r['command'][0]).read_bytes())==g['executable'])
 ck(str(i)+':full stdout stderr',pin(out)==r['stdout'] and pin(err)==r['stderr'])
 audits=[{'declaration':m.group(1),'axioms':[x.strip() for x in (m.group(2) or '').split(',') if x.strip()]} for m in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",out.decode(),re.S)]
 ck(str(i)+':audit observations exact',audits==r['printed_axioms'])
 ck(str(i)+':audit selector flag truthful',r['print_names_exact']==([x['declaration'] for x in audits]==subject['prints']))
 clean=[x['declaration'] for x in audits]==subject['prints'] and all(set(x['axioms'])<=ALLOWED for x in audits)
 ck(str(i)+':axiom flag truthful',r['standard_axioms_only']==clean)
 ck(str(i)+':zero accepted source replay',r['old_source_replays']==r['original_endpoint_requests']==0)
 observed.append({'module':r['module'],'source':r['source'],'result':pin((e/'RESULT.json').read_bytes()),'status':r['status'],'stdout':r['stdout'],'stderr':r['stderr'],'process':{k:r[k] for k in ['returncode','elapsed_seconds','termination','launch_error','command','cwd','lean_path','limits','compiler_invocations']},'printed_axioms':audits,'adoptable_object':r['adoptable_object'],'object':r['object']})
 if r['status']=='PASS':
  ck(str(i)+':accepted process and audits',r['returncode']==0 and r['termination'] is None and r['launch_error'] is None and r['adoptable_object'] and clean and len(audits)==[11][i])
  raw=Path(r['object_path']).read_bytes();ck(str(i)+':full raw identity',pin(raw)==r['object'])
  ck(str(i)+':retained gzip identity',pin(Path(r['compressed_path']).read_bytes())==r['compressed'])
  target=ROOT/'runtime_cache/accepted_imports'/Path(*r['module'].split('.')).with_suffix('.olean')
  assert not target.exists(),'accepted target exists; reconcile before another copy'
  target.parent.mkdir(parents=True,exist_ok=True);write(target,raw);os.chmod(target,0o444)
  ck(str(i)+':accepted copy identity and mode',pin(target.read_bytes())==r['object'] and target.stat().st_mode&0o222==0)
  accepted.append({'module':r['module'],'source':r['source'],'object':r['object'],'path':str(target),'read_only':True,'process':pin((e/'RESULT.json').read_bytes()),'stdout':r['stdout'],'compressed':r['compressed'],'compressed_path':r['compressed_path'],'qualification':'LOCAL_OFFICIAL_SOURCE_PROCESS_AXIOMS_PASS_RAW_VERIFIED_RESTORE_ONLY','subject_dependencies':intent['subject_dependencies'],'history':{'source_handoff':cfg['authorization'],'scope':cfg['scope'],'original_history':history}})
 else:
  ck(str(i)+':failed source not accepted',r['status']=='FAILURE' and not r['adoptable_object'])
ck('all process counters match',g['compiler_invocations']==sum(x['compiler_invocations'] for x in g['results']) and g['pass_count']==len(accepted) and g['failure_count']==sum(x['status']=='FAILURE' for x in g['results']) and g['blocked_count']==sum(x['status']=='BLOCKED_NOT_INVOKED' for x in g['results']))
clarification=read(BASE/'GLOBAL_STATUS_CLARIFICATION.json')
ck('original batch-label discrepancy exact',g['status']=='MIXED_OR_FAILURE' and len(accepted)==1 and g['failure_count']==g['blocked_count']==0 and clarification['original_global_result']==pin((ATT/'RESULT.json').read_bytes()) and clarification['authenticated_scope_status']=='PASS')
ck('global zero replay',g['old_source_replays']==g['original_endpoint_requests']==0)
auth={'schema':'p196-seven-row-projection-original-authentication-v1','status':'ORIGINAL_OUTCOMES_AUTHENTICATED','scope':cfg['scope'],'global_result':pin((ATT/'RESULT.json').read_bytes()),'reported_global_status':g['status'],'authenticated_global_status':'PASS','global_status_clarification':pin((BASE/'GLOBAL_STATUS_CLARIFICATION.json').read_bytes()),'source_outcomes':observed,'accepted_count':len(accepted),'original_history':history,'checks':checks,'pass_checks':len(checks),'fail_checks':0,'accepted_source_compiles':0,'original_endpoint_requests':0,'canonical_acceptance':False,'ledger_adoption':False}
ap=write(BASE/'AUTHENTICATION.json',(json.dumps(auth,indent=2)+'\n').encode())
for row in accepted:row['authentication']=ap
rp=write(BASE/'ACCEPTED_ORIGINALS.json',(json.dumps(accepted,indent=2)+'\n').encode())
print(json.dumps({'authentication':ap,'accepted_rows':rp,'checks':len(checks),'accepted_count':len(accepted),'objects':[{'module':x['module'],'source':x['source'],'object':x['object'],'path':x['path']} for x in accepted]}))
