#!/usr/bin/env python3
"""Exact F894 original-authority joins for two unentered consumer sources; no Lean."""
from pathlib import Path
import hashlib,json,re,stat
W=Path(__file__).resolve().parent
checks=[]
def need(ok,label):
 checks.append({'label':label,'pass':bool(ok)})
 if not ok:raise RuntimeError(label)
def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def raw(p):return (W/p).read_bytes()
def read(p):return json.loads(raw(p))
S=read('MATERIALIZATION_SPEC.json')
for r in S['files']:need(pin(raw(r['path']))==r['pin'],'whole input '+r['path'])
F=read('input/f894_original/PROVIDER.json');A=read('input/f894_original/ACCEPTANCE.json')
E=read('input/f894_original/export.json');R=read('input/f894_original/LEAN_VERIFICATION.json')
C=read('input/f894_original/COMPLETION.json')
need(F['status']=='LOCAL_FOUR_GATE_VERIFIED','local provider qualification')
need(F['authority']['original_acceptance_record']==A,'whole original acceptance retained')
need(F['authority']['component_acceptance']==pin(raw('input/f894_original/ACCEPTANCE.json')),'acceptance identity')
need(A['outcome']==pin(raw('input/f894_original/LEAN_VERIFICATION.json')),'actual original outcome')
need(A['original_text_export']==pin(raw('input/f894_original/export.json')),'actual complete original export')
need(A['completion']==pin(raw('input/f894_original/COMPLETION.json')),'actual completion')
need(A['source_entry']==pin(raw('input/f894_original/source_consumption.json')),'actual source entry')
need(A['canonical_pool_admission'] is False and R['canonical_pool_admission'] is False,'no canonical promotion')
need(R['status']=='PASS_LOCAL_ALL_FOUR_GATES' and C['accepted'] is True,'actual local four-gate PASS')
need(R['accepted_modules']==[F['module']] and C['module']==F['module'],'same accepted module')
need([s['kind'] for s in R['stages']]==['compile','default_replay','imported_axiom_audit','full_literal_audit'],'original four-stage order')
for i,(s,a) in enumerate(zip(R['stages'],A['ordered_original_stages'])):
 need(s['status']=='PASS' and s['returncode']==0 and s['started'] is True and not s['timed_out'],'actual stage '+str(i))
 need(s['kind']==a['kind'] and s['stage_elapsed_seconds']==a['stage_elapsed_seconds'],'original stage identity '+str(i))
 need(s['protected_unchanged'] is True and a['protected_unchanged'] is True,'original integrity '+str(i))
 for k,field in [('resource','resources'),('log','logs'),('query','queries')]:
  p=a.get('original_'+k)
  if p is None:continue
  matched=[r for r in E['files'] if r['path'].startswith(field+'/') and {x:r[x] for x in ('bytes','sha256','git_blob')}==p]
  need(bool(matched),'original evidence '+str(i)+' '+k)
need(R['accepted_provider_replays_started']==R['accepted_provider_stage_reruns_started']==R['provider_reconstruction_attempts']==0,'no original supplier execution')
need(R['runtime_inputs_unchanged'] and not R['final_input_integrity_errors'] and not R['local_final_integrity_errors'],'original final integrity')
objects=R['generated_objects_preserved'];need(len(objects)==1,'one same compiled object')
o=objects[0];need({'bytes':o['bytes'],'sha256':o['sha256'],'git_blob':o['logical_git_blob']}==F['object'] and o['component_accepted'] is True,'actual raw object join')
copy=read('input/f894_original/LOCAL_COPY_RECEIPT.json')
need(copy['provider_row']==pin(raw('input/f894_original/PROVIDER.json')) and copy['component_authority']==pin(raw('input/f894_original/ACCEPTANCE.json')),'isolated copy receipt authority')
for r in copy['copied']:
 p=Path(r['destination_path']);st=p.lstat()
 need(stat.S_ISREG(st.st_mode) and not p.is_symlink() and stat.S_IMODE(st.st_mode)==0o444,'regular readonly cached '+r['kind'])
 need(pin(p.read_bytes())==r['pin']==F[r['kind']],'current exact copied '+r['kind'])
base=read('input/old124/PLAN.json')['providers']
for id,queries in [('646137',1),('41e334',2)]:
 prefix='targets/'+id+'/'
 old=read(prefix+'ORIGINAL_PLAN.json');new=read(prefix+'EFFECTIVE_125_PLAN.json');join=read(prefix+'JOIN.json')
 need(len(old['providers'])==len(base)==124,'original124 count '+id)
 for m,r in base.items():need(old['providers'][m]==new['providers'][m]==r,'literal124 '+id+' '+m)
 need(old['pending_providers']=={F['module']:F['original_frozen_record']},'one exact historical pending supplier '+id)
 need(new['providers'][F['module']]==F,'whole new local row '+id)
 need(new['pending_providers']=={} and len(new['providers'])==125,'effective125 no pending '+id)
 need(new['targets']==old['targets'],'literal target row '+id)
 for key in ['graph','topological_order','standard_roots']:need(new[key]==old[key],'literal '+key+' '+id)
 need(new['original_source_plan']==pin(raw(prefix+'ORIGINAL_PLAN.json')),'original plan identity '+id)
 need(new['authority_resolution']['whole_selected_provider']==pin(raw('input/f894_original/PROVIDER.json')),'whole provider pin '+id)
 need(new['accepted_provider_count']==125 and new['historical_provider_count']==124 and new['local_four_gate_provider_count']==1 and new['pending_provider_count']==0,'qualified counts '+id)
 graph=new['graph'];order=new['topological_order']
 need(len(graph)==len(order)==len(set(order))==126 and set(graph)==set(order),'closed126 graph '+id)
 need(sum(1 for ds in graph.values() for d in ds if d in graph)==194,'literal194 project edges '+id)
 pos={m:i for i,m in enumerate(order)}
 need(all(d in new['standard_roots'] or d in pos and pos[d]<pos[m] for m,ds in graph.items() for d in ds),'topological import closure '+id)
 t=new['targets'][0]
 for k,name in [('source','SOURCE'),('audit','FULL'),('imported_audit','IMPORTED')]:
  b=raw(prefix+name+'.lean.txt');need(pin(b)==t[k],'literal '+name+' '+id)
  commands=[s for s in b.decode().splitlines() if s.lstrip().startswith('#')]
  expected=[] if name=='SOURCE' else ['#print axioms '+x for x in t['theorem_endpoints']]
  need(commands==expected,'exact queries '+name+' '+id)
 need(len(t['theorem_endpoints'])==queries and t['predicate_bodies']==0,'exact public audit count '+id)
 need(re.findall(r'(?m)^import\s+([A-Za-z0-9_.]+)\s*$',raw(prefix+'SOURCE.lean.txt').decode())==['Lean',F['module']],'exact imports '+id)
 need(join['effective_plan']==pin(raw(prefix+'EFFECTIVE_125_PLAN.json')) and join['selected_provider_pin']==pin(raw('input/f894_original/PROVIDER.json')),'explicit authority join '+id)
 need(not Path('/workspace/scratch/5c8c105226cc/local_first_entry_consumption',t['source']['git_blob']+'.json').exists(),'no consumer entry '+id)
result={'schema':'p196.f894-two-consumers.actual-intake-checks.v1','status':'PASS_METADATA_AND_EXISTING_COPY_CUSTODY_NO_NATIVE','passed':len(checks),'failed':0,'checks':checks,'old_provider_rows_per_target':124,'local_verified_addition':1,'new_target_count':2,'provider_replays':0,'provider_builds':0,'native_actions':0,'source_entries':0,'canonical_pool_admission':False,'qualification':'Actual metadata validation and readonly hashing of one already-copied accepted pair. No reservation or native readiness is asserted; future controllers must bind fresh Root authority.'}
with (W/'ACTUAL_JOIN_CHECKS.json').open('xb') as f:f.write((json.dumps(result,indent=2)+'\n').encode())
print(json.dumps({'passed':len(checks),'failed':0,'native_actions':0}))
