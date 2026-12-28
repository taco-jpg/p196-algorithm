from pathlib import Path
from decimal import Decimal
import json,hashlib,shutil
B=Path(__file__).resolve().parent;P=B/'packet';P.mkdir(exist_ok=False);W=Path('/workspace/scratch')
pubs=json.loads((B/'PUBLICATIONS.json').read_text())
def fp(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def put(n,x):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2)+'\n')
def copy(p,n):
 d=P/n;d.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,d);assert fp(p)==fp(d);return fp(d)
runs={114:('root64-refined-full114','target_01/RUN.json'),117:('root64-refined-local-diagnostic117','progress/RUN.json'),121:('root64-refined-three-scalars-full121','target_01/RUN.json'),123:('root64-refined-linked-full123','target_01/RUN.json'),124:('root64-refined-linked-diagnostic124','progress/RUN.json'),126:('root64-refined-public-context-full126','target_01/RUN.json'),127:('root64-refined-public-tactic-localization127','progress/RUN.json'),128:('root64-refined-public-tactic-localization128','progress/RUN.json'),129:('root64-refined-table-projection-full129','target_01/RUN.json')}
entries=[];reports=[]
def record(label,path,category,publication=None,authority=None,wrapper=None):
 r=json.loads(path.read_text());record_file=f'records/{label}/RUN.json';binding=copy(path,record_file)
 stages=r.get('stages') or [r]
 assert all('seconds' in s and 'returncode' in s for s in stages)
 item={'label':label,'category':category,'original_path':str(path),'complete_record':record_file,'binding':binding,'publication':publication,'status':r.get('status'),'source':r.get('source'),'stages':len(stages)}
 if authority:
  item['authority_binding']=copy(authority,f'records/{label}/AUTHORITY.json');assert r['authority']==item['authority_binding']
 if wrapper:item['wrapper_binding']=copy(wrapper,f'records/{label}/WRAPPER.py')
 reports.append(item)
 for n,s in enumerate(stages):
  entries.append({'attempt':label,'category':category,'stage_index':n,'stage':s.get('stage','diagnostic_compile' if category=='diagnostic' else 'instrumentation_smoke'),'seconds_recorded':str(s['seconds']),'returncode':s['returncode'],'timed_out':s.get('timed_out'),'command':s['command'],'log':s.get('log_binding',s.get('log')),'limits':r.get('limits'),'elapsed_time_kind':'wall time from saved wrapper, includes process wait and timeout cleanup; scalar wrapper also includes post-input verification','active_seconds_separately_recorded':None,'cleanup_seconds_separately_recorded':None,'cpu_seconds_used':None,'unknown_fields_are_zero':False})
for n,(d,p) in runs.items():
 base=W/d;diag='diagnostic' in d or 'localization' in d
 record(str(n),base/p,'diagnostic' if diag else 'full_module',pubs[str(n)],base/('DIAGNOSTIC_AUTHORITY.json' if diag else 'FIVE_LOCAL_AUTHORITY.json'),base/('RUN_DIAGNOSTIC.py' if diag else 'RUN_TARGET_LOCAL.py'))
for n,d in [(118,'root64-refined-future22-scalar-repair118'),(119,'root64-refined-forward-bound-scalar119'),(120,'root64-refined-rows-scalar120')]:
 base=W/d
 paths=sorted((base/'history').glob('*/LEAN_VERIFICATION.json'))+[base/'LEAN_VERIFICATION.json']
 for p in paths:
  suffix='accepted' if p.parent==base else p.parent.name
  record(f'{n}-{suffix}',p,'isolated_scalar',pubs[str(n)])
record('127-marker-smoke',W/'root64-refined-public-tactic-localization127/MARKER_SMOKE_RESULT.json','instrumentation_smoke')
def total(rows):return str(sum((Decimal(x['seconds_recorded']) for x in rows),Decimal(0)))
prior=[e for e in entries if e['category'] in ['full_module','diagnostic'] and e['attempt']!='129']
full=[e for e in entries if e['category']=='full_module'];diag=[e for e in entries if e['category']=='diagnostic']
scalar=[e for e in entries if e['category']=='isolated_scalar'];success=[e for e in entries if e['attempt']=='129']
assert len(prior)==8 and len(full)==7 and len(diag)==4 and len(scalar)==13 and len(entries)==25
ledger={'schema':1,'status':'RECOVERED_EXACT_RECORDED_COSTS_WITH_EXPLICIT_UNKNOWNS','scope':'Same Refined public theorem across full114/121/123/126/129 and diagnostics117/124/127/128; scalar repair attempts118/119/120 and one instrumentation smoke separately included. Accepted Middle/Forward are not rerun or charged again.','records':reports,'processes':entries,'totals':{'prior_full_and_diagnostics_before129_seconds':total(prior),'successful129_compile_replay_audit_seconds':total(success),'full_and_diagnostics_including129_seconds':total(full+diag),'isolated_scalar_all_failed_and_accepted_stages_seconds':total(scalar),'all_recorded_processes_including_smoke_seconds':total(entries),'unique_attempt_records':len(reports),'processes':len(entries),'pre129_full_attempts':4,'pre129_diagnostics':4,'successful129_processes':3},'allowance_accounting':{'retained_full_authority_limit_per_stage_seconds':1200,'retained_scalar_limit_per_stage_seconds':60,'original_same_theorem_cumulative_allowance_seconds':None,'original_remaining_cumulative_allowance_before129_seconds':None,'original_cumulative_allowance_status':'NOT_ESTABLISHED_IN_RETAINED_AUTHORITIES','129_derivation_from_original_remaining_cumulative_allowance':'NOT_ESTABLISHED; old authorities enforce per-process caps but contain no same-theorem cumulative allowance or debit ledger. This recovery does not retroactively create authorization or rewrite those records.','active_cleanup_separation':'UNKNOWN; elapsed time includes waiting/timeout reap, but separate active and cleanup timestamps were not recorded. Unknown is not zero.','new_sequence_or_task_is_budget_reset':False,'earlier_costs_zeroed':False,'further_Refined_native_runs_authorized_by_this_artifact':False},'mathematical_result':{'checked_full129':'ace990685009f025dd3dbc6ec9100f52af5136bb','original17_14_five_retained':True,'focused_fix':'Two unused private binder alpha-renames and explicit ten-row T/R literal projection replace the localized table-bound omega.','standard_axioms_only':True,'closed':True},'new_native_processes':0,'old_records_modified':False,'P196':'UNDECIDED'}
put('LEDGER.json',ledger);copy(B/'PUBLICATIONS.json','PUBLICATIONS.json');copy(__file__,'RECOVER_LEDGER.py')
manifest={str(p.relative_to(P)):fp(p) for p in sorted(P.rglob('*')) if p.is_file()}
(B/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'status':ledger['status'],'totals':ledger['totals'],'files':len(manifest),'bytes':sum(x['bytes'] for x in manifest.values()),'cumulative_allowance':'UNKNOWN','new_native_processes':0}))
