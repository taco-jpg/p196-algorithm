from pathlib import Path
from decimal import Decimal
import hashlib,json,os,stat,re
out=Path(__file__).resolve().parent
spec=json.loads((out/'CONTROL_SPEC.json').read_text());root=Path(spec['packet']['local_directory'])
checks=[]
def check(n,v):
 checks.append({'name':n,'pass':bool(v)})
 assert v,n
def pin(p):
 p=Path(p);assert stat.S_ISREG(p.lstat().st_mode) and not p.is_symlink()
 n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for z in iter(lambda:f.read(1048576),b''):s.update(z);g.update(z)
 return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def read(n):return json.loads((root/n).read_text())
for n,p in spec['raw_pins'].items():check('Frozen '+n,pin(root/n)==p)
check('Independent whole inverse and actual evidence',all(spec['independent_checks'].values()))
i=read('INPUT_BINDINGS.json');a=read('PRELAUNCH_AUTHORITY.json');h=read('PRIOR_ATTEMPT_HISTORY.json');rest=read('RESTORATION_READBACK.json');m=read('MARKER_PLAN.json');d=read('DIAGNOSTIC_TACTIC_RUNTIME.json')
check('Current counts',len(i['objects'])==70 and len(i['runtime_and_standard'])==1476 and len(i['sources'])==2)
for row in i['objects']:check('Object '+row['module'],pin(row['path'])==row['binding'] and Path(row['path']).stat().st_mode&0o777==row['permissions'])
for row in i['runtime_and_standard']:check('Runtime '+row['path'],pin(row['path'])=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']} and Path(row['path']).stat().st_mode&0o777==row['permissions'])
for k,row in i['sources'].items():check('Source '+k,pin(row['path'])==row['binding'] and Path(row['path']).stat().st_mode&0o777==row['permissions'])
for row in i['saved_stage_evidence']:check('Saved original stage '+row['path'],pin(row['path'])==row['binding'])
check('Original saved report',pin(root/'reference/FAILED_LEAN_VERIFICATION.json')==i['saved_report_binding'])
for key in ['latest_audit_failure_report','previous_direct_audit_report','genuine_audit_source_review','projection_failure_report']:
 row=i[key];check('Current evidence '+key,pin(row['path'])==row['binding'])
reused=i['reused_compiled_object'];check('Unchanged saved object',pin(reused['path'])==reused['binding'] and reused['binding']['sha256']==spec['unaccepted_object_sha256'] and Path(reused['path']).stat().st_mode&0o777==420)
e=i['diagnostic_audit'];check('Effective audit',pin(e['path'])==e['binding'] and Path(e['path']).stat().st_mode&0o777==e['permissions'])
check('Marker plan binding',pin(root/'MARKER_PLAN.json')==i['marker_plan_binding'])
check('Diagnostic runtime binding',pin(root/'DIAGNOSTIC_TACTIC_RUNTIME.json')==i['diagnostic_tactic_runtime']['binding'])
stripped=Path(e['path']).read_bytes()
for ins in reversed(m['insertions']):
 at=ins['effective_utf8_byte_offset'];added=ins['text'].encode();check('Marker inverse '+ins['kind'],stripped[at:at+len(added)]==added);stripped=stripped[:at]+stripped[at+len(added):]
check('Exact canonical audit recovery',stripped==Path(i['sources']['audit']['path']).read_bytes())
check('Marker count and uniqueness',len(m['markers'])==135 and len({x['label'] for x in m['markers']})==135)
check('Only safe marker paths',all(re.fullmatch(r'[0-9]{3}_[A-Z0-9_]+',x['label']) and x['file']=='projection180_markers/'+x['label']+'.txt' for x in m['markers']))
check('IO helper has no goal mutation',m['helper_goal_mutation_calls']==[] and m['helper']=='\nnamespace CapProjectionDiagnostic180\nopen Lean Elab Tactic\nelab "cap_projection180_mark " label:str : tactic => do\n  IO.FS.writeFile ("projection180_markers/" ++ label.getString ++ ".txt")\n    (label.getString ++ "\\n")\nend CapProjectionDiagnostic180\n\n')
check('Exact diagnostic imports',d['explicit_diagnostic_imports']==['Lean.Elab.Tactic.Basic','Lean.Elab.ElabRules'])
check('No new runtime objects',d['additional_count']==0 and d['additional_runtime_objects']==[] and len(d['existing_exact_runtime_entries'])==420)
rt={x['path']:{k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']} for x in i['runtime_and_standard']}
for row in d['existing_exact_runtime_entries']:check('Existing diagnostic import '+row['module'],rt[row['path']]==row['binding'])
for row in read('SYNTAX_REFERENCE_BINDINGS.json')['files']:check('Local Lean syntax reference '+row['file'],pin(row['source_path'])=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']}==pin(root/row['file']))
check('Frozen disabled',a['native_enabled'] is False and a['root_review_complete'] is False and rest['native_authority'] is False)
check('Same Root468 fence2',a['agent']==468 and a['fence']==2 and a['task']['taskId']=='p196-f86-normal-sixteen-complementary-entry-native')
check('Diagnostic only',a['diagnostic_only'] is True and a['component_acceptance_allowed'] is False)
check('One process only',a['new_processes_allowed']==1 and a['source_compile_processes_allowed']==0 and a['official_replay_processes_allowed']==0)
check('Exact limits',a['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':2})
check('Complete history',h['prior_consumed_seconds']=='309.776730902' and h['cost_reset'] is False and sum((Decimal(h[k]) for k in ['original_failed_compile_seconds','compiled_replayed_then_first_audit_timeout_seconds','direct_audit_timeout_seconds','marker_timeout_seconds','projection_audit_timeout_seconds']),Decimal(0))==Decimal(h['prior_consumed_seconds']))
check('Separate parent unchanged',h['parent_high_boundary_seconds_separate']=='155.096689046')
check('No prior activation',not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists() and not (root/'source/projection180_markers').exists())
check('CPU2 available',2 in os.sched_getaffinity(0))
report={'schema':1,'status':'PASS_ROOT_CURRENT_CONTROL_REVIEW','approved_preparation_commit':spec['packet']['candidate']['commit'],'approved_preparation_readback':spec['packet']['readback']['commit'],'checks':checks,'objects':70,'runtime_entries':1476,'canonical_sources':2,'effective_audits':1,'file_markers':135,'diagnostic_only':True,'component_acceptance':False,'native_runs':0,'prior_component_seconds':'309.776730902','separate_parent_seconds':'155.096689046','P196':'UNDECIDED'}
(out/'ROOT_CURRENT_CONTROL_REVIEW.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'native_runs':0}))
