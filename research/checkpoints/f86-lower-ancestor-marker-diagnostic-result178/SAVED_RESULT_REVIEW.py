from pathlib import Path
from decimal import Decimal
import json,hashlib
root=Path("/workspace/scratch/uniform-ancestor-filter-marker-diagnostic177")
r=json.loads((root/'LEAN_VERIFICATION.json').read_text());a=json.loads((root/'PRELAUNCH_AUTHORITY.json').read_text());pub=json.loads((root/'PRELAUNCH_PUBLICATION.json').read_text());m=json.loads((root/'MARKER_PLAN.json').read_text())
checks=[]
def ck(name,pass_value):checks.append({'name':name,'pass':bool(pass_value)})
def pin(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
s=r['stages'][0]
ck('closed one-stage timeout',r['status']=='FAILED' and len(r['stages'])==1 and s['returncode']==-9 and s['timed_out'] is True)
ck('one diagnostic native process',r['native_processes_started']==1 and r['diagnostic_only'] is True)
ck('no object or acceptance',r['diagnostic_objects']=={} and s['object'] is None and not(root/'objects/LowerLongExitAncestorFilter.olean').exists() and r['diagnostic_object_acceptance'] is False)
ck('no replay audit downstream',r['replay_executions']==r['audit_executions']==r['downstream_launches']==r['accepted_parent_stages_rerun']==0)
ck('empty whole log',pin(root/s['log'])==s['log_binding'] and s['log_binding']['bytes']==0)
ck('exact resource receipt',pin(root/s['resource_file'])==s['resource_binding'])
ck('CPU0 strict resource bounds',s['resources']=={'affinity':[0],'cpu':[60,60],'file_bytes':[67108864,67108864],'memory':[8589934592,8589934592],'stack':[67108864,67108864]})
ck('all current inputs postchecked',s['input_postcheck']=={'input_objects':65,'standard_objects':1471,'runtime_components':5,'source_files':3,'exact':True,'whole_marker_stripping_inverse':True})
marker=r['last_marker'];mf=root/'source'/m['marker_file']
ck('last complete marker exact',marker['index']==17 and marker['complete_marker'] is True and marker['body']=='017 before four_predecessor_pairs_scalar' and marker['original_line']==170 and mf.read_text()==marker['body'] and pin(mf)==marker['binding'])
ck('next completion absent',r['next_marker']=='after four_predecessor_pairs_scalar')
ck('consumed enabled prelaunch exact',json.loads((root/'ACTIVATION_CONSUMED.json').read_text())['prelaunch']==pub['commit']=='0f3ea9b43cbcba8f42bf2b9f8793a87eda3e38eb')
ck('actual current fence2 authority',a['task']['agentNumber']==468 and a['task']['fence']==2 and a['new_processes_allowed']==1 and a['diagnostic_only'] is True)
t=s['phase_timestamps'];ck('entire child within frozen current lease',a['task']['updatedAt']*1000000<=t['launch_start']['unix_ns']<t['native_interval_end']['unix_ns']<a['task']['expiresAt']*1000000)
ck('native charge actual phase difference',Decimal(s['native_interval_seconds'])==Decimal(t['native_interval_end']['monotonic_ns']-t['launch_start']['monotonic_ns'])/Decimal(1000000000))
ck('stage charge actual phase difference',Decimal(s['seconds'])==Decimal(t['stage_end']['monotonic_ns']-t['stage_begin']['monotonic_ns'])/Decimal(1000000000))
ck('full lower bound additive',Decimal(r['full_history_cost_lower_bound_seconds'])==Decimal('903.08337844199588')+Decimal(r['current_full_wrapper_seconds'])==Decimal('972.92623565099588'))
ck('native history additive',Decimal(r['comparable_native_history_seconds'])==Decimal('624.59803014299588')+Decimal(s['native_interval_seconds'])==Decimal('684.66174066599588'))
ck('earliest overhead remains unknown',r['historical_first_wrapper_overhead']=='UNKNOWN')
ck('cause and hotspot unestablished',r['timeout_cause']=='UNESTABLISHED' and r['proof_hotspot']=='UNESTABLISHED')
effective=(root/'source/LowerLongExitAncestorFilter.lean').read_text()
for entry in reversed(m['markers']):
 assert effective.count(entry['text'])==1
 effective=effective.replace(entry['text'],'',1)
ck('whole canonical source recovered',effective==(root/'reference/LowerLongExitAncestorFilter.lean').read_text())
result={'schema':1,'status':'PASS_SAVED_DIAGNOSTIC_TIMEOUT_REVIEW' if all(x['pass'] for x in checks) else 'FAIL','checks':len(checks),'failed':sum(not x['pass'] for x in checks),'records':checks,'source_or_controller_execution':0,'native_reruns':0,'diagnostic_object_admission':False}
print(json.dumps(result))
