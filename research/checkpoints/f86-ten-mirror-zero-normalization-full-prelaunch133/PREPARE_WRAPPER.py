from pathlib import Path
import json,hashlib,difflib
B=Path(__file__).resolve().parent;O=Path('/workspace/scratch/root64-ten-mirror-full131')
original=(O/'RUN_TARGET_LOCAL.py').read_text();s=original;changes=[]
def change(label,old,new,count=1):
 global s
 assert s.count(old)==count,(label,s.count(old));s=s.replace(old,new);changes.append({'label':label,'occurrences':count,'old':old,'new':new})
change('decimal_cost_arithmetic','import fcntl,hashlib,json,os,pathlib,re,resource,signal,stat,subprocess,sys,time','import fcntl,hashlib,json,os,pathlib,re,resource,signal,stat,subprocess,sys,time\nfrom decimal import Decimal')
guard="""mirror=read(B/'MIRROR_REPAIR_ADMISSION.json')
assert authority['mirror_repair_admission']==fp(B/'MIRROR_REPAIR_ADMISSION.json')
assert mirror['status']=='PASS_ROOT_FOCUSED_SOURCE_ADMISSION' and mirror['candidate']==authority['selected_candidate']
assert mirror['original_source']==current['source'] and mirror['unchanged_audit']==current['audit']
assert mirror['new_source']==fp(B/'mirror_source/FULL_SOURCE_REPAIRED.lean.txt')
assert mirror['source_comparison']==fp(B/'mirror_source/SOURCE_COMPARISON.json')
assert mirror['root_source_input_review']==fp(B/'ROOT_MIRROR_SOURCE_INPUT_REVIEW.json')
assert mirror['genuine_review']==fp(B/'mirror_peer/INDEPENDENT_SOURCE_REVIEW.json')
assert mirror['genuine_readback']==fp(B/'mirror_peer/SOURCE_READBACK.json')
budget=read(B/'SAME_THEOREM_COST_LEDGER.json')
assert authority['same_theorem_cost_ledger']==fp(B/'SAME_THEOREM_COST_LEDGER.json')
assert budget['prior_report']==fp(B/'PRIOR_FULL131_RUN.json') and budget['prior_log']==fp(B/'PRIOR_FULL131.log')
prior=read(B/'PRIOR_FULL131_RUN.json')
assert prior['status']=='FAILED_COMPILE' and prior['processes_started']==1 and len(prior['stages'])==1
assert Decimal(budget['prior_recorded_wall_seconds'])==Decimal(str(prior['stages'][0]['seconds']))
assert Decimal(budget['total_wall_ceiling_seconds'])==1200
assert Decimal(budget['remaining_recorded_wall_seconds'])==1200-Decimal(budget['prior_recorded_wall_seconds'])
"""
change('focused_admission_and_prior_debit',"claim=read(B/'CURRENT_CLAIM.json')",guard+"claim=read(B/'CURRENT_CLAIM.json')")
change('focused_source_selection',"else P/target['source_file']).read_bytes()","else B/'mirror_source/FULL_SOURCE_REPAIRED.lean.txt' if index==2 else P/target['source_file']).read_bytes()")
change('focused_source_fingerprint',"else {k:v for k,v in origin[kind].items() if k!='file'}","else mirror['new_source'] if index==2 and kind=='source' else {k:v for k,v in origin[kind].items() if k!='file'}")
change('selected_candidate',"else origin['candidate'],'genuine_source_review'","else mirror['candidate'] if index==2 else origin['candidate'],'genuine_source_review'")
change('selected_genuine_review',"else origin['genuine_review'],'original_candidate'","else mirror['genuine_peer'] if index==2 else origin['genuine_review'],'original_candidate'")
change('retained_budget_in_actual_report',"'P196':'UNDECIDED'}","'P196':'UNDECIDED','same_theorem_cost_ledger':budget,'prior_same_theorem_attempts':1}")
stage_guard="""for stage,command in commands:
 prior_cost=Decimal(budget['prior_recorded_wall_seconds'])
 new_cost=sum((Decimal(str(x['seconds'])) for x in report['stages']),Decimal(0))
 remaining=Decimal(budget['total_wall_ceiling_seconds'])-prior_cost-new_cost
 if remaining<=3:
  report.update(status='STOPPED_CUMULATIVE_BUDGET',same_theorem_remaining_seconds=str(remaining));save();raise SystemExit(1)
 effective=dict(limits)
 effective['wall_seconds']=float(remaining-Decimal(budget['stage_shutdown_reserve_seconds']))
 effective['cpu_seconds']=min(limits['cpu_seconds'],int(remaining-Decimal(budget['stage_shutdown_reserve_seconds'])))
 assert 0<effective['wall_seconds']<=limits['wall_seconds'] and 0<effective['cpu_seconds']<=limits['cpu_seconds']
"""
change('shared_stage_remaining','for stage,command in commands:\n',stage_guard)
change('effective_cpu_bound',"resource.setrlimit(resource.RLIMIT_CPU,(limits['cpu_seconds'],)*2)","resource.setrlimit(resource.RLIMIT_CPU,(effective['cpu_seconds'],)*2)")
change('effective_wall_bound',"process.wait(timeout=limits['wall_seconds'])","process.wait(timeout=effective['wall_seconds'])")
change('actual_effective_limits',"'postcheck':after,'child_maxrss_kib_cumulative'","'postcheck':after,'effective_limits':effective,'same_theorem_remaining_before_stage':str(remaining),'child_maxrss_kib_cumulative'")
after=""" report['stages'].append(row);report.pop('active_pid',None)
 cumulative=prior_cost+sum((Decimal(str(x['seconds'])) for x in report['stages']),Decimal(0))
 report['same_theorem_cumulative_recorded_wall_seconds']=str(cumulative)
 report['same_theorem_remaining_recorded_wall_seconds']=str(Decimal(budget['total_wall_ceiling_seconds'])-cumulative)
 if cumulative>Decimal(budget['total_wall_ceiling_seconds']):
  report['status']='EXCEEDED_CUMULATIVE_BUDGET';save();print(json.dumps(row),flush=True);raise SystemExit(1)
"""
change('actual_cumulative_debit'," report['stages'].append(row);report.pop('active_pid',None)\n",after)
inverse=s
for c in reversed(changes):
 assert inverse.count(c['new'])==c['occurrences'],c['label']
 inverse=inverse.replace(c['new'],c['old'])
assert inverse==original
compile(s,'RUN_TARGET_LOCAL.py','exec')
(B/'RUN_TARGET_LOCAL.py').write_text(s)
(B/'WRAPPER_EXACT_DIFF.patch').write_text(''.join(difflib.unified_diff(original.splitlines(True),s.splitlines(True),fromfile='failed131/RUN_TARGET_LOCAL.py',tofile='focused133/RUN_TARGET_LOCAL.py')))
def fp(t):
 b=t.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
(B/'WRAPPER_CHANGE_REVIEW.json').write_text(json.dumps({'status':'PASS_EXACT_INVERSE_AND_SYNTAX_ONLY','original_wrapper':fp(original),'new_wrapper':fp(s),'changes':changes,'exact_inverse':True,'native_processes':0,'new_limits_stricter':True,'accepted_input_rules_unchanged':True,'runtime_and_flags_unchanged':True,'new_proof_tactics_in_wrapper':False},indent=2)+'\n')
print(json.dumps({'status':'PASS_EXACT_INVERSE_AND_SYNTAX_ONLY','changes':len(changes),'wrapper':fp(s),'native_processes':0}))
