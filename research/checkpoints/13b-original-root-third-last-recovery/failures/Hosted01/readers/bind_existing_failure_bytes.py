import json,hashlib,sys
from pathlib import Path
s=json.loads(sys.stdin.read());b=Path('/tmp/p196_publication_original_root_third_last_failed01');o=b/'original';sha=lambda v:hashlib.sha256(v).hexdigest()
def save(n,v):
 p=b/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n');return sha(p.read_bytes())
assert (b/'EXTRACTION_COMPLETE.json').exists() and not (b/'ACTUAL_BYTE_INTAKE.json').exists()
save('BINDING_EXPECTED.json',s)
rraw=(o/'verification.json').read_bytes();lraw=(o/'verification.log').read_bytes();wraw=(o/'wrapper_receipt.json').read_bytes()
r=json.loads(rraw);w=json.loads(wraw);ic=json.loads((o/'input_check.json').read_bytes());inp=json.loads((o/'inputs.json').read_bytes());ex=json.loads((b/'EXTRACTION_COMPLETE.json').read_bytes())
assert sha(rraw)==s['wrapper']['official_report_sha256'] and sha(lraw)==s['wrapper']['log_sha256'] and w==s['wrapper'] and sha(wraw)==s['wrapper_sha256']
assert sha((o/'inputs.json').read_bytes())==s['inputs_sha256'] and sha((o/'CANDIDATE_MANIFEST.json').read_bytes())==s['manifest_sha256']
assert r['source_commit']==s['head']==ic['head'] and ic['module_count']==76
assert r['status']=='failed' and r['phases']['rules']['status']=='passed' and r['phases']['build']['status']=='failed'
assert 'kernel_replay' not in r['phases'] and 'axioms' not in r['phases'] and 'endpoint_audits' not in r
assert r['requested_build_modules']==[s['module']] and r['requested_audit_projects']==['OriginalRootThirdLast']
assert r['verification_script_sha256']==s['policy_pins']['tools/verify.py'] and r['verification_support_sha256']['lean_source.py']==s['policy_pins']['tools/lean_source.py']
assert inp['source_closure']==s['source_closure'] and inp['unchanged_policy_sha256']==ic['policy_sha256']==s['policy_pins']
assert len(w['cpu_affinity'])==1 and w['virtual_memory_limit_bytes']==8589934592 and w['per_process_cpu_limit_seconds']==1200 and w['per_native_process_wall_limit_seconds']==1210 and w['whole_gate_wall_limit_seconds']==19500
assert w['status']=='NOT_ACCEPTED' and w['exit_code']==1 and not w['objects'][s['module']]['object_exists']
assert not (o/('objects/'+s['module'].replace('.','/')+'.olean')).exists()
pins=r['source_modules_sha256'];bindings=[]
assert set(ic['modules'])==set(s['source_closure'])
for module,p in s['source_closure'].items():
 data=(o/'source'/p['path']).read_bytes();rp=pins[module];rh=rp['sha256'] if isinstance(rp,dict) else rp
 assert sha(data)==p['sha256']==ic['modules'][module]['sha256']==rh
 bindings.append({'module':module,'path':p['path'],'sha256':p['sha256'],'bytes':len(data)})
assert len(bindings)==76
bh=save('SOURCE_BINDINGS.json',bindings)
selected={k:v for k,v in r.items() if k!='source_modules_sha256'};selected['selected_source_modules_sha256']={m:pins[m] for m in s['source_closure']}
selected['projection_scope']={'full_original_report_sha256':sha(rraw),'full_original_report_bytes':len(rraw),'global_source_count':len(pins),'selected_source_count':76,'full_report_retained':'original ZIP and original/verification.json','projection_not_full_report':True}
sh=save('SELECTED_ORIGINAL_REPORT.json',selected)
tail=r['phases']['build']['diagnostic_tail'];(b/'DIAGNOSTIC_TAIL.txt').write_text(tail)
rec={'schema':'p196-original-root-third-last-failed-original-intake-v1','status':'PASS_ORIGINAL_FAILURE_BYTES_BOUND_NOT_ACCEPTED','source_commit':s['head'],'source_sha256':s['source_sha256'],'run_id':51726781911,'job_id':159906178591,'artifact_id':17825966682,'file_id':s['file_id'],'archive_name':s['file_name'],'archive_sha256':ex['archive_sha256'],'archive_bytes':ex['archive_bytes'],'member_count':ex['member_count'],'member_inventory_sha256':ex['member_inventory_sha256'],'source_count':76,'source_bindings_sha256':bh,'official_report_sha256':sha(rraw),'official_report_bytes':len(rraw),'global_repository_source_count':len(pins),'selected_report_sha256':sh,'original_log_sha256':sha(lraw),'original_wrapper_sha256':sha(wraw),'input_sha256':s['inputs_sha256'],'input_check_sha256':sha((o/'input_check.json').read_bytes()),'diagnostic_tail_sha256':sha(tail.encode()),'seconds':w['seconds'],'phases':{k:v['status'] for k,v in r['phases'].items()},'target_object_present':False,'official_kernel_replay_reached':False,'official_axiom_audit_reached':False,'failure_locations':[159,211,260,261],'failure_kind':'Four unsolved bounded-prefix membership goals in the new module.','failed_build_prints_include_sorryAx':True,'axiom_scope':'Unaccepted failed-build diagnostics only; no accepted endpoint or object.','artifact_download_count':1,'archive_pass_count':1,'reader_diagnostic_failure':'Initial archive extractor completed all92 members, then its diagnostic summary accessed absent kernel_replay key; existing extracted bytes were reused, original reader/output preserved.','compiler_repetitions':0,'query_runs':0,'historical_native_attempt_label':w['native_attempt_status'],'historical_label_scope':'Pre-execution metadata retained; actual failed hosted invocation is recorded separately.','P196_verdict':'UNRESOLVED'}
ih=save('ACTUAL_BYTE_INTAKE.json',rec)
print(json.dumps({'intake_sha256':ih,'record':rec}))
