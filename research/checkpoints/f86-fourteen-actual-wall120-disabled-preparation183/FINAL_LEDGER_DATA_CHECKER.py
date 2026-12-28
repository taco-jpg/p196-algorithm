import hashlib,json,pathlib
from decimal import Decimal
root=pathlib.Path(__file__).resolve().parent
checks=[]
def ck(name,ok):
 checks.append({'name':name,'pass':bool(ok)})
 if not ok:raise AssertionError(name)
def obj(name):return json.loads((root/name).read_text())
def pin(p):
 b=p.read_bytes()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
previous=obj('history/PRE_SHARED_LEDGER_CURRENT_CONTROL_DATA_REPORT.json')
expected_previous={"bytes":4938,"sha256":"5d84c0379b8b84c2b63bd8314966fb3b90f443fc85cc5cde9b669ab824a1c01b","git_blob_sha1":"0d8eb9401fec98300f4f8b597b7d42128f1b065d","mode":"100644"}
ck('saved49-current-controls-whole-pin',pin(root/'history/PRE_SHARED_LEDGER_CURRENT_CONTROL_DATA_REPORT.json')==expected_previous)
ck('saved49-pass-no-replay',previous['passed']==49 and previous['failed']==0 and previous['native_runs']==0 and previous['old_author_suite_runs']==0)
ck('unchanged-runner-after-physical-review',pin(root/'verify_three_stages.py')==previous['runner'])
ck('unchanged126-1476-source-map',pin(root/'INPUT_BINDINGS.json')==previous['input_map'])
ck('same1604-whole-physical-report',pin(root/'CURRENT_PHYSICAL_BINDINGS.json')==previous['physical_report'] and previous['physical_bindings']==1604)
h=obj('PRIOR_ATTEMPT_HISTORY.json');auth=obj('PRELAUNCH_AUTHORITY.json');scope=obj('PREPARATION_SCOPE.json');contract=obj('ACTIVATION_CONTRACT.json');pub=obj('PRELAUNCH_PUBLICATION.json')
ck('one-additional-shared-event',len(h['additional_column_events'])==1 and h['pending_shared_column_event'] is None)
e=h['additional_column_events'][0];r=obj(e['report_file']);stage=r['stages'][0]
ck('closed68369-whole-report',pin(root/e['report_file'])==e['report_binding'])
ck('Root-enabled-pair-exact',r['prelaunch_publication']['commit']==e['enabled']=='d68005f7044473808a9cf6a009db051526dea3b3' and r['prelaunch_publication']['readback']==e['enabled_readback']=='4fb5837526eea6a5e584091abdc46896ab9bd3b0')
ck('unchanged-generalized-source',r['source_commit']==e['source_commit']=='a614020f259c6de2f2fc9740f4ddca77d26cf3ef' and r['source_readback']==e['source_readback']=='d1d4b8a4f2b54e2b3a5bcfb6c020091b8c0c6f8a')
ck('one-closed-native-compile',r['status']=='FAILED' and r['native_processes_started']==1 and len(r['stages'])==1 and stage['stage']=='compile' and stage['module']=='ThreeTwelveCarryBalanceReturn')
ck('actual-timeout-no-object',stage['returncode']==-9 and stage['timed_out'] is True and stage['object'] is None and r['generated_objects']=={} and r['components']=={})
ck('actual-empty-log-no-query',stage['query_reports']==[] and (root/'reference/ThreeTwelve/01_compile.log').read_bytes()==b'' and pin(root/'reference/ThreeTwelve/01_compile.log')==stage['log_binding'])
ck('actual-resource-record-whole',pin(root/'reference/ThreeTwelve/01_compile.resource.json')==stage['resource_binding'])
ck('actual-resource-limits',stage['resources']=={'affinity':[3],'cpu':[60,60],'file_bytes':[67108864,67108864],'memory':[8589934592,8589934592],'stack':[67108864,67108864]})
ck('one-foundation-input-no-replays',stage['input_postcheck']=={'input_objects':1,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True} and r['accepted_parent_stages_rerun']==0)
ck('actual68369-launch',obj('reference/ThreeTwelve/EXEC_LAUNCH_RECEIPT.json')['session_id']==68369)
ck('actual-closed-terminal',pin(root/e['terminal_file'])==e['terminal_binding'] and obj(e['terminal_file'])['exit_code']==1)
ck('all119071-charge-retained',r['current_charge_seconds']==e['current_charge_seconds']=='119.071192418' and stage['seconds']==r['current_charge_seconds'])
ck('stage-charge-exact-integer-clock',Decimal(stage['phase_timestamps']['stage_end']['monotonic_ns']-stage['phase_timestamps']['stage_begin']['monotonic_ns'])/Decimal(1000000000)==Decimal(stage['seconds']))
ck('shared-prior-after85318',r['prior_consumed_seconds']==e['prior_consumed_seconds']==h['closed_wall60_attempt']['new_column_seconds']=='1509.3516461689926')
ck('full-current-column-sum',Decimal(r['prior_consumed_seconds'])+Decimal(r['current_charge_seconds'])==Decimal(h['prior_consumed_seconds']) and h['prior_consumed_seconds']==r['all_column50_seconds']==e['all_column50_seconds']=='1628.4228385869926')
ck('same-fourteen-chain-debit-separate',h['same_fourteen_chain_prior_seconds']=='224.412920175')
ck('phaseB-debit-separate',h['separate_phase_b_seconds']==auth['separate_phase_b_seconds']=='191.541972642')
ck('no153-or-cost-reset',h['original153_history_included'] is False and h['cost_reset'] is False and h['lower_history_included'] is False)
ck('authority-current-debit',auth['prior_consumed_seconds']==h['prior_consumed_seconds'] and auth['historical_preparation_prior_seconds']=='1434.1115850089926')
ck('authority-still-disabled',auth['native_enabled'] is False and auth['root_review_complete'] is False and auth['new_processes_allowed']==0 and auth['fence']==6)
ck('wall120-CPU60-still-exact',auth['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':120,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3})
ck('scope-current-ledger-exact',scope['history']==h and scope['pending_shared_ThreeTwelve_ledger'] is False and scope['closed_ThreeTwelve_ledger_bound'] is True)
ck('contract-current-ledger-exact',contract['required_prior_consumed_seconds']==h['prior_consumed_seconds'] and contract['shared_column_ledger_pending'] is False and contract['later_ledger_change_requires_fresh_binding'] is True)
ck('external-disabled-template-current-pins',pub['authority']==pin(root/'PRELAUNCH_AUTHORITY.json') and pub['history']==pin(root/'PRIOR_ATTEMPT_HISTORY.json') and pub['commit'] is None and pub['readback'] is None)
ck('new-source-and-audit-still-unexecuted',not (root/'LEAN_VERIFICATION.json').exists() and not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'objects/SeventeenOneU26OneFourteenMatchedReturn.olean').exists())
result={'schema':1,'status':'PASS_DISABLED_CURRENT_WALL120_PREPARATION','checks':previous['checks']+checks,'passed':49+len(checks),'failed':0,'reused_unchanged_control_checks':49,'new_ledger_checks':len(checks),'physical_bindings':1604,'physical_report':previous['physical_report'],'runner':previous['runner'],'input_map':previous['input_map'],'history':pin(root/'PRIOR_ATTEMPT_HISTORY.json'),'authority':pin(root/'PRELAUNCH_AUTHORITY.json'),'closed_shared_event':e['report_binding'],'source_or_audit_modified':False,'native_runs':0,'old_author_suite_runs':0,'current_column_seconds':h['prior_consumed_seconds'],'separate_phase_b_seconds':h['separate_phase_b_seconds'],'current_root_review_pending':True}
(root/'CURRENT_CONTROL_DATA_REPORT.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['status','passed','failed','reused_unchanged_control_checks','new_ledger_checks','physical_bindings','native_runs']}))
