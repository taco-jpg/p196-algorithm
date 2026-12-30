#!/usr/bin/env python3
"""Bounded independent custody inspection only. Never imports or executes candidate code."""
import ast, decimal, hashlib, json, pathlib, re, zipfile
D=pathlib.Path('/workspace/scratch/da84c8fe8002/recovery245/original243')
O=D/'review390'
ZIP=D/'P196_243_Original_Failed_18198271745.zip'
DEC=decimal.Decimal
URL=re.compile(rb'https?:(?://|\\/\\/)[^\s\x22\x27<>]+')
def ident(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def jd(b): return json.loads(b)
def exact_meta(b,p):
    i=ident(b)
    return i['bytes']==p['bytes'] and i['sha256']==p['sha256'] and i['git_blob']==p.get('git_blob_sha1',p.get('git_blob'))
CHECKS=[]
def ck(name,ok,detail):
    CHECKS.append({'name':name,'pass':bool(ok),'detail':detail})
def val(n):
    if isinstance(n,ast.BinOp) and isinstance(n.op,(ast.Add,ast.Mult,ast.Pow)):
        a,b=val(n.left),val(n.right)
        return a+b if isinstance(n.op,ast.Add) else a*b if isinstance(n.op,ast.Mult) else a**b
    if isinstance(n,ast.Dict):return {val(k):val(v) for k,v in zip(n.keys,n.values)}
    if isinstance(n,(ast.List,ast.Tuple,ast.Set)):return [val(x) for x in n.elts]
    return ast.literal_eval(n)
def binds(text,name):
    m=re.search(r'(?m)^theorem\s+'+re.escape(name)+r'\b',text)
    if not m:raise ValueError('Missing declaration '+name)
    i=m.end(); groups=[]
    while True:
        while i<len(text) and text[i].isspace():i+=1
        if text[i]==':':break
        if text[i] not in '({[':raise ValueError('Unexpected binder syntax '+name)
        start=i;stack=[text[i]];i+=1
        while stack:
            c=text[i]
            if c in '({[':stack.append(c)
            elif c in ')}]':
                if '({['[')}]'.index(c)]!=stack.pop():raise ValueError('Unbalanced binder')
            i+=1
        raw=text[start+1:i-1]
        names=raw.split(':',1)[0].strip().split()
        if not names:raise ValueError('No binder name')
        groups.extend(names)
    return groups
zipbytes=ZIP.read_bytes()
zid=ident(zipbytes)
expect_zip={'bytes':1605057,'sha256':'515130deee26d998ea84a869a5c4288e351a58a27d5136e3138c58f7ec976c66','git_blob':'977697740b00796fec08296595d96e2dbd94188c'}
with zipfile.ZipFile(ZIP) as z:
    names=z.namelist()
    original={n:z.read(n) for n in names}
ck('original_zip_exact_identity',zid==expect_zip,zid)
ck('original_21_safe_unique_members',len(names)==21 and len(set(names))==21 and all(not n.startswith('/') and '..' not in pathlib.PurePosixPath(n).parts and '\\' not in n and 'private-download' not in n for n in names),{'member_count':len(names),'private_download_file_read':False})
M=jd((O/'REDACTION_MAP.json').read_bytes())
sanitized={}; spans=0; redaction_ok=True; public_ok=True
for row in M['members']:
    n=row['member']
    if row['kind']=='ORIGINAL_ARTIFACT_MEMBER':raw=original[n]
    else:raw=(D/pathlib.PurePosixPath(n).name).read_bytes()
    pub=(O/row['sanitized_relative_path']).read_bytes()
    sanitized[n]=pub
    cursor=0; out=bytearray(); matches=list(URL.finditer(raw))
    if len(matches)!=len(row['redaction_spans']):redaction_ok=False
    for m,q in zip(matches,row['redaction_spans']):
        out.extend(raw[cursor:m.start()])
        rep=('REDACTED_URL_SHA256_'+hashlib.sha256(m.group()).hexdigest()).encode()
        before=len(out);out.extend(rep)
        redaction_ok &= q=={
            'original_start_byte':m.start(),'original_end_byte':m.end(),
            'original_bytes':len(m.group()),'original_sha256':hashlib.sha256(m.group()).hexdigest(),
            'sanitized_start_byte':before,'sanitized_end_byte':len(out),
            'replacement_ascii':rep.decode()}
        cursor=m.end()
    out.extend(raw[cursor:])
    redaction_ok &= bytes(out)==pub and row['original']==ident(raw) and row['sanitized']==ident(pub) and row['other_bytes_literal'] is True
    public_ok &= URL.search(pub) is None
    if n.endswith('.json'):jd(pub)
    spans+=len(matches)
ck('deterministic_redaction_full_byte_inverse_map',redaction_ok and spans==215 and len(M['members'])==21 and M['changed_member_count']==5 and all(q['kind']=='ORIGINAL_ARTIFACT_MEMBER' for q in M['members']),{'member_count':len(M['members']),'url_spans':spans,'changed_members':M['changed_member_count'],'unredacted_zip_retained_privately':True})
ck('public_payloads_no_remaining_complete_urls_and_json_valid',public_ok and M['private_download_file_read'] is False,{'sanitized_members':len(sanitized),'private_download_file_read':False})
r=jd(original['LEAN_VERIFICATION.json'])
a=jd(original['control/ACTIVATION.json'])
peer=jd(original['control/CURRENT_CONTROL_REVIEW.json'])
closed=jd(original['control/CLOSED_ACCEPTED_OBJECT_MANIFEST.json'])
oldids=jd(original['control/ACCEPTED_OBJECT_IDENTITIES_54.json'])
restored=jd(original['RESTORED_ACCEPTED_OBJECTS.json'])
rt=jd(original['RUNTIME_BINDINGS.json'])
std=jd(original['source/STANDARD_LIBRARY_PINS.json'])
boot=jd(original['control/BOOTSTRAP.json'])
used=jd(original['control/ACTIVATION_CONSUMED.json'])
fail=jd(original['FAILURE.json'])
source=original['source/OneEightLow111FourLowerBaseFourReturn.lean'].decode()
audit=original['source/OneEightLow111FourLowerBaseFourReturnAudit.lean'].decode()
runner=original['control/HOSTED_RUNNER.py'].decode()
workflow=original['control/WORKFLOW.yml'].decode()
tree=ast.parse(runner); constants={}
for node in tree.body:
    if isinstance(node,ast.Assign):
        for t in node.targets:
            if isinstance(t,ast.Name):
                try:constants[t.id]=val(node.value)
                except (ValueError,TypeError,SyntaxError):pass
spec=constants['TARGETS'][0]
module=spec['module']; ns='P196.Research.'+module
srcnames=['same_upper_four_low110_has_finite_matched_exit','same_four_lower_base_four_next_support','same_small_low110_four_six_eleven_complete_lower_return']
audnames=['literal_'+n for n in srcnames]
sp=ident(original['source/'+module+'.lean']);ap=ident(original['source/'+module+'Audit.lean'])
ck('exact_original_source_and_audit_pins',sp=={'bytes':22080,'sha256':'c4d8375781cfafa1872a10f6195f5bc5981530d80c9c0fd98dde90c723f8a99f','git_blob':'5f6a031a428e63b65795115aed5285996ec6aed6'} and ap=={'bytes':34812,'sha256':'b5444f8a1d37f1c14d827e26d417b249cd85e003468f4a97ba29505f57ff6890','git_blob':'f19c1bbc0c19cc8933e93e03f13e608be8b450fa'}, {'source':sp,'audit':ap})
ck('target_config_and_original_peer_bind_actual_source_audit',len(constants['TARGETS'])==1 and spec['source_pin']==[sp['bytes'],sp['sha256']] and spec['audit_pin']==[ap['bytes'],ap['sha256']] and spec['source_git_sha1']==sp['git_blob'] and spec['audit_git_sha1']==ap['git_blob'] and exact_meta(original['source/'+module+'.lean'],peer['source']) and exact_meta(original['source/'+module+'Audit.lean'],peer['full_audit']),{'module':module,'source_review_reused':spec['source_review_blob'],'current_control_review_reused':ident(original['control/CURRENT_CONTROL_REVIEW.json']),'old_suites_rerun':False})
actual_srccommands=re.findall(r'(?m)^#(?:check|print axioms)\s+.+$',source)
actual_audcommands=re.findall(r'(?m)^#(?:check|print axioms)\s+.+$',audit)
srcqueries=sum(([['check',ns+'.'+n],['axioms',ns+'.'+n]] for n in srcnames),[])
audqueries=sum(([['check',ns+'LiteralAudit.'+n],['axioms',ns+'LiteralAudit.'+n]] for n in audnames),[])
ck('source_and_literal_audit_query_order',actual_srccommands==spec['source_commands'] and actual_audcommands==spec['audit_commands'] and spec['source_queries']==srcqueries and spec['audit_queries']==audqueries and len(actual_srccommands)==len(actual_audcommands)==6,{'source_commands':actual_srccommands,'audit_commands':actual_audcommands})
srcbind=[binds(source,n) for n in srcnames]; audbind=[binds(audit,n) for n in audnames]
ck('three_public_and_three_literal_signatures_each_17_binders',[len(x) for x in srcbind]==[17,17,17] and [len(x) for x in audbind]==[17,17,17] and spec['literal_declarations']==3,{'public_names':srcnames,'source_binders':srcbind,'audit_binders':audbind,'audit_native_status':'UNRUN'})
ck('literal_imports_and_audit_module',re.findall(r'(?m)^import\s+(\S+)',source)==spec['source_imports']==['OneEightLow111FourLowerFiniteExit'] and re.findall(r'(?m)^import\s+(\S+)',audit)==spec['audit_imports']==[module],{'source_imports':spec['source_imports'],'audit_imports':spec['audit_imports']})
ck('actual_runner_workflow_and_manifest_bound_to_activation',ident(original['control/HOSTED_RUNNER.py'])['sha256']==a['approved_runner_sha256'] and ident(original['control/WORKFLOW.yml'])['sha256']==a['approved_workflow_sha256'] and a['closed_manifest_pin']==[len(original['control/CLOSED_ACCEPTED_OBJECT_MANIFEST.json']),ident(original['control/CLOSED_ACCEPTED_OBJECT_MANIFEST.json'])['sha256']] and a['current_control_review_pin']==[len(original['control/CURRENT_CONTROL_REVIEW.json']),ident(original['control/CURRENT_CONTROL_REVIEW.json'])['sha256']] and exact_meta(original['control/HOSTED_RUNNER.py'],peer['runner']) and exact_meta(original['control/WORKFLOW.yml'],peer['workflow']),{'runner':ident(original['control/HOSTED_RUNNER.py']),'workflow':ident(original['control/WORKFLOW.yml']),'activation':ident(original['control/ACTIVATION.json'])})
ck('original_consumed_ACT_and_run_head',a['enabled'] is True and used['activation_sha256']==ident(original['control/ACTIVATION.json'])['sha256'] and used['activation_id']==a['activation_id']==r['activation_id'] and used['actual_commit']==r['github']['GITHUB_SHA']=='abbe69225f916b25badbe92d1616c43c7c6d1614' and used['run_id']==r['github']['GITHUB_RUN_ID']=='52648535949' and used['run_attempt']==r['github']['GITHUB_RUN_ATTEMPT']=='1',{'activation_id':a['activation_id'],'run_id':used['run_id'],'job_id':162927776218,'head':used['actual_commit'],'run_attempt':used['run_attempt']})
task=r['task']; actor=a['required_actual_actor']
ck('genuine_original_797_f1_task_and_launch_within_lease',task==a['task'] and task['taskId']==actor['task']==a['approved_task_id']=='p196-root797-four-lower-base-four-return-native243' and task['agentNumber']==actor['agentNumber']==797 and task['owner']==actor['owner']=='bowen' and task['fence']==actor['fence']==1 and task['status']=='active' and task['resultEventId'] is None and all(task['updatedAt']*1000000<=s['launch_unix_ns']<s['process_end_unix_ns']<task['expiresAt']*1000000 for s in r['stages']),{'task':task,'current_execution_owner':797,'no_current_authority_created':True})
limits={'cpu_count':1,'cpu_seconds':600,'wall_seconds':600,'memory_bytes':8589934592,'stack_bytes':67108864,'output_file_bytes':67108864,'tooling_file_bytes':536870912}
leaf=r['stages'][-1]
ck('original_limits_unchanged_and_exact',constants['LIMITS']==a['limits']==r['limits']==limits and all(DEC(str(leaf['effective_limits'][k]))==DEC(v) for k,v in limits.items()) and r['runner_budget_seconds']==a['runner_budget_seconds']==750 and r['finalization_reserve_seconds']==30 and r['job_timeout_minutes']==14,{'limits':limits,'wrapper_seconds':750,'finalization_reserve_seconds':30,'job_minutes':14})
stages=r['stages']
ck('original_2_tooling_successes_and_1_failed_target_only',len(stages)==3 and [(s['role'],s['kind'],s['returncode']) for s in stages]==[('tooling','unpack',0),('tooling','build_checker',0),('leaf','compile',1)] and r['controlled_subprocesses_started']==3 and r['p196_verification_subprocesses_started']==1 and all(s['started'] for s in stages),{'stages':[{k:s[k] for k in ['label','role','kind','status','returncode','stage_elapsed_ns','stage_elapsed_seconds']} for s in stages]})
ck('three_original_resource_records_and_logs_whole_match',all(jd(original['resources/'+s['label']+'.json'])==s and len(original[s['log']['path']])==s['log']['bytes'] and hashlib.sha256(original[s['log']['path']]).hexdigest()==s['log']['sha256'] for s in stages),{'resource_records':3,'logs':3,'no_candidate_invocation':True})
base='/home/runner/work/_temp/p196-four-lower-base-four-return-core-hosted/work/'
expected=[base+'toolchain/bin/lean','-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false','-o',base+'objects/'+module+'.olean',module+'.lean']
ck('exact_original_strict_compile_argv_and_environment',leaf['command']==expected and leaf['cwd']==base+'source' and leaf['environment']['LEAN_PATH']==base+'objects:'+base+'toolchain/lib/lean' and leaf['environment']['LEAN_SYSROOT']==base+'toolchain' and leaf['environment']['LEAN_NUM_THREADS']=='1',{'command':leaf['command'],'cwd':leaf['cwd'],'owner_request_abbreviated_command_not_used':True})
ck('actual_source_failure_not_resource_stop',leaf['status']=='FAILED_ACTUAL_STAGE' and leaf['rejection_reasons']==['actual_nonzero_returncode'] and all(leaf[k] is False for k in ['timed_out','measured_cpu_overrun','measured_wall_overrun','output_limit_exceeded']) and all(x['sent'] is False for x in leaf['cleanup']) and leaf['query_status']=='NOT_EVALUATED',{'status':leaf['status'],'rejection_reasons':leaf['rejection_reasons'],'query_status':leaf['query_status'],'cleanup':leaf['cleanup'],'child_maxrss_kib':leaf['child_maxrss_kib'],'child_user_seconds':leaf['child_user_seconds'],'child_system_seconds':leaf['child_system_seconds']})
log=original[leaf['log']['path']].decode()
errors=re.findall(re.escape(module)+r'\.lean:(\d+):(\d+): error: ([^\n]+)',log)
ck('exact_22_original_source_error_heads',errors==[tuple(x) for x in [["213","4","type mismatch, term"],["214","4","type mismatch, term"],["245","4","type mismatch, term"],["247","4","type mismatch, term"],["257","31","omega could not prove the goal:"],["266","54","omega could not prove the goal:"],["277","33","omega could not prove the goal:"],["283","36","omega could not prove the goal:"],["289","8","omega could not prove the goal:"],["301","35","omega could not prove the goal:"],["308","8","omega could not prove the goal:"],["362","22","unknown identifier 'le_rfl'"],["394","4","type mismatch, term"],["396","4","type mismatch, term"],["408","36","omega could not prove the goal:"],["420","8","omega could not prove the goal:"],["422","8","omega could not prove the goal:"],["426","6","omega could not prove the goal:"],["428","6","omega could not prove the goal:"],["430","6","omega could not prove the goal:"],["434","8","omega could not prove the goal:"],["436","8","omega could not prove the goal:"]]],{'errors':[{'line':int(l),'column':int(c),'message':t} for l,c,t in errors],'log':ident(original[leaf['log']['path']]),'type_mismatch_count':sum(t=='type mismatch, term' for _,_,t in errors),'omega_failure_count':sum(t=='omega could not prove the goal:' for _,_,t in errors),'unknown_identifier_count':sum(t=="unknown identifier 'le_rfl'" for _,_,t in errors)})
reports=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log,re.S)
axioms=[(n,[x.strip() for x in body.split(',')]) for n,body in reports]
ck('three_unaccepted_report_names_and_sorryAx_preserved',[n for n,_ in axioms]==[ns+'.'+n for n in srcnames] and all(ax==['propext','sorryAx','Classical.choice','Quot.sound'] for _,ax in axioms) and set(constants['ALLOWED_AXIOMS'])=={'Classical.choice','Quot.sound','propext'},{'reports':axioms,'allowed_axioms':constants['ALLOWED_AXIOMS'],'sorryAx_rejected':True,'not_a_successful_query_gate':True})
ck('failure_receipt_and_final_zero_admission',fail==r['failure'] and r['status']=='FAILED_PARTIAL_0_ADMITTED' and not r['accepted_modules'] and not r['component_verified_prefix'] and r['canonical_pool_admission'] is False and len(r['modules'])==1 and r['modules'][0]['accepted'] is False and r['modules'][0]['status']=='FAILED_PARTIAL_COMPONENT_NOT_ACCEPTED',{'status':r['status'],'failure':{k:fail[k] for k in ['status','error','error_type']},'admission':False})
ck('no_replay_audit_or_target_object_custody',not r['generated_objects_preserved'] and not any(s['kind'] in ['replay','audit'] for s in stages) and not any(n.endswith(('.olean','.ilean')) for n in names),{'replay_calls':0,'audit_calls':0,'target_object_members':0,'generated_objects_preserved':r['generated_objects_preserved'],'scope':'Original evidence records no target product; no independent host scan or reconstruction.'})
ck('zero_accepted_provider_native_and_mathematical_credit',all(r[k]==0 for k in ['accepted_provider_replays_started','accepted_provider_stage_reruns_started','accepted_source_recompilations_started','provider_reconstruction_attempts','provider_mathematical_credit']) and r['provider_verification_is_repeated'] is False and all(x['provider_compile_or_replay'] is False for x in restored),{'provider_native':0,'provider_reconstruction':0,'new_mathematical_credit':0})
by_module={o['module']:o for o in closed['objects']}; historic={o['module']:o for o in oldids['objects']}
provider_ok=len(by_module)==len(restored)==38 and len(historic)==54 and r['restored_accepted_objects']==restored and not closed['unresolved']
for x in restored:
    c=by_module[x['module']];e=c['expected_object'];h=historic[x['module']]
    provider_ok &= all(x[k]==e[k]==h[k] for k in ['bytes','sha256','git_blob_sha1','permissions'])
    provider_ok &= x['admission']==c['admission'] and x['encoding']==c['encoding'] and x['parts']==c['parts'] and x['object_path']==base+'objects/'+x['module'].replace('.','/')+'.olean'
ck('exact_38_selected_restored_provider_records_vs_54_history',provider_ok,{'selected_restored':38,'historical_identity_rows':54,'decoded_bytes_in_original_receipt':sum(x['bytes'] for x in restored),'transport_parts':sum(len(x['parts']) for x in restored),'unselected_16_not_promoted':True,'provider_payloads_not_refetched':True})
ck('provider_closure_and_target_imports_bound',set(closed['accepted_imports'])==set(by_module) and all(d=='Std' or d in by_module for ds in closed['accepted_imports'].values() for d in ds) and all(d in by_module for d in spec['source_imports']) and closed['target_order']==a['target_order']==r['target_order']==[module] and a['maximum_new_targets']==1 and a['physical_custody_sha256']==ident(original['control/ACCEPTED_OBJECT_IDENTITIES_54.json'])['sha256'] and a['standard_pins_sha256']==ident(original['source/STANDARD_LIBRARY_PINS.json'])['sha256'],{'provider_nodes':len(by_module),'direct_import':spec['source_imports'],'old_acceptance_reused_not_reproved':True})
rtdict={x['path']:x for x in rt['records']}
standard_ok=len(std['files'])==1471 and len(rtdict)==1476 and r['runtime_inputs']==1476 and ident(original['source/STANDARD_LIBRARY_PINS.json'])['git_blob']=='126f9d68aa9f8272cb7c16646e0fdd74ff7ca6e6'
for x in std['files']:
    standard_ok &= rtdict.get(base+'toolchain/'+x['path'])==dict(x,path=base+'toolchain/'+x['path'])
ck('all_1471_standard_runtime_record_joins',standard_ok,{'standard_records':1471,'runtime_records':1476,'standard_pin':ident(original['source/STANDARD_LIBRARY_PINS.json']),'physical_runtime_not_reread':True})
extras={
'toolchain/bin/lean':(8880,'92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023',493),
'checker/.lake/build/bin/lean4checker':(154840392,'4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9',493),
'toolchain/lib/lean/libleanshared.so':(153918616,'2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d',420),
'toolchain/lib/lean/libleanshared_1.so':(6120,'44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098',420),
'toolchain/lib/lean/libInit_shared.so':(6120,'44bc5837306f8e24a5db0db56d56ca3114415bd65e3b107426d3c93e21d20098',420)}
extra_ok=all(rtdict.get(base+p)=={'path':base+p,'bytes':b,'sha256':h,'permissions':m} for p,(b,h,m) in extras.items())
ck('five_original_native_runtime_bodies_and_official_checker_setup',extra_ok and rt['checker_source_commit']==constants['CHECKER_REF']=='e11f65c651edd58d68ba260015d2bfde5102cd7f' and rt['toolchain']=='leanprover/lean4:v4.19.0' and rt['checker_build_status']=='PASS_OFFICIAL_SOURCE_BUILD' and stages[1]['command']==[base+'toolchain/bin/lake','build','Lean4Checker','lean4checker'] and r['checker_object']=={k:rtdict[base+'checker/.lake/build/bin/lean4checker'][k] for k in ['bytes','sha256','permissions']}, {'runtime_extra_records':extras,'original_checker_setup_elapsed_seconds':stages[1]['stage_elapsed_seconds'],'no_setup_reexecution':True})
expected_protected={}
for x in restored:expected_protected[x['object_path']]={k:x[k] for k in ['bytes','sha256','permissions']}
for rel,(b,h,p) in extras.items():expected_protected[base+rel]={'bytes':b,'sha256':h,'permissions':p}
for name,pin in [(module+'.lean',sp),(module+'Audit.lean',ap)]:expected_protected[base+'source/'+name]={'bytes':pin['bytes'],'sha256':pin['sha256'],'permissions':292}
ck('actual_leaf_before_after_full45_pinned_context',len(expected_protected)==45 and leaf['protected_before']==leaf['protected_after']==expected_protected and leaf['protected_unchanged'] is True and r['runtime_inputs_unchanged'] is True and r['final_input_integrity_errors']==[],{'protected_records':len(expected_protected),'provider_records':38,'source_audit_records':2,'native_runtime_records':5,'integrity_errors':r['final_input_integrity_errors']})
charge_ns=r['current_runner_charge_ns'];whole=DEC(r['current_runner_charge_seconds'])
ck('unique_original_whole_charge_exact_and_leaf_included',charge_ns==57837202669 and whole==DEC(charge_ns)/DEC(10**9)==DEC('57.837202669') and leaf['stage_elapsed_ns']==15886787065 and DEC(leaf['stage_elapsed_seconds'])==DEC('15.886787065') and sum(s['stage_elapsed_ns'] for s in stages)<charge_ns and 'self.start_ns = bootstrap["started_monotonic_ns"]' in runner and 'self.report["current_runner_charge_ns"] = time.monotonic_ns() - self.start_ns' in runner and boot['started_monotonic_ns']<stages[0]['launch_monotonic_ns']<leaf['process_end_monotonic_ns']<boot['started_monotonic_ns']+charge_ns and boot['started_unix_ns']<r['runner_started_unix_ns']<stages[0]['launch_unix_ns'],{'whole_charge_ns':charge_ns,'whole_charge_seconds':str(whole),'leaf_seconds_included':leaf['stage_elapsed_seconds'],'tooling_seconds_included':[stages[0]['stage_elapsed_seconds'],stages[1]['stage_elapsed_seconds']],'charge_scope':r['charge_scope'],'dedup_key':{'run_id':52648535949,'attempt':1,'artifact_id':18198271745,'head':used['actual_commit']}})
prior=DEC(a['prior_accounting']['all_column50_known_lower_bound_seconds'])
ck('original_receipt_historical_ledger_fold_preserved',r['prior_accounting']==a['prior_accounting'] and prior==DEC('10649.7066883799926') and DEC(r['all_column50_known_lower_bound_seconds'])==prior+whole==DEC('10707.5438910489926'),{'receipt_prior_lower_bound':str(prior),'receipt_after_lower_bound':r['all_column50_known_lower_bound_seconds'],'status':'HISTORICAL_RECEIPT_SNAPSHOT_NOT_CURRENT_OWNER_LEDGER'})
ck('old70705_unknown_and_exact_total_null_preserved',r['old70705_status']==a['prior_accounting']['old70705_status']=='INTERRUPTED_UNKNOWN' and r['unknown_historical_remainder']==a['prior_accounting']['unknown_historical_remainder']=='UNQUANTIFIED' and r['all_column50_seconds'] is None and a['prior_accounting']['all_column50_seconds'] is None and r['prior_consumed_seconds'] is None,{'old70705':'INTERRUPTED_UNKNOWN','unknown_remainder':'UNQUANTIFIED','exact_global_total':None})
pending=a['prior_accounting']['current_other_in_flight_runs']
ck('original_pending244_snapshot_and_unique243_handoff_separate',len(pending)==1 and pending[0]['run_id']==52645162643 and pending[0]['job_id']==162916464604 and pending[0]['status']=='FAILED_FULL_ORIGINAL_COST_PENDING' and pending[0]['whole_cost_seconds'] is None and pending[0]['leaf_seconds']=='4.718312296',{'original_pending_other_run':pending,'unique_current243_charge_seconds':str(whole),'separate244_whole_charge_previously_closed_seconds':'35.147068669','receipt_prior_ledger_immutable':True,'current_owner_ledger_not_mutated_or_inferred':True,'owner797_deduplication_required':True})
acq=jd((O/'ROOT_ACQUISITION_OBSERVATION.json').read_bytes())
ctx=jd((O/'ROOT_REQUEST_19893.json').read_bytes())
coord=jd((O/'COORDINATION_REDACTION_MAP.json').read_bytes())
obs=jd(acq['original_tool_response']['output'])
mat=jd(acq['new_materialization']['actual']['output'])
event=ctx['events'][0]; request=event['payload']['text']
ck('separate_original_acquisition_observation_and_coordination_not_lost_files',len(ctx['events'])==1 and event['seq']==19893 and event['sender']['number']==797 and all(s in request for s in ['18198271745','52648535949','162927776218','abbe69225f916b25badbe92d1616c43c7c6d1614','DATA-only','832/390']) and acq['original_tool_response']['exit_code']==0 and obs['artifact_id']==18198271745 and obs['bytes']==zid['bytes'] and obs['sha256']==zid['sha256'] and obs['download_count']==1 and obs['native_calls']==0 and acq['new_GitHub_acquisitions']==0 and acq['original_library_create_receipt']['library_file_id']==acq['new_materialization']['library_file_id']=='libfile_0afecac1c30881918820dd20ae31cce4' and mat['bytes']==zid['bytes'] and mat['sha256']==zid['sha256'] and acq['original_ACQUISITION_file_body']==acq['original_REQUEST_CONTEXT_file_body']=='UNRECOVERED' and ident((O/'ROOT_ACQUISITION_OBSERVATION.json').read_bytes())['git_blob']=='1281a577563eeedef92c3099cc80dbe2f5426c12' and ident((O/'ROOT_REQUEST_19893.json').read_bytes())['git_blob']=='53faa36f4bea2347af2224ce246e831e8f3e5f85' and len(coord['records'])==2 and coord['records'][1]['original']['git_blob']=='cee5de5f301723ca0574e85572b6f984c16599dd' and len(coord['records'][1]['redaction_spans'])==2,{'original_observation':'1281a577563eeedef92c3099cc80dbe2f5426c12','original_request':'cee5de5f301723ca0574e85572b6f984c16599dd','sanitized_request':'53faa36f4bea2347af2224ce246e831e8f3e5f85','original_root_DATA_seconds':obs['data_download_seconds'],'reviewer_GitHub_downloads':0,'new_Library_materialization_is_not_new_GitHub_acquisition':True,'old_ACQUISITION_and_REQUEST_CONTEXT_full_file_bodies':'UNRECOVERED','all21_actual_artifact_members_held':True})
ck('original_zip_unchanged_after_all_read_only_checks',ident(ZIP.read_bytes())==zid,{'original_zip':zid,'native_calls':0,'PREPARE_calls':0,'provider_calls':0,'repair_reviews_repeated':0})
report={'schema':'p196-agent390-original243-failure-DATA-comparisons-v1','scope':'Independent original artifact custody and accounting; no candidate execution or new source/proof review.','checks':CHECKS,'passed':sum(c['pass'] for c in CHECKS),'total':len(CHECKS),'all_pass':all(c['pass'] for c in CHECKS),'native_calls':0,'PREPARE_calls':0,'downloads_by_reviewer':0}
raw=(json.dumps(report,ensure_ascii=False,indent=2)+'\n').encode()
(O/'COMPARISONS.json').write_bytes(raw)
print(json.dumps({'report':ident(raw),'passed':report['passed'],'total':report['total'],'failed':[c['name'] for c in CHECKS if not c['pass']],'native_calls':0}))

