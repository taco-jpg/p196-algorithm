import ast,hashlib,json,pathlib,sys
from decimal import Decimal
root=pathlib.Path(sys.argv[1]).resolve()
def text(n):return (root/n).read_text()
def data(n):return json.loads(text(n))
def fp(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
src=text('DIAGNOSTIC_CONTROLLER.py');tree=ast.parse(src)
func={n.name:ast.get_source_segment(src,n) for n in tree.body if isinstance(n,ast.FunctionDef)}
cfg=data('CONTROL_INPUTS.json');a=data('ROOT_DIAGNOSTIC_AUTHORITY.json');pub=data('PRELAUNCH_PUBLICATION.json');ledger=data('PRIOR_BUDGET_LEDGER.json');account=data('ACCOUNTING_DEFINITION.json')
checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)})
ck('AST parse only; two scoped process creation sites',sum(isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=='Popen' for n in ast.walk(tree))==2)
ck('disabled zero-process authority',a['diagnostic_enabled'] is False and a['new_lean_processes_allowed']==0 and a['root_current_review_complete'] is False and a['manager365_coordination_complete'] is False)
ck('blocked null prelaunch',pub['commit'] is None and pub['status']=='BLOCKED_PENDING_ROOT_AND_MANAGER365_REVIEW')
ck('actual468/bowen/High100f2 custody',a['agent']==468 and a['fence']==2 and a['task']['agentNumber']==468 and a['task']['owner']=='bowen' and a['task']['fence']==2 and a['task']['taskId']=='p196-f86-original17-same-witness-six-high100-attachment')
for key,name in [('controller','DIAGNOSTIC_CONTROLLER.py'),('inputs','CONTROL_INPUTS.json'),('ledger','PRIOR_BUDGET_LEDGER.json'),('accounting','ACCOUNTING_DEFINITION.json')]:
 ck('exact current control binding '+key,a[key]==pub[key]==fp(text(name)))
ck('exact fixed marker source',cfg['diagnostic']['binding']['sha256']=='3e7a1a70ea647aab1d0cbad394c6efcdf2c35c438eea53c22f564a22f1b65f43' and cfg['diagnostic']['binding']['bytes']==237058)
ck('all81 markers ordered',len(cfg['markers'])==81 and [x['ordinal'] for x in cfg['markers']]==list(range(81)))
ck('235plus1 objects and1471plus5 runtime',cfg['counts']=={'accepted_objects':235,'preexisting_target_objects':1,'standard_objects':1471,'runtime_files':5,'markers':81})
ck('no new source compile replay or object output',not cfg['source_compile'] and not cfg['official_replay'] and not cfg['output_olean'] and not cfg['new_source_candidate'] and '-o' not in cfg['command'] and cfg['command'][-1]==cfg['diagnostic']['path'])
ck('original residual and20 reservation retained',Decimal(ledger['prior_consumed_seconds'])==Decimal('1177.128410577997596') and Decimal(ledger['remaining_seconds'])==Decimal('22.871589422002404') and Decimal(ledger['prior_consumed_seconds'])+Decimal(ledger['remaining_seconds'])==Decimal('1200') and account['fixed_reservation_seconds']=='20' and account['after_reservation_residual_seconds']=='2.871589422002404' and ledger['cost_reset'] is False)
ck('reservation and unmeasured IO qualified',account['reservation_is_not_a_measured_duration'] is True and account['hard_claim_of_guaranteed_io_duration'] is False)
required={
 'verify_control':['task["expiresAt"] > time.time_ns() // 1000000','task["owner"] == "bowen"','task["fence"] == 2','authority["external_twenty_second_deadline_required"] is True','authority["root_external_completion_receipt_required"] is True'],
 'fingerprint':['require_time(deadline_ns)','f.read(1048576)'],
 'full_snapshot':['inputs["objects"]','inputs["preexisting_objects"]','inputs["runtime_and_standard"]','inputs["sources"]','inputs["selected_audit"]','config["frozen_references"]'],
 'resource_limits':['os.sched_setaffinity(0, {1})','(8589934592, 8589934592)','(67108864, 67108864)','(8, 8)','stat.S_ISREG(os.fstat(1).st_mode)'],
 'worker':['internal["parent_pid"] == os.getppid()','internal["start_monotonic_ns"] == start_ns','assert not (ATTEMPT / "WORKER_RESULT.json").exists()','precheck_deadline = start_ns + 10 * SECOND','work_deadline = start_ns + 18 * SECOND','window_ns = min(8 * SECOND, start_ns + 12 * SECOND - now)','if window_ns < 2 * SECOND:','assert not markers.exists()','signal.setitimer(signal.ITIMER_REAL','preexec_fn=setup_child','process.wait(timeout=','min(1, (work_deadline - time.monotonic_ns()) / SECOND)','full_snapshot(config, inputs, work_deadline)','WORKER_RECEIPT_WRITE_FINISHED.json'],
 'supervise':['attempt_owned = False','attempt_owned = True','if attempt_owned:','deadline_ns = start_ns + 20 * SECOND','cancellation_ns = start_ns + 18 * SECOND','start_new_session=True','os.killpg(worker_process.pid, signal.SIGKILL)','min(0.5, (deadline_ns - time.monotonic_ns()) / SECOND)','DIAGNOSTIC_COMPLETED_NOT_ACCEPTED','DIAGNOSTIC_DEADLINE_INTERRUPTED_INCOMPLETE','actual_complete_envelope_confirmed": False','RECEIPT_WRITE_FINISHED.json'],
 'durable_json':['os.O_EXCL | os.O_NOFOLLOW','os.fsync(fd)','os.replace(tmp, p)']}
for name,patterns in required.items():ck('bounded current '+name+' safeguards',all(s in func[name] for s in patterns))
ck('old-attempt cleanup guarded','if ATTEMPT.exists():' not in func['supervise'])
ck('full precheck and durable inflight precede Lean',func['worker'].index('full_snapshot(config, inputs, precheck_deadline)')<func['worker'].index('WORKER_PROGRESS.json')<func['worker'].index('process = subprocess.Popen'))
ck('activation consumed before worker',func['supervise'].index('ACTIVATION_CONSUMED.json')<func['supervise'].index('worker_process = subprocess.Popen'))
ck('exclusive nofollow logs','os.O_EXCL | os.O_NOFOLLOW' in func['worker'] and 'os.O_EXCL | os.O_NOFOLLOW' in func['supervise'])
ck('no acceptance assignment','"native_acceptance": True' not in src and '"canonical_admission": True' not in src)
ck('marker prefix exactness checked',all(x in func['supervise'] for x in ['ordered_marker_prefix','all_marker_text_exact','complete_81_markers']))
report={'schema':1,'status':'PASS_DISABLED_CURRENT_CONTROL_DATA' if all(x['pass'] for x in checks) else 'FAILED_DISABLED_CURRENT_CONTROL_DATA','checks':checks,'passed':sum(x['pass'] for x in checks),'failed':sum(not x['pass'] for x in checks),'controller':fp(src),'controller_imported':False,'controller_executed':False,'native_launches':0,'old_author185_rerun':False,'physical_precheck_duration_unmeasured':True,'review_required':True}
raw=json.dumps(report,indent=2)+'\n';out=root/'CURRENT_CONTROL_DATA_REPORT.json'
if out.exists():assert out.read_text()==raw
else:
 with out.open('x') as f:f.write(raw)
print(json.dumps({'status':report['status'],'passed':report['passed'],'failed':report['failed'],'failed_checks':[x['name'] for x in checks if not x['pass']],'report':fp(raw)}))
raise SystemExit(0 if report['failed']==0 else 1)
