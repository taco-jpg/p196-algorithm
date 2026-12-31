import pathlib,json,hashlib,stat
E=pathlib.Path('/workspace/scratch/p196-local-firstentry-5c8c105226cc-v1/contexts/a0/evidence');W=E.parent
O=pathlib.Path('/workspace/scratch/p196-root178-a0-original-failure-5c8c105226cc');O.mkdir(parents=True,exist_ok=False)
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def raw(p):
 a=p.lstat();assert stat.S_ISREG(a.st_mode) and not p.is_symlink();b=p.read_bytes();z=p.lstat()
 assert (a.st_size,a.st_mtime_ns,a.st_ino)==(z.st_size,z.st_mtime_ns,z.st_ino);return b
def j(p):return json.loads(raw(p))
R=j(E/'LEAN_VERIFICATION.json');C=j(E/'COMPLETION.json');spec=j(W/'READY.json')['selected_target'];s=R['stages'][0]
checks={
 'exact_source':spec['source_git_sha1']=='3c9a58a9b06971dcd8228fa4a5c798704f44dbde',
 'failure_status':R['status']==C['status']=='FAILED_OR_INCOMPLETE_PRESERVED',
 'no_acceptance':R['accepted_modules']==[] and C['accepted'] is False and R['canonical_pool_admission'] is False,
 'completion_binding':C['result']==pin(raw(E/'LEAN_VERIFICATION.json')),
 'one_original_stage':len(R['stages'])==R['controlled_subprocesses_started']==C['started_stages']==1,
 'strict_exit1':s['kind']=='compile' and s['status']=='FAILED_ACTUAL_STAGE' and s['returncode']==1 and s['started'] is True,
 'queries_not_admitted':s['query_status']=='NOT_EVALUATED',
 'later_three_not_run':R['not_run_required_stages']==C['not_run_stages']==['default_replay','imported_axiom_audit','full_literal_audit'],
 'no_timeout':not s['timed_out'] and not s['measured_wall_overrun'] and not s['measured_cpu_overrun'],
 'protected_exact':s['protected_before']==s['protected_after'] and s['protected_unchanged'],
 'resource_exact':j(E/'resources'/(s['label']+'.json'))==s,
 'no_object':R['generated_objects_preserved']==[] and not (W/'work/objects/P196/Direct196Overflow/BThreeZeroEighteenSixTenReturn.olean').exists(),
 'final_integrity':R['runtime_inputs']==1497 and R['runtime_inputs_unchanged'] is True and R['final_input_integrity_errors']==R['local_final_integrity_errors']==[],
 'provider_zero':len(R['restored_accepted_objects'])==124 and all(R[k]==0 for k in ['accepted_provider_replays_started','accepted_provider_stage_reruns_started','accepted_source_recompilations_started'])}
log=raw(E/s['log']['path'])
checks['log_exact']=pin(log)['bytes']==s['log']['bytes'] and pin(log)['sha256']==s['log']['sha256']
checks['original_two_diagnostics']=b':78:' in log and b':114:' in log and b'sorryAx' in log
for kind in ['source','audit','imported_axiom']:
 checks[kind+'_exact']=pin(raw(E/'source'/spec[kind+'_path']))=={'bytes':spec[kind+'_pin'][0],'sha256':spec[kind+'_pin'][1],'git_blob':spec[kind+'_git_sha1']}
ep=pathlib.Path(R['source_consumption']['path']);eb=raw(ep);entry=json.loads(eb)
checks['source_entry_exact']=pin(eb)==C['source_consumption']==R['source_consumption']['pin']
checks['source_entry_order']=entry['source']==spec['source_git_sha1'] and entry['automatic_reentry_allowed'] is False and entry['entered_monotonic_ns']<s['launch_monotonic_ns']
assert all(checks.values()),checks
files=[]
for p in sorted(E.rglob('*')):
 if p.is_file():
  name=p.relative_to(E).as_posix();b=raw(p)
  files.append({'original_path':name,'path':name+'.txt' if name.endswith('.lean') else name,'pin':pin(b),'mode':'100644','encoding':'utf-8','content':b.decode()})
files.append({'original_path':str(ep),'path':'SOURCE_CONSUMED.json','pin':pin(eb),'mode':'100644','encoding':'utf-8','content':eb.decode()})
report={'schema':'p196.a0.actual-original-failure-capture.v1','status':'FAILED_STRICT_ORIGINAL_PRESERVED','module':spec['module'],'source':spec['source_git_sha1'],
 'outcome':pin(raw(E/'LEAN_VERIFICATION.json')),'completion':pin(raw(E/'COMPLETION.json')),'source_entry':pin(eb),'failed_log':pin(log),
 'stage':{k:s[k] for k in ['kind','status','returncode','wait_elapsed_seconds','stage_elapsed_seconds','child_user_seconds','child_system_seconds','child_maxrss_kib']},
 'checks':checks,'passed':len(checks),'failed':0,'later_stages':'NOT_RUN','accepted':False,'object':None,'original_exec_session_reported_by_root':67491,
 'collection_native_actions':0,'collection_provider_payload_reads':0,'unchanged_source_reentry':0}
(O/'COLLECTION_REPORT.json').write_text(json.dumps(report,indent=2)+'\n')
(O/'WHOLE_ORIGINALS.json').write_text(json.dumps({'schema':'p196.a0.original-failure-bundle.v1','files':files},ensure_ascii=False,separators=(',',':'))+'\n')
print(json.dumps({'root':str(O),'report':pin(raw(O/'COLLECTION_REPORT.json')),'bundle':pin(raw(O/'WHOLE_ORIGINALS.json')),'files':len(files),'checks':len(checks),'native_actions':0}))
