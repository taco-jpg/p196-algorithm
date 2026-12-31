import pathlib,json,hashlib,base64,stat
E=pathlib.Path('/workspace/scratch/p196-local-firstentry-5c8c105226cc-v1/contexts/late333/evidence');W=E.parent
O=pathlib.Path('/workspace/scratch/p196-root178-late333-actual-5c8c105226cc');O.mkdir(parents=True,exist_ok=False)
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def read(p):
 s=p.lstat();assert stat.S_ISREG(s.st_mode) and not p.is_symlink()
 b=p.read_bytes();t=p.lstat()
 assert (s.st_size,s.st_mtime_ns,s.st_ino)==(t.st_size,t.st_mtime_ns,t.st_ino)
 return b
def j(p):return json.loads(read(p))
R=j(E/'LEAN_VERIFICATION.json');C=j(E/'COMPLETION.json');ready=j(W/'READY.json');spec=ready['selected_target'];module=spec['module'];checks=[]
def need(ok,label):
 checks.append({'check':label,'pass':bool(ok)})
 if not ok:raise RuntimeError(label)
need(module=='P196.Direct196Overflow.BThreeThreeThreeLateExclusion','exact selected module')
need(R['status']==C['status']=='PASS_LOCAL_ALL_FOUR_GATES','actual terminal PASS')
need(R['accepted_modules']==[module] and C['accepted'] is True,'only selected local acceptance')
need(R['canonical_pool_admission'] is False,'no canonical pool promotion')
need(C['result']==pin(read(E/'LEAN_VERIFICATION.json')),'completion binds whole original outcome')
need(R['controlled_subprocesses_started']==R['p196_verification_subprocesses_started']==4,'four actual target processes')
need(all(R[k]==0 for k in ['accepted_provider_replays_started','accepted_provider_stage_reruns_started','accepted_source_recompilations_started','provider_reconstruction_attempts','provider_mathematical_credit']),'provider execution zero')
need(R['runtime_inputs']==1497 and R['runtime_inputs_unchanged'] is True and R['final_input_integrity_errors']==R['local_final_integrity_errors']==[],'original final runtime/input PASS')
need(len(R['restored_accepted_objects'])==26,'original26 metadata scope')
need(R['required_stages']==[s['kind'] for s in R['stages']]==['compile','default_replay','imported_axiom_audit','full_literal_audit'],'literal stage order')
for s in R['stages']:
 need(s['started'] is True and s['status']=='PASS' and s['returncode']==0 and s['role']=='leaf',s['kind']+' actual PASS')
 need(not any(s.get(k,False) for k in ['timed_out','measured_wall_overrun','measured_cpu_overrun','output_limit_exceeded']),s['kind']+' resource bounds')
 need(s['protected_unchanged'] is True and s['protected_before']==s['protected_after'],s['kind']+' protected identities unchanged')
 log=read(E/s['log']['path']);p=pin(log)
 need(p['bytes']==s['log']['bytes'] and p['sha256']==s['log']['sha256'],s['kind']+' log identity')
 need(j(E/'resources'/(s['label']+'.json'))==s,s['kind']+' complete resource/outcome equality')
 if s['kind']=='default_replay':need(log==b'' and s['query_status']=='NOT_EVALUATED','official successful empty replay')
 else:
  q=j(E/'queries'/(s['label']+'.json'))
  need(s['query_status']==q['status']=='PASS_ALL_ORDERED_QUERIES' and s['query_outputs']==len(q['events'])==1,s['kind']+' one ordered query')
  need(b'Direct196Overflow.BThreeThreeThreeLateExclusion.actual_three_three_three_late_impossible' in log and b'sorryAx' not in log and b'Lean.ofReduceBool' not in log,s['kind']+' exact clean declaration')
for kind in ['source','audit','imported_axiom']:
 need(pin(read(E/'source'/spec[kind+'_path']))=={'bytes':spec[kind+'_pin'][0],'sha256':spec[kind+'_pin'][1],'git_blob':spec[kind+'_git_sha1']},kind+' original identity')
objects=R['generated_objects_preserved'];need(len(objects)==1 and objects[0]['component_accepted'] is True,'one new object')
obj=objects[0];b=read(E/obj['path']);op=pin(b)
need(op=={'bytes':obj['bytes'],'sha256':obj['sha256'],'git_blob':obj['logical_git_blob']},'whole new raw object pin')
need(read(W/'work/objects/P196/Direct196Overflow/BThreeThreeThreeLateExclusion.olean')==b,'working and evidence object equal')
ep=pathlib.Path(R['source_consumption']['path']);eb=read(ep);entry=json.loads(eb)
need(pin(eb)==R['source_consumption']['pin']==C['source_consumption'],'original source entry identity')
need(entry['source']==spec['source_git_sha1'] and entry['module']==module and entry['automatic_reentry_allowed'] is False,'exact consumed source')
need(entry['entered_monotonic_ns']<R['stages'][0]['launch_monotonic_ns'],'entry precedes first launch')
files=[]
for p in sorted(E.rglob('*')):
 if not p.is_file():continue
 rel=p.relative_to(E).as_posix();raw=read(p);encoding='base64' if rel.endswith('.olean') else 'utf-8'
 files.append({'original_path':rel,'path':rel+'.txt' if rel.endswith('.lean') else rel,'pin':pin(raw),'mode':'100644',
               'encoding':encoding,'content':base64.b64encode(raw).decode() if encoding=='base64' else raw.decode()})
files.append({'original_path':str(ep),'path':'SOURCE_CONSUMED.json','pin':pin(eb),'mode':'100644','encoding':'utf-8','content':eb.decode()})
report={'schema':'p196.late333.actual-original-custody-check.v1','status':'PASS_ORIGINAL_LOCAL_FOUR_GATES_CAPTURE',
 'module':module,'source':spec['source_git_sha1'],'outcome':pin(read(E/'LEAN_VERIFICATION.json')),
 'completion':pin(read(E/'COMPLETION.json')),'source_entry':pin(eb),'raw_object':op,
 'stages':[{'kind':s['kind'],'status':s['status'],'returncode':s['returncode'],'wall_seconds':s['wait_elapsed_seconds'],
            'user_seconds':s['child_user_seconds'],'system_seconds':s['child_system_seconds'],'maxrss_kib':s['child_maxrss_kib']} for s in R['stages']],
 'checks':checks,'passed':len(checks),'failed':0,'original_native_invocation_owner':'/root','original_exec_session_reported_by_root':68075,
 'native_actions_during_collection':0,'provider_payload_reads_during_collection':0,'provider_rebuilds_or_replays_during_collection':0,
 'canonical_pool_admission':False,'qualification':'Whole original local outputs and the new raw object were read. No Lean/checker process or inherited provider payload read occurred. Canonical adoption remains Root scope.'}
(O/'COLLECTION_REPORT.json').write_text(json.dumps(report,indent=2)+'\n')
(O/'WHOLE_ORIGINALS.json').write_text(json.dumps({'schema':'p196.late333.actual-original-custody-bundle.v1','files':files},ensure_ascii=False,separators=(',',':'))+'\n')
print(json.dumps({'report':pin(read(O/'COLLECTION_REPORT.json')),'bundle':pin(read(O/'WHOLE_ORIGINALS.json')),'files':len(files),'raw_object':op,'passed':len(checks),'native_actions':0,'root':str(O)}))
