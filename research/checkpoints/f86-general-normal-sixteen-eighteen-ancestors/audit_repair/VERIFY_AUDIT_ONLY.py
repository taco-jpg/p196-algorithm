from pathlib import Path
import hashlib,json,os,resource,subprocess,signal,time,re
R=Path(__file__).resolve().parent;P=R.parent;M='NormalSixteenEighteenAncestors';N='literal_same_u26_nine_one_nine_eighteen_ancestor_ports'
rt=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36');lean=rt/'lean4/bin/lean';checker=rt/'checker/.lake/build/bin/lean4checker';overlay=Path('/workspace/scratch/cap-normal-sixteen-nine-return-0002/namespace_overlay');foundation=overlay/'P196/Foundations/LychrelDigitSums.olean'
def fp(p):
 b=Path(p).read_bytes();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
old=json.loads((P/'LEAN_VERIFICATION.json').read_text());assert [z['returncode'] for z in old['stages']]==[0,0,1]
assert fp(P/(M+'.olean'))==old['object'] and fp(P/(M+'.lean'))==old['source']
deps=json.loads((P/'INPUT_OBJECT_BINDINGS.json').read_text());before={p:fp(p) for p in deps};assert before==old['dependency_objects_before'];assert fp(foundation)==old['foundation'];assert fp(lean)==old['runtime']['compiler'] and fp(checker)==old['runtime']['checker']
reportfile=R/'AUDIT_ONLY_VERIFICATION.json';logfile=R/'imported_audit.log';resfile=R/'imported_audit.resource.json';assert not reportfile.exists() and not logfile.exists() and not resfile.exists()
audit=fp(R/(M+'Audit.lean'));report=dict(schema=1,status='RUNNING_NEW_AUDIT_ONLY',source=old['source'],object=old['object'],audit=audit,compile_and_official_replay_reused=old['stages'][:2],failed_original_audit=old['stages'][2],new_native_processes=0,accepted_stage_reruns=0,provider_calls=0,limits=old['limits'])
def save():reportfile.write_text(json.dumps(report,indent=2)+'\n')
save();env=dict(os.environ);env['PATH']=str(rt/'lean4/bin')+os.pathsep+env.get('PATH','');env['LD_LIBRARY_PATH']=str(rt/'lean4/lib/lean');env['LEAN_PATH']=os.pathsep.join([str(P),*sorted({str(Path(p).parent) for p in deps}),str(overlay),'/workspace/scratch/root64-forward-private14-full113/objects',str(rt/'lean4/lib/lean')]);cpu=min(os.sched_getaffinity(0));cmd=[str(lean),'-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false',M+'Audit.lean']
start=time.monotonic();timed=False
with logfile.open('xb') as log,resfile.open('xb') as res:
 fd=res.fileno()
 def setup():
  os.setsid();os.sched_setaffinity(0,{cpu});resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592));resource.setrlimit(resource.RLIMIT_CPU,(60,60));resource.setrlimit(resource.RLIMIT_STACK,(67108864,67108864))
  d={'schema':'P196_ISOLATED_COMPONENT_LIMITS_V1','memory':list(resource.getrlimit(resource.RLIMIT_AS)),'cpu':list(resource.getrlimit(resource.RLIMIT_CPU)),'stack':list(resource.getrlimit(resource.RLIMIT_STACK)),'affinity':sorted(os.sched_getaffinity(0))};assert d['memory']==[8589934592]*2 and d['cpu']==[60]*2 and d['stack']==[67108864]*2 and len(d['affinity'])==1;os.write(fd,(json.dumps(d,sort_keys=True)+'\n').encode());os.fsync(fd)
 proc=subprocess.Popen(cmd,cwd=R,env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=setup,pass_fds=(fd,));report['new_native_processes']=1;save()
 try:rc=proc.wait(timeout=60)
 except subprocess.TimeoutExpired:timed=True;os.killpg(proc.pid,signal.SIGKILL);rc=proc.wait()
assert {p:fp(p) for p in deps}==before and fp(foundation)==old['foundation'];assert fp(lean)==old['runtime']['compiler'] and fp(checker)==old['runtime']['checker'];assert fp(P/(M+'.olean'))==old['object'] and fp(P/(M+'.lean'))==old['source'] and fp(R/(M+'Audit.lean'))==audit
stage=dict(stage='imported_audit',command=cmd,cwd=str(R),returncode=rc,seconds=time.monotonic()-start,timed_out=timed,log='imported_audit.log',log_binding=fp(logfile),resource_receipt_file='imported_audit.resource.json',resource_receipt=fp(resfile),dependency_objects_unchanged=True,foundation_unchanged=True,runtime_unchanged=True,object=old['object'],child_maxrss_kib_cumulative=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss);report['stage']=stage;report['status']='FAILED' if rc or timed else 'CHECKING_SAVED_LOG';save();print(json.dumps(stage),flush=True)
if not rc and not timed:
 text=logfile.read_text();m=re.fullmatch("'P196.Research."+M+"Audit\\."+N+"'\\s+depends on axioms:\\s*\\[([^\\]]*)\\]\\s*",text);assert m and 'sorryAx' not in text,text;axs={x.strip() for x in m.group(1).split(',') if x.strip()};assert axs<={'propext','Classical.choice','Quot.sound'}
 report['status']='PASS_CORRECTED_IMPORTED_LITERAL_AUDIT_ONLY';report['axioms']=sorted(axs);save()
 selected=dict(old);selected.update(status='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT',audit=audit,stages=old['stages'][:2]+[stage],axioms=sorted(axs),original_failed_audit=old['stages'][2],audit_repair_directory=str(R),successful_compile_and_replay_reruns=0,total_current_sequence_processes=4,all_source_attempt_processes=5,selected_successful_stages=3)
 (R/'SELECTED_VERIFICATION.json').write_text(json.dumps(selected,indent=2)+'\n')
print(json.dumps({'status':report['status'],'new_processes':report['new_native_processes']}),flush=True)
