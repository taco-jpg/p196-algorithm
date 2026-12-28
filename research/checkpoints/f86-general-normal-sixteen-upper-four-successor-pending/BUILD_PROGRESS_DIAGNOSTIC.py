from pathlib import Path
import hashlib,json,re,shutil
B=Path(__file__).resolve().parent
D=B.parent/'cap-normal-sixteen-upper-four-successor-diagnostic-0001'
M='NormalSixteenUpperFourSuccessor'
def fp(s):
 b=s.encode() if isinstance(s,str) else s
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
source=(B/(M+'.lean')).read_text();failed=json.loads((B/'LEAN_VERIFICATION.json').read_text())
assert failed['status']=='FAILED' and failed['stages'][0]['timed_out'] and fp(source)==failed['source'] and not (B/(M+'.olean')).exists()
assert not D.exists();D.mkdir()
sites=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def) (\w+)',source));ops=[]
for i,m in enumerate(sites):
 label=f'P196_UPPER_FOUR_SUCCESSOR_PROGRESS BEGIN {i+1:02d} {m.group(1)}'
 command='#eval do\n  let out ← IO.FS.Handle.mk "/dev/stdout" .append\n  out.putStr "'+label+'\\n"\n  out.flush\n\n'
 ops.append(dict(offset=m.start(),text=command,output=label+'\n'))
end=source.index('#print axioms');label=f'P196_UPPER_FOUR_SUCCESSOR_PROGRESS DECLARATIONS_COMPLETE {len(sites):02d}'
command='#eval do\n  let out ← IO.FS.Handle.mk "/dev/stdout" .append\n  out.putStr "'+label+'\\n"\n  out.flush\n\n'
ops.append(dict(offset=end,text=command,output=label+'\n'))
current=source
for op in reversed(ops):current=current[:op['offset']]+op['text']+current[op['offset']:]
inverse=current
for op in ops:assert inverse.count(op['text'])==1;inverse=inverse.replace(op['text'],'',1)
assert inverse==source
(D/(M+'.lean')).write_text(current)
for n in [M+'Audit.lean','INPUT_OBJECT_BINDINGS.json']:shutil.copyfile(B/n,D/n)
(D/'ORIGINAL_SOURCE.lean.txt').write_text(source)
(D/'INSTRUMENTATION_DELTA.json').write_text(json.dumps(dict(schema=1,original_source=fp(source),diagnostic_source=fp(current),declarations=len(sites),markers=len(ops),literal_insertions=ops,exact_strip_inverse=True,all_original_declarations_preserved=True,diagnostic_only=True,original_component_accepted=False,prior_failure_report=fp((B/'LEAN_VERIFICATION.json').read_bytes()),prior_failure_path=str(B/'LEAN_VERIFICATION.json')),indent=2)+'\n')
driver=(B/'verify_three_stages.py').read_text().replace('import hashlib,json,os,pathlib,re,resource,signal,subprocess,time','import hashlib,json,os,pathlib,re,resource,signal,stat,fcntl,subprocess,time')
old="commands=[('compile',[str(lean),*flags,'-o',module+'.olean',module+'.lean']),('official_replay',[str(checker),module]),('imported_audit',[str(lean),*flags,module+'Audit.lean'])]"
new="commands=[('compile',[str(lean),*flags,'-o',module+'.olean',module+'.lean'])]"
assert driver.count(old)==1;driver=driver.replace(old,new)
old=" with log_path.open('xb') as log,receipt_path.open('xb') as rec:"
new=" assert not log_path.is_symlink()\n log_fd=os.open(log_path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW|os.O_APPEND,0o644)\n with os.fdopen(log_fd,'ab') as log,receipt_path.open('xb') as rec:"
assert driver.count(old)==1;driver=driver.replace(old,new)
old='   os.setsid();os.sched_setaffinity(0,{cpu})'
new='   os.setsid();os.sched_setaffinity(0,{cpu})\n   assert stat.S_ISREG(os.fstat(1).st_mode) and fcntl.fcntl(1,fcntl.F_GETFL)&os.O_APPEND'
assert driver.count(old)==1;driver=driver.replace(old,new)
start=driver.index('else:\n assert (root/\'official_replay.log\')')
driver=driver[:start]+'''else:
 report['status']='PASS_DIAGNOSTIC_COMPILE_ONLY_NOT_ORIGINAL_ACCEPTANCE';save()
report['diagnostic_only']=True;report['original_component_accepted']=False
logtext=(root/'compile.log').read_text()
delta=json.loads((root/'INSTRUMENTATION_DELTA.json').read_text())
report['physical_markers_present']=[op['output'].rstrip('\\n') for op in delta['literal_insertions'] if op['output'] in logtext]
report['all_markers_present_in_order']=all(logtext.find(op['output'])>=0 for op in delta['literal_insertions']) and [logtext.find(op['output']) for op in delta['literal_insertions']]==sorted(logtext.find(op['output']) for op in delta['literal_insertions'])
save()
print(json.dumps({'status':report['status'],'stages':len(report['stages']),'processes':report['native_processes_started'],'markers':report['physical_markers_present']}),flush=True)
'''
(D/'verify_diagnostic.py').write_text(driver)
(D/'PREEXECUTION.json').write_text(json.dumps(dict(schema=1,source=fp(current),original=fp(source),driver=fp(driver),prior_compile_wait=failed['stages'][0]['wait_seconds'],prior_compile_combined=failed['stages'][0]['seconds'],prior_cpu=failed['stages'][0]['child_cpu_delta'],diagnostic_only=True,limits=failed['limits'],permission='Distinct source-preserving marker-only diagnostic after a single failed new component compile; no original source stage or accepted object rerun.',no_prior_failure_cause_established=True),indent=2)+'\n')
print(json.dumps(dict(directory=str(D),source=fp(current),markers=len(ops),driver=fp(driver))))
