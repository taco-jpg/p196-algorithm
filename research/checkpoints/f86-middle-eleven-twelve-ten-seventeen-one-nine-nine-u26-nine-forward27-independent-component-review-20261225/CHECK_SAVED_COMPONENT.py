"""Independent saved-byte, source-interface and stage-receipt checks only.
No project, Lean, replay, driver or original-provider execution occurs.
"""
from pathlib import Path
import ast,difflib,gzip,hashlib,json,re
R=Path(__file__).resolve().parent;P=R/'candidate'
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def raw(n):return (P/n).read_bytes()
def js(n):return json.loads(raw(n))
checks=[]
def ck(n,v):checks.append({'name':n,'passed':bool(v)})
rows=json.loads((R/'ACTUAL_CANDIDATE_ROWS.json').read_text())['rows']
for x in rows:ck('Complete actual Git body '+x['path'],fp(raw(x['path']))=={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']})
report=js('LEAN_VERIFICATION.json');scope=js('RESULT_AND_SCOPE.json');encoding=js('OBJECT_ENCODING.json')
src=raw('SeventeenU26NineForward27.lean').decode();audit=raw('SeventeenU26NineForward27Audit.lean').decode();driver=raw('verify_three_stages.py').decode()
def typ(s,name):return s.split('theorem '+name,1)[1].split(':=',1)[0]
public_type=typ(src,'same_u26_nine_forward27');literal_type=typ(audit,'literal_endpoint')
ck('Complete public source and literal audit types are byte-exact',public_type==literal_type)
ck('Exact source/audit fingerprints bind saved success',fp(raw('SeventeenU26NineForward27.lean'))==report['source'] and fp(raw('SeventeenU26NineForward27Audit.lean'))==report['audit'])
ck('Single intended module import',re.findall(r'^import (.+)$',src,re.M)==['SeventeenOneU26OneForward27'])
ck('Literal audit imports the checked module',re.findall(r'^import (.+)$',audit,re.M)==['SeventeenU26NineForward27'])
ck('No source or audit placeholder/admission axiom',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',src+'\n'+audit))
ck('Public conclusion keeps SAME A/P/U witnesses',all(s in public_type for s in ['(A P U : Nat → Nat) (V W L : Nat)','(hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)','(hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)','29 ≤ V ∧ 31 ≤ L ∧ P 26 = 7 ∧ P 27 = 11','carry A 28 = carry A (V - 27)']))
ck('Conditional U26 branch and actual future assumptions are explicit','(hU26 : U 26 = 9)' in public_type and '(hQ23 : Q U L 23 = 1)' in public_type and '(hQ24 : Q U L 24 = 9)' in public_type and '(hQ25 : Q U L 25 = 9)' in public_type and '(hsmall : ∀ j, j < L + 1 →' in public_type)
ck('Exact two ancestor families retained',all(s in public_type for s in ['P 25 = 2 ∧ A 26 = 6 + 9 * carry A (V - 26)','A 27 = 5 + 9 * carry A (V - 27)','P 25 = 11 ∧ A 26 = 17 ∧ A 27 = 3 + 9 * carry A (V - 27)']))
ck('Successful receipt has only the three ordered stages',report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and [x['stage'] for x in report['stages']]==['compile','official_replay','imported_audit'])
limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864}
ck('Exact unchanged fresh60 stage limits',report['limits']==limits)
expected_resources={'affinity':[0],'cpu':[60,60],'memory':[8589934592,8589934592],'stack':[67108864,67108864]}
flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
runtime='/workspace/scratch/p196-manager365-native-recovery/runtime36'
expected_commands=[([runtime+'/lean4/bin/lean']+flags+['-o','SeventeenU26NineForward27.olean','SeventeenU26NineForward27.lean']),[runtime+'/checker/.lake/build/bin/lean4checker','SeventeenU26NineForward27'],([runtime+'/lean4/bin/lean']+flags+['SeventeenU26NineForward27Audit.lean'])]
for i,s in enumerate(report['stages']):
 label=s['stage'];ck(label+' exact command and original cwd',s['command']==expected_commands[i] and s['cwd']=='/workspace/scratch/root64-seventeen-u26-nine-forward27')
 ck(label+' actual success within budget',s['returncode']==0 and s['timed_out'] is False and 0<s['seconds']<60)
 ck(label+' complete original log hash',fp(raw(s['log']))['sha256']==s['log_sha256'])
 ck(label+' complete measured resource receipt',js(label+'.resource.json')==s['resource_evidence']==expected_resources and fp(raw(label+'.resource.json'))==s['resource_evidence_binding'])
 ck(label+' same object and preserved dependencies',s['object']==report['object'] and s['dependency_objects_unchanged'] is True and s['foundation_sha256_after']==report['foundation']['sha256'])
expected_axioms=['Classical.choice','Quot.sound','propext']
def axioms(text,endpoint):
 m=re.fullmatch("'"+re.escape(endpoint)+r"' depends on axioms: \[([^\]]*)\]\n",text)
 return None if not m else sorted(x.strip() for x in m.group(1).split(',') if x.strip())
ck('Exact single compiler axiom report',axioms(raw('compile.log').decode(),'P196.Research.SeventeenU26NineForward27.same_u26_nine_forward27')==expected_axioms)
ck('Official same-object replay log is empty',raw('official_replay.log')==b'')
ck('Exact single literal audit axiom report',axioms(raw('imported_audit.log').decode(),'P196.Research.SeventeenU26NineForward27Audit.literal_endpoint')==expected_axioms==report['axioms'])
carrier=raw('SeventeenU26NineForward27.olean.gz');saved=gzip.decompress(carrier)
ck('Complete compressed carrier equals immutable encoding',fp(carrier)=={k:encoding['carrier'][k] for k in ['bytes','sha256','git_blob_sha1','mode']})
ck('One saved gzip decompression equals exact reported object',fp(saved)==report['object']=={k:encoding['original'][k] for k in ['bytes','sha256','git_blob_sha1','mode']} and encoding['roundtrip_exact'] is True)
ck('Physical saved original object matches compressed carrier',Path('/workspace/scratch/root64-seventeen-u26-nine-forward27/SeventeenU26NineForward27.olean').read_bytes()==saved)
tree=ast.parse(driver);dep=next(ast.literal_eval(n.value) for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='dependency_objects' for t in n.targets))
deps=[]
for path,digest in dep.items():
 b=Path(path).read_bytes();pin=fp(b);ck('Actual unchanged dependency '+Path(path).name,pin['sha256']==digest);deps.append({'path':path,**pin})
ck('All11 dependent objects are explicitly pinned',len(dep)==11)
for label,path in [('compiler',runtime+'/lean4/bin/lean'),('checker',runtime+'/checker/.lake/build/bin/lean4checker')]:ck('Actual '+label+' bytes match saved runtime',fp(Path(path).read_bytes())==report['runtime'][label])
foundation=Path('/workspace/scratch/p196-manager365-native-recovery/exact38/objects/P196/Foundations/LychrelDigitSums.olean')
ck('Exact saved foundation object',fp(foundation.read_bytes())==report['foundation'])
ck('Driver enforces source/audit and same-object preservation',all(x in driver for x in ["assert not obj.exists() and not (root/'LEAN_VERIFICATION.json').exists()","assert binding(root/(module+'.lean'))==report['source'] and binding(root/(module+'Audit.lean'))==report['audit']","else: assert binding(obj)==report['object']"]))
ck('Driver enforces physical resources and whole-process wall timeout',all(x in driver for x in ['resource.setrlimit(resource.RLIMIT_AS','resource.setrlimit(resource.RLIMIT_CPU,(60,60))','resource.setrlimit(resource.RLIMIT_STACK','os.sched_setaffinity(0,{cpu})','process.wait(timeout=60)','os.killpg(process.pid,signal.SIGKILL)']))
ck('Driver checks dependency digests after each stage',"row['dependency_objects_unchanged'] = all(binding(path)['sha256'] == expected for path, expected in dependency_objects.items())" in driver and "assert row['dependency_objects_unchanged']" in driver)
failures=[]
for i in [1,2,3]:
 prefix=f'failed_attempt{i}/';f=js(prefix+'LEAN_VERIFICATION.json');s=f['stages'][0]
 ck(f'Failed{i} honest single failed compile',f['status']=='FAILED' and len(f['stages'])==1 and s['stage']=='compile' and s['returncode']==1 and s['timed_out'] is False and 'object' not in f)
 ck(f'Failed{i} exact source/audit/log/resources',fp(raw(prefix+'SeventeenU26NineForward27.lean'))==f['source'] and fp(raw(prefix+'SeventeenU26NineForward27Audit.lean'))==f['audit'] and fp(raw(prefix+'compile.log'))['sha256']==s['log_sha256'] and fp(raw(prefix+'compile.resource.json'))==s['resource_evidence_binding'])
 ck(f'Failed{i} full public type and audit unchanged',typ(raw(prefix+'SeventeenU26NineForward27.lean').decode(),'same_u26_nine_forward27')==public_type and raw(prefix+'SeventeenU26NineForward27Audit.lean')==raw('SeventeenU26NineForward27Audit.lean'))
 ck(f'Failed{i} saved report copied exactly into scope',scope['failed_attempts'][i-1]['directory']==f'failed_attempt{i}' and scope['failed_attempts'][i-1]['receipt']==f)
 failures.append({'attempt':i,'returncode':s['returncode'],'seconds':s['seconds'],'log_sha256':s['log_sha256'],'source':f['source'],'public_type_unchanged':True})
ck('Missing import first failure retained',"unknown module prefix 'SeventeenOneU26OneForward27'" in raw('failed_attempt1/compile.log').decode())
ck('Unsupported tactic and warning failures retained','unknown tactic' in raw('failed_attempt2/compile.log').decode() and 'unused variable `ha`' in raw('failed_attempt2/compile.log').decode())
ck('Two final proof obligations retained in failed3',raw('failed_attempt3/compile.log').decode().count('error: omega could not prove the goal:')==2)
ck('Early failed sorryAx is not present in successful logs','sorryAx' in raw('failed_attempt3/compile.log').decode() and 'sorryAx' not in raw('compile.log').decode()+raw('imported_audit.log').decode())
ck('No full original196 or pool admission claim',report['full_project_endpoint_compiled'] is False and scope['full_original196_endpoint_compiled'] is False and report['accepted_global_pool_change']==scope['accepted_global_pool_change']==0 and report['P196']==scope['P196']=='UNDECIDED')
readback=json.loads((R/'AUTHOR_PUBLICATION_READBACK.json').read_text());declared={x['path']:x for x in readback['readbacks']}
ck('All31 complete current body pins match author readback',len(declared)==31 and all(declared[x['path']]['whole_exact'] is True and all(declared[x['path']][k]==x[k] for k in ['bytes','sha256','git_blob_sha1']) for x in rows))
ck('Author readback binds actual candidate and no ref mutation',readback['publication']['commit']=='b734e69227b1fbbc177196ad0dab93bdeea273f8' and readback['ref_mutations']==0)
out={'schema':1,'status':'PASS_SAVED_U26_NINE_COMPONENT_REVIEW' if all(x['passed'] for x in checks) else 'FAIL_SAVED_U26_NINE_COMPONENT_REVIEW','check_count':len(checks),'failed':sum(not x['passed'] for x in checks),'checks':checks,'source':report['source'],'audit':report['audit'],'object':report['object'],'source_type':public_type,'literal_audit_type':literal_type,'dependencies':deps,'failed_attempts':failures,'stages':report['stages'],'axioms':expected_axioms,'execution':{'Lean':0,'official_replay':0,'imported_audit':0,'project_driver':0,'original_provider':0,'finite_enumeration':0,'saved_gzip_decompressions':1}}
(R/'INDEPENDENT_DATA_REPORT.json').write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':out['status'],'check_count':out['check_count'],'failed':out['failed'],'failed_names':[x['name'] for x in checks if not x['passed']]}));raise SystemExit(bool(out['failed']))
