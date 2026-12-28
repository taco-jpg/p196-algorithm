import hashlib, json, os, pathlib, re, stat

B = pathlib.Path(__file__).resolve().parent
P = pathlib.Path('/workspace/scratch/cap-middle-declaration-progress-0001/packet')
E = pathlib.Path('/workspace/scratch/root64-six-r98-original-20261225/evidence/r64-middle-eleven-twelve-through-seventeen-native')
NAME = 'OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport'
checks = []
def check(name, condition):
    checks.append({'name':name, 'pass':bool(condition)})
    assert condition, name
def fp(data):
    if isinstance(data, str): data = data.encode()
    return {'bytes':len(data), 'sha256':hashlib.sha256(data).hexdigest(), 'git_blob_sha1':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(), 'mode':'100644'}
remote = json.loads((B/'REMOTE_INPUT_BINDINGS.json').read_text())
for name, expected in remote['whole_fetched'].items():
    check('whole-local-equals-Git:'+name, fp((P/name).read_bytes()) == expected)
cache_bytes = (P/'EXISTING_IMPORT_CACHE_ASSESSMENT.json').read_bytes()
cache_fp = fp(cache_bytes)
check('cache-whole-local-Git-identity', cache_fp['bytes'] == remote['cache_git_directory_entry']['size'] and cache_fp['git_blob_sha1'] == remote['cache_git_directory_entry']['sha'])
check('cache-known-SHA256', cache_fp['sha256'] == 'e53419ebb34af9e66d06b6024915dae4bbd0ee5b2fab2c22e164acf81d0e5fb3')
original = (E/'lean/P196/Actual196NongrowthAdjacency'/f'{NAME}.lean').read_text()
check('original-failed-source', fp(original)['sha256'] == 'dd0b6376fce76c036a028390a22867b9ffe6a7cafb9aa52654ced801ac987b20')
check('history-original-exact', (P/'history/R98_FAILED_SOURCE.lean.txt').read_text() == original)
audit = (E/'lean/Audits'/f'{NAME}.lean').read_bytes()
check('audit-failed-source', fp(audit)['sha256'] == '6f125b4523b6457808e21db8f24a49143b29d14d08dcd0f40c4fc2ea39c9f103')
check('audit-byte-exact', (P/'draft/FullTypeAudit.lean.txt').read_bytes() == audit)
decls = list(re.finditer(r'(?m)^(?:private )?(?:theorem|def|abbrev) ([A-Za-z0-9_]+)',original))
check('49-declarations-and-no-original-eval', len(decls)==49 and '#eval' not in original)
end = original.index('\n#print axioms ',decls[-1].start())+1
def marker(line):
    return '#eval do\n  let handle ← IO.FS.Handle.mk "/dev/stdout" .append\n  handle.putStr "'+line+'\\n"\n  handle.flush\n\n'
ops = [(m.start(),marker(f'P196_MIDDLE_DECLARATION_PROGRESS BEGIN {i:02d} {m.group(1)}')) for i,m in enumerate(decls,1)]
ops.append((end,marker('P196_MIDDLE_DECLARATION_PROGRESS DECLARATIONS_COMPLETE 49')))
expected = original
for offset, inserted in reversed(ops): expected=expected[:offset]+inserted+expected[offset:]
current=(P/'draft'/f'{NAME}.lean.txt').read_text()
check('independent-exact-instrumented-source', current==expected)
check('exact-current-source-SHA256',fp(current)['sha256']=='c6f48f70fc81a467147bcf499e8dedee8f3de134e43a80652e6daef8f07c6586')
inverse=current
for index,(offset,inserted) in enumerate(ops,1):
    check(f'marker-{index}-unique',inverse.count(inserted)==1)
    inverse=inverse.replace(inserted,'',1)
check('all-source-bodies-statements-and-settings-inverse', inverse==original)
check('only50-physical-marker-evals',current.count('#eval')==50)
probe=original.split('\n',1)[0]+'\n\n'+marker('P196_MIDDLE_IMPORT_PROBE IMPORTS_COMPLETE')
check('exact-probe-no-new-declaration', (P/'probe/ExactMiddleImportProbe.lean').read_text()==probe)
run=json.loads((E/'evidence/run.json').read_text())
check('history-run-whole-exact', (P/'history/R98_FAILED_RUN.json').read_bytes()==(E/'evidence/run.json').read_bytes())
check('one-failed-native-only',run['native_processes_started']==1 and len(run['stages'])==1 and run['stages'][0]['seconds']==277.175651693 and run['targets']==[])
snapshot=run['accepted_import_snapshot'];check('actual63-snapshot',len(snapshot)==63)
cache=json.loads(cache_bytes);check('same63-count',len(cache['accepted_objects'])==63)
observed={}
for item in cache['accepted_objects']:
    rel=item['module'].replace('.','/')+'.olean'
    p=pathlib.Path(item['path']);data=p.read_bytes();f=fp(data)
    check('accepted63:'+rel,rel in snapshot and f['sha256']==snapshot[rel] and f['sha256']==item['expected']['sha256'] and f['bytes']==item['expected']['bytes'] and stat.S_ISREG(p.lstat().st_mode))
    observed[rel]={'path':str(p),**f,'permissions':stat.S_IMODE(p.stat().st_mode)}
check('same63-entire-domain',set(observed)==set(snapshot))
stdlib=[]
for item in cache['standard_olean_files']:
    p=pathlib.Path(item['local_path']);f=fp(p.read_bytes())
    check('standard:'+item['declared_path'],f['bytes']==item['expected']['bytes'] and f['sha256']==item['expected']['sha256'] and stat.S_ISREG(p.lstat().st_mode))
    stdlib.append({'path':str(p),**f})
check('1471-standard-objects',len(stdlib)==1471)
runtime=[]
for item in cache['runtime_executables_and_Lean_libraries']:
    p=pathlib.Path(item['local_path']);f=fp(p.read_bytes())
    check('runtime-subset:'+item['declared_path'],f['bytes']==item['expected']['bytes'] and f['sha256']==item['expected']['sha256'] and stat.S_ISREG(p.lstat().st_mode))
    runtime.append({'path':str(p),**f})
check('five-runtime-components',len(runtime)==5)
check('complete-runtime-not-asserted',cache['full_runtime_restored'] is False)
report={'schema':1,'status':'PASS_ROOT_INDEPENDENT_SOURCE_AND_EXACT_LOCAL_IMPORT_DATA','candidate':'f8a5e69ffc5c98978a787eb67f153726b194b86c','checks':checks,'failed':sum(not c['pass'] for c in checks),'original':fp(original),'instrumented':fp(current),'audit':fp(audit),'probe':fp(probe),'declarations':[m.group(1) for m in decls],'accepted_objects':observed,'standard_objects':stdlib,'runtime_components':runtime,'whole_cache_body':cache_fp,'fetch_qualification':'15 complete Git bodies fetched; one886481-byte cache body whole-read locally and authenticated against exact immutable Git directory SHA/size after whole-file provider rejection. No substituted or reconstructed body.','full5145_runtime_restored':False,'lean_execution':0,'native_acceptance':False,'P196':'UNDECIDED'}
(B/'ROOT_PREPARATION_REVIEW.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'failed':report['failed'],'accepted':len(observed),'standard':len(stdlib),'runtime_components':len(runtime)}))
