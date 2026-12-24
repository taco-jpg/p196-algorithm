from pathlib import Path
import ast, hashlib, importlib.util, io, json, re, zipfile, tarfile
BASE = Path("/tmp/p196-r25-recovery/repo/research/checkpoints/serotine25-7114-caller-gate-20261224")
STAGED = Path('/tmp/p196-r25-7114-data-final')
SOURCE_COMMIT = 'd0b87e7410d0945c2f42055c972a63d4bef0b2de'
CONTROL = 'f59b209b891a922a03e49fe21d5b54a28778483a3eb23568b936d5dc29b309de'
checks=[]
def ok(label, value):
    if not value: raise AssertionError(label)
    checks.append(label)
def sha(b): return hashlib.sha256(b).hexdigest()
def exact(label,b,pin):
    ok(label, len(b)==pin['bytes'] and sha(b)==pin['sha256'])
def norm(s): return re.sub(r'\s+', ' ', s).strip()
control_raw=(BASE/'control.json').read_bytes()
ok('frozen original control',sha(control_raw)==CONTROL)
c=json.loads(control_raw)
for name,pin in json.loads((BASE/'PACKET.json').read_text())['files'].items():
    exact('packet file '+name,(BASE/name).read_bytes(),pin)
ok('one target two endpoints three actual stages', (c['new_modules'],c['new_endpoints'],c['new_native_stages'])==(1,2,3))
ok('27 imports and zero prior native',len(c['imports'])==c['accepted_import_count']==27 and c['dependency_compilations']==c['dependency_replays']==0)
ok('proof resources',c['cpu_count']==1 and c['memory_bytes']==8589934592 and c['combined_native_budget_seconds']==1200)
ok('original official runtime pins',c['toolchain']=='leanprover/lean4:v4.19.0' and c['checker_commit']=='e11f65c651edd58d68ba260015d2bfde5102cd7f' and c['compiler_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023')
oldzip=Path('/workspace/scratch/8614d5bda595/p196-r17-outer-four-accepted/original-artifact.zip')
ok('original accepted Outer4 ZIP',sha(oldzip.read_bytes())=='609a6bd4be797b3017dddd7b429ec35bdf54d7c94a4adb3f8b4996a7b2630de6')
with zipfile.ZipFile(oldzip) as z:
    root='home/runner/work/p196-algorithm/p196-algorithm/research/checkpoints/serotine17-three-outer-gate-20261224/'
    for name in ['successor_gate.py','lean_source.py']:
        ok('original accepted helper exact '+name,z.read(root+name)==(BASE/name).read_bytes())
spec=importlib.util.spec_from_file_location('review_lean_source',BASE/'lean_source.py')
policy=importlib.util.module_from_spec(spec);spec.loader.exec_module(policy)
local=json.loads((BASE/'local-originals.json').read_text())
archives={}; original_archive_pins={}
def open_archive(data):
    if zipfile.is_zipfile(io.BytesIO(data)): return ('zip',zipfile.ZipFile(io.BytesIO(data)))
    return ('tar',tarfile.open(fileobj=io.BytesIO(data),mode='r:*'))
def member(a,name):
    if a[0]=='zip': return a[1].read(name)
    return a[1].extractfile(name).read()
for key,pin in c['archives'].items():
    b=Path(local[key]).read_bytes()
    possibilities=[pin]+pin.get('local_original_alternatives',[])
    ok('whole original archive '+key,any(sha(b)==p['sha256'] and len(b)==p['bytes'] for p in possibilities))
    archives[(key,)]=open_archive(b)
    original_archive_pins[key]={'bytes':len(b),'sha256':sha(b),'permanent_carrier_commit':pin['commit'],'local_alternative':sha(b)!=pin['sha256']}
def read(loc):
    chain=(loc['archive'],)
    for n in loc.get('nested',[]):
        nextchain=chain+(n,)
        if nextchain not in archives: archives[nextchain]=open_archive(member(archives[chain],n))
        chain=nextchain
    b=member(archives[chain],loc['member'])
    exact('original member '+loc['archive']+':'+loc['member'],b,loc)
    return b
contexts={}
for key,loc in c['contexts'].items():
    b=read(loc)
    ok('staged original context '+key,b==(STAGED/'original-contexts'/key).read_bytes())
    contexts[key]=json.loads(b)
ok('both original root full reports actually passed',contexts['root38-report.json']['status']==contexts['root-forward-report.json']['status']=='passed')
rootrows={**contexts['root44-after.json']['inherited_product_sets'],**contexts['root44-after.json']['new_modules']}
r94=contexts['r94-selected-imports.json']
ok('original94 imports unchanged no replay ledger',r94['accepted_dependency_rebuilds']==r94['accepted_dependency_replays']==0 and r94['replay_ledger_written'] is False)
before=json.loads((STAGED/'before.json').read_bytes())
ok('exact original staging scope',before['status']=='EXACT_ORIGINAL_27_IMPORTS_STAGED' and len(before['dependencies'])==27 and before['native_invocations']==0)
details={}
for module,row in c['imports'].items():
    source=read(row['source']);obj=read(row['object'])
    rel=module.replace('.','/')
    ok('staged exact original source/object '+module,source==(STAGED/'work'/(rel+'.lean')).read_bytes() and obj==(STAGED/'work'/(rel+'.olean')).read_bytes())
    ok('actual source imports '+module,policy.imports(source.decode())==row['imports'])
    kind=row['context_kind']
    if kind=='ORIGINAL_ROOT_ACCEPTED_CONTEXT':
        record=rootrows[module]
        ok('original root context '+module,record==row['original_context_record'] and record['source_sha256']==sha(source) and record['object_sha256']==sha(obj))
    elif kind=='R94_ORIGINAL_SELECTED_IMPORT':
        record=r94['module_bindings'][module]
        ok('original94 context '+module,record==row['original_context_record'] and record['source']['sha256']==sha(source) and record['object']['sha256']==sha(obj))
    elif kind=='R94_ORIGINAL_TARGET_ONLY':
        record=contexts[row['context_file']]
        ok('actual94 standalone acceptance '+module,record['status']=='passed' and record['module']==module and record['same_object_preserved'] and record['source']['sha256']==sha(source) and record['object']['sha256']==sha(obj))
        ok('no invented94 canonical key or trace '+module,record['canonical_accepted_module_key'] is None and record['target_lake_trace'] is None and row['original_replay_key'] is None and row['trace'] is None)
        for n,pin in record['actual_stage_receipts'].items():
            raw=read(row['original_stage_files'][n]);exact('original94 actual stage '+n,raw,pin)
            if n.endswith('.json'):
                d=json.loads(raw);ok('original94 stage return0 '+n,d.get('returncode',d.get('exit_code'))==0)
    elif kind=='R89_ORIGINAL_TARGET_ONLY':
        record=next(x for x in contexts[row['context_file']]['targets'] if x['module']==module)
        ok('actual89 standalone acceptance '+module,record['status']=='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASS' and record['source_sha256']==sha(source) and record['object_sha256']==sha(obj))
        ok('original89 three same-object stages '+module,len(record['stages'])==3 and all(x['returncode']==0 and x['object_sha256']==sha(obj) and (x['stage']=='compile' or x['input_object_sha256']==sha(obj)) for x in record['stages']))
        ok('no invented89 key or trace '+module,row['original_replay_key'] is None and row['trace'] is None)
    elif kind=='R89_ORIGINAL_TRANSPORT':
        record=next(x for x in contexts[row['context_file']]['targets'] if x['module']==module)
        ok('original89 physical transport '+module,record['status']=='PASSED' and record['source_sha256']==sha(source) and record['object_sha256']==sha(obj))
    else: raise AssertionError(kind)
    if row.get('trace'):
        raw=read(row['trace'])
        ok('original trace preserved as evidence '+module,raw==(STAGED/'original-traces'/(rel+'.trace')).read_bytes())
    details[module]={'source_sha256':sha(source),'object_sha256':sha(obj),'context_kind':kind,'original_replay_key':row['original_replay_key']}
cache=c['compiled_cache_context_rows']
ok('exact three context-only cache rows',cache==['P196.Agent1PeriodicEighteenReturn.RunAncestry','P196.Drafts.Agent106RunBirths.ModuleAttempt01','P196.Drafts.Agent106RunBirths.OverflowBirths'])
for m in cache:
    r=c['imports'][m]
    ok('no individual cache replay claim '+m,r['original_replay_key'] is None and r['original_context_record']['acceptance_kind']=='ORIGINAL_COMPILED_IMPORT_CACHE' and r['original_context_record']['original_compiled_cache_provenance']['individual_official_replay_claim'] is False)
target=c['target'];source=(BASE/'sources/Incoming10176SevenOneFourteenFuture.lean.txt').read_bytes();audit=(BASE/'audits/ImportedAudit.lean.txt').read_bytes()
ok('frozen target bytes',sha(source)==target['source_sha256']=='592c39be6f0c2b41ba94677fca68772a72d5075a3d0de87e84a10d74527cfb25' and len(source)==7636)
ok('frozen full2 audit',sha(audit)==target['audit_sha256']=='79d9dded5734ed2197639e43a8bb1cb7f50f6f2cce014778e2814c1a893d2724' and len(audit)==3281)
ok('actual target direct imports',policy.imports(source.decode())==target['imports'])
todo=list(target['imports']);seen=set()
while todo:
    m=todo.pop()
    if not m.startswith('P196.') or m in seen:continue
    ok('every reachable import exists '+m,m in c['imports'])
    seen.add(m);todo.extend(c['imports'][m]['imports'])
ok('closed exact27 graph no unused module',seen==set(c['imports']))
ok('stage target source and audit exact',source==(STAGED/'work'/(target['module'].replace('.','/')+'.lean')).read_bytes() and audit==(STAGED/'work/ImportedAudit.lean').read_bytes())
ok('no prematurely produced new object',not (STAGED/'work'/(target['module'].replace('.','/')+'.olean')).exists())
st=source.decode();au=audit.decode();examples=re.findall(r'\nexample\b(.*?):=',au,re.S)
ok('one full predicate plus two full theorem examples',len(examples)==3)
for i,name in enumerate(target['endpoints'],1):
    short=name.rsplit('.',1)[1]
    header=st.split('theorem '+short,1)[1].split(':=',1)[0]
    ok('complete intended type '+short,norm(header)==norm(examples[i]))
    ok('explicit imported axiom audit '+short,'#print axioms '+name in au)
for data in [st,au]:
    clean=policy.strip(data)
    ok('no forbidden source constructs',not list(policy.banned_matches(clean))+list(policy.meta_matches(clean)))
texts={n:(BASE/n).read_text() for n in ['prepare.py','run_gate.py','bootstrap_runtime.py','workflow.candidate.yml','successor_gate.py']}
for n in ['prepare.py','run_gate.py','bootstrap_runtime.py','successor_gate.py']:ast.parse(texts[n]);ok('parse controller '+n,True)
run=texts['run_gate.py'];boot=texts['bootstrap_runtime.py'];work=texts['workflow.candidate.yml'];helper=texts['successor_gate.py'];prep=texts['prepare.py']
ok('new stages exactly compile replay audit',re.findall(r"records\.append\(stage\('([^']+)'",run)==['compile','replay','audit'])
ok('strict compiler and actual root flags',all(s in run for s in ["'--root='+str(work)","'-DautoImplicit=false'","'-DElab.async=false'","'-DwarningAsError=true'","'-j1'"]))
ok('replay SAME module and explicit full audit',"[str(a.checker),'-v',module]" in run and "str(work/'ImportedAudit.olean'),str(audit)" in run and "h.parse_axioms" in run)
ok('same object frozen across latter stages',"snapshots[str(obj)]=object_hash" in run and "sha(obj.read_bytes())==object_hash" in run and "'input_object_sha256') == record.get('object_sha256')" in helper)
ok('all three proof stages jointly bounded',all(s in run for s in ["remaining=c['combined_native_budget_seconds']-(time.monotonic()-start)","assert remaining>0","h.SECONDS=max(1,math.floor(remaining))","h.MEMORY=c['memory_bytes']","os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})"]))
ok('native helper memory CPU and wall limits',all(s in helper for s in ['resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))','resource.setrlimit(resource.RLIMIT_CPU, (SECONDS, SECONDS))','process.wait(timeout=SECONDS)','os.killpg(process.pid, signal.SIGKILL)']))
ok('old input and runtime before after snapshots',all(s in run for s in ["snapshots.update(runtime['bound_runtime_files'])","old_state();h.check_snapshots(snapshots)","finally:","after_binding_error=repr(error)","result['status']=='ONE_MODULE_TWO_ENDPOINTS_STRICT_SAME_OBJECT_FULL_TYPE_PASS'"]))
ok('actual raw receipt precedes stage assertion',"save(args.output / 'evidence' / (stage + '.json'), record)" in helper and "require(record['status'] == 'PASS'" in helper)
ok('only permitted actual endpoint axioms',"ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}" in helper and "len(found) == len(expected) == len(parsed)" in helper and "set(parsed) == set(expected)" in helper)
ok('no local native activation',"""assert os.environ.get('GITHUB_ACTIONS')=='true'""" in run and "assert not before['local_data_only']" not in run and "and not before['local_data_only']" in run)
ok('immutable carrier parts verified before member use',"sha(b)==part['sha256']" in prep and "sha(data)==pin['sha256']" in prep and "sha(b)==loc['sha256']" in prep)
ok('bootstrap actual official source toolchain pinned',all(s in boot for s in ["assert commit==c['checker_commit']","assert sha(compiler.read_bytes())==c['compiler_sha256']","assert sha(shared.read_bytes())==c['lean_shared_sha256']","assert version==c['compiler_version']","'checker-clean'","'checker-after-clean'","source_hashes","'checker_sha256':sha(checker.read_bytes())"]))
ok('bootstrap separate bounded tooling commands',"timeout=600" in boot and "'p196_proof_compilations':0" in boot)
ok('workflow same finite branch group and failure upload',all(s in work for s in ['branches: [research/serotine10-prior10-nine-verify-20261224]','group: p196-r10-prior10-frozen-nine','cancel-in-progress: false','contents: read','if: always()','timeout-minutes: 45',CONTROL]))
remote=json.loads((BASE/'review-r17-remote-readback.json').read_text())
ok('five immutable critical remote byte readbacks',all(remote['byte_equal'].values()) and len(remote['byte_equal'])==5 and remote['source_commit']==SOURCE_COMMIT)
result={'status':'SOURCE_INPUT_RUNTIME_CONTROL_REVIEW_PASS','source_commit':SOURCE_COMMIT,'control_sha256':CONTROL,'actual_assertions':len(checks),'checks':checks,'target':target,'original_archives':original_archive_pins,'dependencies':details,'new_module_count':1,'new_endpoint_count':2,'new_proof_stage_count':3,'original_import_count':27,'native_invocations':0,'new_strict_compile_passed':False,'new_official_replay_passed':False,'new_full_type_audit_passed':False,'limits_scope':'1CPU/8GiB/1200s jointly for exactly three proof stages; official tooling bootstrap separately600s per recorded command within45min job','compiled_cache_rows_individually_replayed':False,'no_new_dependency_acceptance_claim':True}
(BASE/'review-r17-controller-input-runtime.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':result['status'],'actual_assertions':len(checks),'native_invocations':0,'source_commit':SOURCE_COMMIT,'control_sha256':CONTROL}))
