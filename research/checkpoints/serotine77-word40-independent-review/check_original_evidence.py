from pathlib import Path
import hashlib, json, re

ROOT = Path(__file__).resolve().parent
ART = ROOT / 'original-artifact'
checks = []
def sha(data):
    return hashlib.sha256(data).hexdigest()
def check(name, value, detail=None):
    checks.append({'check': name, 'passed': bool(value), 'detail': detail})
    if not value:
        raise AssertionError(name)
def read_json(name):
    return json.loads((ART / name).read_text())
def axioms(text):
    return [(n, [x.strip() for x in a.split(',') if x.strip()])
            for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)]

archive = ROOT / 'P196_Word40_Original_Failure_51667777737.zip'
check('original archive exact bytes', archive.stat().st_size == 8763842)
check('original archive exact sha256', sha(archive.read_bytes()) == 'f8ddf2fa7516b4a256b57b501f19cefa0d689573d2b043158e239e985f1b6567')
manifest = read_json('manifest.json')
result = read_json('result.json')
start = read_json('start.json')
check('original source commit preserved', result['carrier_commit'] == start['carrier_commit'] == '1d0ecb7a8bf3e6c5631b97e5eb3b858a16c6e674')
check('original run preserved', start['run_id'] == '51667777737')
check('original failed status preserved', result['status'] == 'FAILED_OR_INCOMPLETE' and result['failure'] == 'Actual native stage failed: imported-audit')
check('original canonical integration false', result['canonical_integration'] is False)
check('original native stage count thirteen', result['native_processes_started'] == result['stages'] == 13)
check('original dependency executions zero', result['dependency_compilations'] == result['dependency_replays'] == 0)
check('actual manifest hash', sha((ART/'manifest.json').read_bytes()) == result['manifest_sha256'] == start['manifest_sha256'])

source_hashes = {}
object_hashes = {}
inventory = []
for p in sorted(ART.rglob('*')):
    if not p.is_file():
        continue
    name = p.relative_to(ART).as_posix()
    b = p.read_bytes()
    inventory.append({'path': name, 'bytes': len(b), 'sha256': sha(b)})
    if name.startswith('sources/') and name.endswith('.lean.txt'):
        source_hashes[name[len('sources/'):-len('.lean.txt')].replace('/','.')] = sha(b)
    if name.startswith('objects/') and name.endswith('.olean'):
        object_hashes[name[len('objects/'):-len('.olean')].replace('/','.')] = sha(b)
check('all13 original source/object pairs present', len(source_hashes) == len(object_hashes) == 13 and set(source_hashes) == set(object_hashes))
check('all target object bytes bind result', all(object_hashes[n] == h for n,h in result['target_objects'].items()))
check('all nine original dependency objects bind result', len(result['dependency_objects']) == 9 and all(object_hashes[n] == h for n,h in result['dependency_objects'].items()))

allowed = {'propext', 'Classical.choice', 'Quot.sound'}
groups = [('Support',11),('WordScans',9),('WordStep',11),('WordHorizon',9)]
modules = []
all_endpoints = []
all_stage_rows = []
for index,(short,count) in enumerate(groups,1):
    module = 'P196.K1WindowRetention.' + short
    stem = f'{index:02d}'
    acceptance = read_json(stem+'-module-acceptance.json')
    check(module+' original acceptance marker', acceptance['status'] == 'FULLY_ACCEPTED_MODULE' and acceptance['module'] == module)
    check(module+' exact source', source_hashes[module] == acceptance['source_sha256'])
    check(module+' exact object', object_hashes[module] == acceptance['object_sha256'])
    check(module+' original declared endpoint count', len(acceptance['endpoints']) == count)
    check(module+' actual source equals independent type-ledger input', (ART/('sources/'+module.replace('.','/')+'.lean.txt')).read_bytes() == (ROOT/('sources/'+module.replace('.','/')+'.lean.txt')).read_bytes())
    check(module+' complete prior object bindings', all(object_hashes[n] == h for n,h in acceptance['dependency_object_bindings'].items()))
    audit_text = (ART/f'ImportedAudit{stem}.lean.txt').read_text()
    check(module+' original individual audit source bound', sha(audit_text.encode()) == acceptance['audit_source_sha256'])
    audit_log = (ART/f'logs/{stem}-imported-audit.log').read_text()
    observed = axioms(audit_log)
    check(module+' complete individual axiom order', [n for n,a in observed] == acceptance['endpoints'])
    check(module+' complete recorded axiom map', dict(observed) == acceptance['observed_axioms'])
    check(module+' original axioms only standard three', all(set(a) <= allowed for n,a in observed))
    check(module+' no individual audit error or warning', not re.search(r'(^|\n).*?(?:error:|warning:|sorryAx)',audit_log))
    check(module+' literal individual check order', re.findall(r'^#check @?([\w.]+)',audit_text,re.M) == acceptance['endpoints'])
    check(module+' literal individual axiom order', re.findall(r'^#print axioms ([\w.]+)',audit_text,re.M) == acceptance['endpoints'])
    for stage in ['compile','replay','imported-audit']:
        name = stem+'-'+stage+'.json'
        receipt = read_json(name)
        log_name = 'logs/'+stem+'-'+stage+'.log'
        log = (ART/log_name).read_bytes()
        check(name+' actual success', receipt['exit_code'] == 0 and receipt['status'] == 'PASSED' and not receipt['timed_out'])
        check(name+' raw receipt bound', sha((ART/name).read_bytes()) == acceptance['receipts'][stage]['sha256'])
        check(name+' raw log bound', sha(log) == receipt['log_sha256'])
        check(name+' actual module', receipt['module'] == module)
        check(name+' original policy', receipt['policy']['memory_bytes'] == 2147483648 and receipt['policy']['stage_wall_seconds'] == 30 and receipt['policy']['threads'] == 1 and set(receipt['policy']['allowed_axioms']) == allowed)
        check(name+' every source pin exact', receipt['source_hashes'] == source_hashes)
        check(name+' every visible prior object exact', all(object_hashes[n] == h for n,h in receipt['prior_objects'].items()))
        cmd = receipt['command']
        if stage != 'replay':
            check(name+' strict Lean flags unchanged', all(x in cmd for x in ['-j1','-s65536','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true']))
            check(name+' actual Lean executable', cmd[0].endswith('/toolchain/bin/lean'))
        else:
            check(name+' actual official checker command', cmd[0].endswith('/checker/.lake/build/bin/lean4checker') and cmd[-2:] == ['--verbose',module])
            check(name+' actual replay module log', log.decode().strip() == 'replaying '+module)
        if stage == 'compile':
            check(name+' produced same object', receipt['produced_object_sha256'] == object_hashes[module])
            check(name+' original source/output names', '-o' in cmd and cmd[cmd.index('-o')+1] == module.replace('.','/')+'.olean' and cmd[-1] == module.replace('.','/')+'.lean')
        else:
            check(name+' same compiled object in reuse map', receipt['prior_objects'][module] == object_hashes[module])
        all_stage_rows.append({'path': name, 'sha256': sha((ART/name).read_bytes()), 'log_path': log_name, 'log_sha256': sha(log), 'command': cmd, 'exit_code': receipt['exit_code'], 'seconds': receipt['seconds'], 'module': module, 'source_sha256': source_hashes[module], 'object_sha256': object_hashes[module]})
    all_endpoints.extend(acceptance['endpoints'])
    modules.append({'module':module,'source_sha256':source_hashes[module], 'source_bytes':(ART/('sources/'+module.replace('.','/')+'.lean.txt')).stat().st_size, 'object_sha256':object_hashes[module], 'object_bytes':(ART/('objects/'+module.replace('.','/')+'.olean')).stat().st_size, 'endpoints':acceptance['endpoints'], 'observed_axioms':acceptance['observed_axioms']})

final = read_json('imported-audit.json')
final_log = (ART/'logs/imported-audit.log').read_text()
original_audit = (ART/'WordImportedTypeAudit.lean.txt').read_bytes()
executed_audit = (ART/'ImportedAudit.lean.txt').read_bytes()
binding = read_json('audit-contract-binding.json')
check('final failed audit exit1', final['exit_code'] == 1 and final['status'] == 'FAILED_OR_INCOMPLETE' and not final['timed_out'])
check('final failed audit raw log binding', sha(final_log.encode()) == final['log_sha256'])
check('final failed audit all13 source bindings', final['source_hashes'] == source_hashes)
check('final failed audit all13 same objects', final['prior_objects'] == object_hashes)
check('final failed audit strict flags', all(x in final['command'] for x in ['-j1','-s65536','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true']))
check('original audit equals independent type input', original_audit == (ROOT/'WordImportedTypeAudit.lean.txt').read_bytes())
check('original audit binding SHA', sha(original_audit) == binding['original_source_sha256'] == '8e8793f1919810476d9db0489ff226451bdc45f0e50123f8b77f24c9c2fe931d')
check('original executed audit SHA', sha(executed_audit) == binding['executed_source_sha256'] == '40dffb200e0742be1c25b7d1bfb2a698f0579acd7b99ce02650b9d5bf2d5331e')
check('all40 original executed checks', re.findall(r'^#check @?([\w.]+)',executed_audit.decode(),re.M) == all_endpoints)
check('all40 original executed axiom queries', re.findall(r'^#print axioms ([\w.]+)',executed_audit.decode(),re.M) == all_endpoints)
errors = [x for x in final_log.splitlines() if 'error:' in x]
check('exactly120 actual unused binder errors', len(errors) == 120 and all("error: unused variable" in x for x in errors))
check('no other actual error lines', not [x for x in errors if 'unused variable' not in x])
check('final failed audit still printed all40 standard axiom records', [n for n,a in axioms(final_log)] == all_endpoints and all(set(a) <= allowed for n,a in axioms(final_log)))

review = {'status':'PASS_ORIGINAL12_SUCCESS_RECEIPTS_AND_FAILED40_DIAGNOSTIC_INTAKE', 'reviewer':'Serotine77', 'original_run':51667777737, 'original_job':159712362464, 'original_source_commit':result['carrier_commit'], 'original_artifact':{'artifact_id':17801671683,'bytes':archive.stat().st_size,'sha256':sha(archive.read_bytes()),'member_count':len(inventory)}, 'check_count':len(checks), 'checks':checks, 'modules':modules, 'successful_original_stages':all_stage_rows, 'failed_final_audit':{'path':'imported-audit.json','sha256':sha((ART/'imported-audit.json').read_bytes()),'log_path':'logs/imported-audit.log','log_sha256':sha(final_log.encode()),'exit_code':1,'unused_binder_error_count':120,'status_retained':'FAILED_OR_INCOMPLETE'}, 'all_original_13_source_sha256':source_hashes,'all_original_13_object_sha256':object_hashes,'inventory':inventory, 'new_native_calls':0,'new_acceptance_claim':False,'needed_fresh_scope':'One corrected final explicit40 imported-type audit only; do not recompile/replay four original accepted modules or repeat individual audits.', 'historical_wordstep_author_pin':'4747ea98eb3a1b64ca8f6c8b12a0b0f5886db8cc42ae502b1a399a3dc6def61f', 'actual_wordstep_source_pin':source_hashes['P196.K1WindowRetention.WordStep'], 'canonical_integration':False}
(ROOT/'original_evidence_review.json').write_text(json.dumps(review,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':review['status'],'checks':len(checks),'original_successes':len(all_stage_rows),'target_objects':[{'module':m['module'],'sha256':m['object_sha256'],'bytes':m['object_bytes']} for m in modules],'original_final_audit_exit':1,'new_native_calls':0},indent=2))
