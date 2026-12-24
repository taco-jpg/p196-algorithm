"""Export exact objects and current verifier evidence; never run Lean."""
import hashlib, json, os, shutil
from pathlib import Path

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p, default): return json.loads(p.read_text()) if p.is_file() else default

snapshot = Path('reports/research/FixedTraceK4Cut/source_manifest.json')
m = read(snapshot, {})
tmp = Path(os.environ['RUNNER_TEMP'])
out = tmp/'k4-verification-evidence'
(out/'evidence').mkdir(parents=True,exist_ok=True)
report = read(tmp/'k4-verification.json', {})
for name in ['k4-verification.json','k4-verification.log','k4-scope.json']:
    p = tmp/name
    if p.is_file(): shutil.copyfile(p,out/'evidence'/name)
ledger_path = Path('lean/.lake/kernel-replay-ok.json')
ledger = read(ledger_path,{})
if ledger_path.is_file(): shutil.copyfile(ledger_path,out/'evidence/kernel-replay-ok.json')
shutil.copyfile(snapshot,out/'source_manifest.json')
shutil.copyfile(Path('lean/lean-toolchain'),out/'lean-toolchain')
toolchain = Path('lean/lean-toolchain').read_text().strip()
accepted = report.get('phases',{}).get('kernel_replay',{}).get('accepted_module_keys',{})
expected = {x['module']:x for x in m['source_modules']+m['dependency_sources']}
records = {}
for module,item in expected.items():
    src=Path(item['path']); assert sha(src)==item['source_sha256'],module
    relative=Path(*module.split('.'))
    dst=out/'source'/relative.with_suffix('.lean'); dst.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(src,dst)
    imports=[dep for line in src.read_text().splitlines() if line.startswith('import ') for dep in line[7:].split()]
    entry={'source_sha256':sha(src),'imports':imports,'requested_in_current_gate':module in m['expected_modules'],
        'object_present':False,'current_report_and_ledger_match':False}
    base=Path('lean/.lake/build/lib/lean')/relative
    for ext in ['.olean','.ilean','.trace']:
        obj=Path(str(base)+ext)
        if obj.is_file():
            dst=out/'objects'/Path(str(relative)+ext); dst.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(obj,dst); entry[ext[1:]+'_sha256']=sha(obj); entry[ext[1:]+'_bytes']=obj.stat().st_size
    obj=Path(str(base)+'.olean')
    if obj.is_file():
        entry['object_present']=True
        key=hashlib.sha256(toolchain.encode()); key.update(obj.read_bytes())
        trace=Path(str(base)+'.trace')
        if trace.is_file(): key.update(trace.read_bytes())
        key=key.hexdigest(); entry['actual_replay_key']=key
        entry['ledger_key']=ledger.get(module); entry['current_report_accepted_key']=accepted.get(module)
        entry['current_report_and_ledger_match']=ledger.get(module)==key and accepted.get(module)==key
    records[module]=entry
for module,entry in records.items():
    direct=[dep for dep in entry['imports'] if dep.startswith('P196.')]
    assert all(dep in records for dep in direct),(module,direct)
    entry['p196_import_hashes']={dep:{'source_sha256':records[dep]['source_sha256'],
        'olean_sha256':records[dep].get('olean_sha256'),
        'current_report_and_ledger_match':records[dep]['current_report_and_ledger_match']} for dep in direct}
    entry['stdlib_imports_bound_to_pinned_toolchain']=[dep for dep in entry['imports'] if not dep.startswith('P196.')]
requested={mod:records[mod] for mod in m['expected_modules']}
result={'status':'EXACT_OBJECTS_AND_CURRENT_VERIFICATION_EVIDENCE_EXPORTED',
    'source_commit':os.environ['GITHUB_SHA'],'run_id':int(os.environ['GITHUB_RUN_ID']),
    'run_attempt':int(os.environ['GITHUB_RUN_ATTEMPT']),'gate_status':report.get('status','report_missing'),
    'gate_mode':report.get('mode'),'base':m['base_commit'],'toolchain':toolchain,
    'source_manifest_sha256':sha(snapshot),'requested_module_count':len(requested),
    'requested_object_count':sum(x['object_present'] for x in requested.values()),
    'requested_current_report_and_ledger_match_count':sum(x['current_report_and_ledger_match'] for x in requested.values()),
    'exported_dependency_and_source_count':len(records),'modules':records,
    'collector_compiler_invocations':0,'collector_kernel_replay_invocations':0,'new_mathematical_verdict_from_export':False,
    'note':'Missing objects and missing replay evidence remain explicit. Existing prefix dependency objects are not claimed freshly replayed by this gate.',
    'files':{str(p.relative_to(out)):sha(p) for p in sorted(out.rglob('*')) if p.is_file()}}
(out/'OBJECTS_AND_EVIDENCE.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['gate_status','requested_module_count','requested_object_count',
    'requested_current_report_and_ledger_match_count','collector_compiler_invocations','collector_kernel_replay_invocations']},indent=2))
