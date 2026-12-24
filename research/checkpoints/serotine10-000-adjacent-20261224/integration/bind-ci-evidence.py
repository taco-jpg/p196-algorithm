#!/usr/bin/env python3
"""Bind original CI artifacts to pinned sources and official accepted keys; no native calls."""
from pathlib import Path
import hashlib, io, json, sys, zipfile

def sha(b): return hashlib.sha256(b).hexdigest()
def write_json(p, x): p.write_text(json.dumps(x, indent=2, sort_keys=True) + '\n')
def member(z, suffix, required=True):
    names = [n for n in z.namelist() if n == suffix or n.endswith('/' + suffix)]
    if not names and not required: return None
    assert len(names) == 1, (suffix, names)
    return names[0]
def get(z, suffix, required=True):
    n = member(z, suffix, required)
    return None if n is None else z.read(n)

c = json.loads(Path(sys.argv[1]).read_text())
repo = Path(c['repo_root'])
packet = repo / 'research/checkpoints/serotine10-000-adjacent-20261224'
out = packet / 'integration' / ('ci' + str(c['run_id']))
out.mkdir(parents=True, exist_ok=True)
raw = Path(sys.argv[2]).read_bytes()
assert sha(raw) == c['artifact_sha256']
(out / 'original-ci-artifact.zip').write_bytes(raw)
z = zipfile.ZipFile(io.BytesIO(raw)); assert z.testzip() is None
for old, new in [('r17-adjacency-verification.json','official-report.json'),('r17-adjacency-verification.log','official-verifier.log'),('r17-full-lake-build.log','full-lake-build.log'),('r17-lake-build-invocations.jsonl','lake-build-invocations.jsonl'),('r17-original-dependency-bindings.json','original-dependency-bindings.json'),('r17-original-dependency-products.zip','original-dependency-products.zip')]:
    b = get(z,old,required=False)
    if b is not None: (out/new).write_bytes(b)
r = json.loads((out/'official-report.json').read_text())
assert r['source_commit'] == c['source_commit'] and r['base'] == c['base']
result = {k:c[k] for k in ['source_commit','base','run_id','job_id','artifact_id','artifact_sha256']}
result.update(report_sha256=sha((out/'official-report.json').read_bytes()),full_build=False,main_activation=False,native_commands_in_binder=0)
if r['status'] != 'passed':
    result.update(status='ACTUAL_GATE_FAILED_NO_ACCEPTANCE',errors=r.get('errors',[]),phases=r.get('phases',{}))
    write_json(out/'attempt-binding.json',result)
    print(json.dumps({'status':result['status'],'errors':result['errors'],'out':str(out)})); sys.exit(0)
assert set(r['allowed_axioms']) == {'propext','Classical.choice','Quot.sound'}
assert r['verification_script_sha256'] == '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9'
assert r['toolchain'] == 'leanprover/lean4:v4.19.0'
assert r['compiler_version'].startswith('Lean (version 4.19.0,') and not r['errors']
assert all(r['phases'][p]['status']=='passed' for p in ['rules','build','kernel_replay','axioms'])
assert r['phases']['build']['returncode']==0 and r['phases']['build']['selected_module_count']==len(c['modules'])
kr = r['phases']['kernel_replay']
assert kr['incomplete_count']==0 and not kr['errors']
assert set(kr['accepted_module_keys'])==set(c['modules'])
aud = r['endpoint_audits']['Actual196NongrowthAdjacency']; expected=set(c['endpoints'])
assert len(expected)==c['endpoint_count'] and set(aud['requested'])==expected and set(aud['observed_axioms'])==expected
assert all(set(x)<={'propext','Classical.choice','Quot.sound'} for x in aud['observed_axioms'].values())
assert r['phases']['axioms']['endpoint_entries_checked']==c['endpoint_count']
assert sha(get(z,'lean/registry.d/Actual196NongrowthAdjacency.json'))==c['registry_sha256']
priorpath=packet/c['prior_binding']; prior=json.loads(priorpath.read_text())['module_bindings']
priorreport=json.loads((priorpath.parent/'official-report.json').read_text())
assert r['verification_support_sha256']==priorreport['verification_support_sha256']
rows={}
for module,want in c['modules'].items():
    stem=module.replace('.','/'); sn=member(z,'lean/'+stem+'.lean'); on=member(z,'lean/.lake/build/lib/lean/'+stem+'.olean'); tn=member(z,'lean/.lake/build/lib/lean/'+stem+'.trace')
    source,obj,trace=(z.read(n) for n in [sn,on,tn]); key=sha(r['toolchain'].encode()+obj+trace)
    assert sha(source)==want['source_sha256']==r['source_modules_sha256'][module],module
    assert key==kr['accepted_module_keys'][module],module
    if module in prior:
        assert sha(obj)==prior[module]['object_sha256'] and key==prior[module]['canonical_replay_key'],module
    if module in c.get('standalone_objects',{}): assert sha(obj)==c['standalone_objects'][module],module
    rows[module]={'source_sha256':sha(source),'object_sha256':sha(obj),'trace_sha256':sha(trace),'canonical_replay_key':key,'archive_source':sn,'archive_object':on,'archive_trace':tn,'fresh_replay':module not in prior}
dp=out/'original-dependency-bindings.json'
if not dp.exists() or json.loads(dp.read_text())['status']!='passed':
    result.update(status='OFFICIAL_GATE_PASSED_ORIGINAL_IMPORT_BINDING_PENDING',module_bindings=rows)
    write_json(out/'artifact-binding.json',result);print(json.dumps({'status':result['status'],'out':str(out)}));sys.exit(0)
d=json.loads(dp.read_text()); db=(out/'original-dependency-products.zip').read_bytes(); dz=zipfile.ZipFile(io.BytesIO(db))
assert sha(db)==d['archive_sha256'] and dz.testzip() is None
assert d['source_commit']==c['source_commit'] and d['native_commands_performed_by_this_check']==0 and d['ledger_modified'] is False
assert set(d['records'])==set(c['original_dependencies'])
for module,want in c['original_dependencies'].items():
    row=d['records'][module];stem=module.replace('.','/');source=get(dz,'lean/'+stem+'.lean');obj=get(dz,'lean/.lake/build/lib/lean/'+stem+'.olean');trace=get(dz,'lean/.lake/build/lib/lean/'+stem+'.trace')
    assert sha(source)==want['source_sha256']==row['source_sha256']
    assert sha(obj)==row['object_sha256'] and sha(trace)==row['trace_sha256']
    assert sha(r['toolchain'].encode()+obj+trace)==row['canonical_replay_key']
    assert row['original_accepted_replay_key']==want['original_accepted_replay_key']
    assert row['accepted'] and (row['matches_original_full_report'] or row['matches_restored_canonical_ledger'])
    if row['matches_original_full_report']: assert row['canonical_replay_key']==want['original_accepted_replay_key']
result.update(status='PASSED_EXACT_SOURCE_OBJECT_REPLAY_AND_IMPORTED_AUDIT',module_bindings=rows,original_dependency_bindings_sha256=sha(dp.read_bytes()),fresh_kernel_replays=kr['requested_replay_count'],accepted_unchanged_replays=kr['accepted_unchanged_count'],audited_endpoints=c['endpoint_count'],old_import_count=len(d['records']))
write_json(out/'artifact-binding.json',result)
write_json(out/'receipt_manifest.json',{'status':result['status'],'source_commit':c['source_commit'],'files':{str(f.relative_to(out)):{'sha256':sha(f.read_bytes()),'bytes':f.stat().st_size} for f in out.rglob('*') if f.is_file() and f.name!='receipt_manifest.json'}})
print(json.dumps({'status':result['status'],'modules':len(rows),'endpoints':c['endpoint_count'],'fresh_replays':kr['requested_replay_count'],'old_imports':len(d['records']),'out':str(out)}))
