from pathlib import Path
import hashlib, io, json, sys, zipfile

def sha(data): return hashlib.sha256(data).hexdigest()
def member(z, suffix):
    names=[n for n in z.namelist() if n==suffix or n.endswith('/'+suffix)]
    assert len(names)==1,(suffix,names)
    return z.read(names[0])

c=json.loads(Path(sys.argv[1]).read_text())
raw=Path(sys.argv[2]).read_bytes()
assert sha(raw)==c['artifact_sha256']
z=zipfile.ZipFile(io.BytesIO(raw));assert z.testzip() is None
out=Path(c['repo_root'])/'research/checkpoints/serotine10-000-adjacent-20261224/integration'/('ci'+str(c['run_id']))
base=json.loads((out/'artifact-binding.json').read_text())
assert base['status']=='PASSED_EXACT_SOURCE_OBJECT_REPLAY_AND_IMPORTED_AUDIT'
expected=c['additional_prefix_dependency']
prefix='research/checkpoints/serotine10-000-adjacent-20261224/integration/residual-fourth/prefix-dependency/'
mb=member(z,prefix+'manifest.json');assert sha(mb)==expected['manifest_sha256']
m=json.loads(mb);package=out/'prefix-dependency';package.mkdir(exist_ok=True)
(package/'manifest.json').write_bytes(mb)
for k in ['module','source_sha256','object_sha256','trace_sha256','canonical_replay_key']:
    assert m[k]==expected[k],k
for name,row in m['files'].items():
    b=member(z,prefix+name);assert len(b)==row['bytes'] and sha(b)==row['sha256'],name
    dest=package/name;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(b)
az=(package/'accepted-prefix-products.zip').read_bytes()
assert sha(az)==m['archive_sha256']
pz=zipfile.ZipFile(io.BytesIO(az));assert pz.testzip() is None
assert set(pz.namelist())==set(m['product_files'])
for name,row in m['product_files'].items():
    b=pz.read(name);assert len(b)==row['bytes'] and sha(b)==row['sha256'],name
stem=m['module'].replace('.','/')
obj=pz.read('lean/.lake/build/lib/lean/'+stem+'.olean')
trace=pz.read('lean/.lake/build/lib/lean/'+stem+'.trace')
assert sha(m['toolchain'].encode()+obj+trace)==expected['canonical_replay_key']
a=json.loads((package/'original-receipts/dependency-acceptance.json').read_text())
assert a['prefix_key']==expected['canonical_replay_key']
assert set(a['observed_axioms']['DecimalPrefixObstruction.prefix_width_ge_five']) <= {'propext','Classical.choice','Quot.sound'}
for stage in ['build','official-replay','imported-audit']:
    rp=package/'original-receipts'/('prefix-object-recovery-'+stage+'.json')
    receipt=json.loads(rp.read_text());assert receipt['returncode']==0 and receipt['timeout'] is False
    assert sha((rp.with_suffix('.log')).read_bytes())==receipt['log_sha256']
phases={}
for phase,status in [('before','EXACT_ACCEPTED_DEPENDENCY_RESTORED'),('after','EXACT_ACCEPTED_DEPENDENCY_UNCHANGED')]:
    name='r17-prefix-dependency-'+phase+'.json';b=member(z,name);r=json.loads(b)
    (out/name).write_bytes(b)
    assert r['status']==status and r['source_commit']==c['source_commit']
    for k in ['module','source_sha256','object_sha256','trace_sha256','canonical_replay_key']:
        assert r[k]==expected[k],k
    assert r['product_files']==m['product_files'] and r['archive_sha256']==m['archive_sha256']
    assert r['native_commands']==0 and r['ledger_modified'] is False
    phases[phase]={'status':status,'sha256':sha(b)}
imports=json.loads((out/'original-dependency-bindings.json').read_text())
assert imports['records']['P196.Foundations.LychrelDigitSums']['canonical_replay_key']==m['foundation_replay_key']
result={'status':'EXACT_PREVIOUSLY_ACCEPTED_PREFIX_DEPENDENCY_REUSED','source_commit':c['source_commit'],'run_id':c['run_id'],'module':m['module'],'source_sha256':m['source_sha256'],'object_sha256':m['object_sha256'],'trace_sha256':m['trace_sha256'],'canonical_replay_key':m['canonical_replay_key'],'original_receipt_commit':m['original_receipt_commit'],'original_run_id':m['original_run_id'],'manifest_sha256':sha(mb),'phases':phases,'native_commands':0,'ledger_modified':False}
(out/'prefix-dependency-binding.json').write_text(json.dumps(result,indent=2)+'\n')
complete={'status':'PASSED_WITH_ALL_ORIGINAL_DEPENDENCIES_EXACTLY_BOUND','source_commit':c['source_commit'],'run_id':c['run_id'],'job_id':c['job_id'],'artifact_id':c['artifact_id'],'artifact_sha256':c['artifact_sha256'],'base_binding_sha256':sha((out/'artifact-binding.json').read_bytes()),'prefix_binding_sha256':sha((out/'prefix-dependency-binding.json').read_bytes()),'module_count':len(base['module_bindings']),'audited_endpoints':base['audited_endpoints'],'fresh_replays':base['fresh_kernel_replays'],'accepted_unchanged_replays':base['accepted_unchanged_replays'],'native_commands_by_binders':0,'main_activation':False}
(out/'complete-acceptance.json').write_text(json.dumps(complete,indent=2)+'\n')
report=json.loads((out/'official-report.json').read_text())
new='P196.Actual196NongrowthAdjacency.IncomingResidualFourth'
print(json.dumps({'complete':complete,'complete_sha256':sha((out/'complete-acceptance.json').read_bytes()),'report_sha256':base['report_sha256'],'new_module':base['module_bindings'][new],'new_audits':{k:v for k,v in report['endpoint_audits']['Actual196NongrowthAdjacency']['observed_axioms'].items() if k.startswith(new+'.')}},indent=2))
