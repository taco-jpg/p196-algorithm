from pathlib import Path
import ast, datetime, hashlib, json, tarfile
B=Path('/workspace/scratch/4b38b451f007/nonfull_b_backward_boundary_repair_v2')
O=Path('/workspace/scratch/4b38b451f007/nonfull_b_backward_boundary_release_v1/gate')
G=B/'gate'
H=lambda b:hashlib.sha256(b).hexdigest()
J=lambda p:json.loads(p.read_text())
p=J(G/'pins.json'); old=J(O/'pins.json')
assert p['preparation_hold'] is True
assert H((G/'runner.py').read_bytes())=='902a4eafdccde97ac5fd4d4d251ef3c1379fb64d758e574d2e09e72fb583d724'
assert H((G/'boundary_continuation.py').read_bytes())=='1389b8b7828520f0ed6e30120b377f54ff3764aa0507aaa093578286bdb14f26'
assert len(p['modules'])==15 and sum(len(r['audited_endpoints']) for r in p['modules'])==35
changes=[]
for path,want in old['prepared_files'].items():
    before=(O/path).read_bytes(); after=(G/path).read_bytes()
    assert H(before)==want
    if before!=after: changes.append(path)
assert sorted(changes)==['runner.py','sources/P196Research13/BThirteenthBackwardBoundarySpec.lean.txt']
for path,want in p['prepared_files'].items():
    assert H((G/path).read_bytes())==want,path
assert len(p['prepared_files'])==385
for i,(a,b) in enumerate(zip(old['modules'],p['modules'])):
    x=dict(a)
    if i==0:
        s=(G/b['source_file']).read_bytes()
        x.update(source_sha256=H(s),source_bytes=len(s))
        assert x['source_sha256']=='eed14b0538d7d8a645607db75e6d7970fa16b6848cf35b505ff95747f95a464a'
    assert x==b
    assert (O/a['audit_file']).read_bytes()==(G/b['audit_file']).read_bytes()
keys=['dependencies','dependency_count','accepted_research_modules','accepted_research_artifacts',
'accepted_phase_modules','accepted_phase_artifact','accepted_phase_temporal_carrier',
'accepted_sharp_guard_module','accepted_sharp_guard_artifact','accepted_fourteenth_prefix_modules',
'accepted_fourteenth_prefix_artifact','accepted_A6','accepted_Gate12','accepted_Gate5',
'runtime','toolchain','resource_limits','allowed_axioms','claims','module_count',
'original_job_provenance_only_dependencies','original_job_provenance_compatibility']
for k in keys: assert p[k]==old[k],k
def definitions(path):
    t=ast.parse(path.read_text())
    gate=next(x for x in t.body if isinstance(x,ast.ClassDef) and x.name=='Gate')
    return {x.name:ast.dump(x,include_attributes=False) for x in gate.body if isinstance(x,(ast.FunctionDef,ast.AsyncFunctionDef))},{x.name:ast.dump(x,include_attributes=False) for x in t.body if isinstance(x,(ast.FunctionDef,ast.AsyncFunctionDef))}
a,af=definitions(O/'runner.py'); b,bf=definitions(G/'runner.py')
assert set(a)==set(b)
assert [k for k in a if a[k]!=b[k]]==['preflight']
assert af==bf
assert a['verify_candidates']==b['verify_candidates']
pkg=J(B/'ci/package_receipt.json'); manifest=J(B/'ci/MANIFEST.json')
assert H((B/'packet.tar.gz').read_bytes())==pkg['archive_sha256']=='a99a2133b7345c9718b3203bd295768b6e9924a35b9fa372df15732c7e397f6c'
assert H((B/'ci/MANIFEST.json').read_bytes())==pkg['manifest_sha256']
with tarfile.open(B/'packet.tar.gz','r:gz') as archive:
    members=archive.getmembers()
    assert len(members)==387
    assert all(m.isfile() and m.name not in ('','.') and not m.name.startswith('/') and '..' not in Path(m.name).parts for m in members)
    assert len({m.name for m in members})==len(members)
    contents={m.name:archive.extractfile(m).read() for m in members}
    assert {r['path'] for r in manifest['files']} | {'MANIFEST.json'} == set(contents)
    assert len(manifest['files']) == 386
    assert contents['MANIFEST.json'] == (B/'ci/MANIFEST.json').read_bytes()
    for row in manifest['files']:
        data=contents[row['path']]
        assert len(data)==row['bytes'] and H(data)==row['sha256'],row['path']
    assert contents['pins.json']==(G/'pins.json').read_bytes()
    for path in p['prepared_files']: assert contents[path]==(G/path).read_bytes(),path
receipt=J(B/'ci/archive_preflight/receipt.json')
execution=J(B/'ci/archive_preflight_execution.json')
assert execution['exit']==0 and execution['proof_native_processes']==0
assert receipt['native_processes_started']==0 and receipt['exact_transitive_dependency_count']==186
assert receipt['prior_boundary_failure_preserved'] is True
assert receipt['original_boundary_failed_modules_reused']==0
assert receipt['original_boundary_native_stages_reused']==0
out={'status':'ROOT_CONTINUATION_SOURCE_AND_ARCHIVE_REVIEW_PASS_NATIVE_PENDING',
'at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
'runner_sha256':H((G/'runner.py').read_bytes()),'helper_sha256':H((G/'boundary_continuation.py').read_bytes()),
'pins_sha256':H((G/'pins.json').read_bytes()),'archive_sha256':pkg['archive_sha256'],
'archive_members_verified':387,'prepared_files_verified':385,'new_targets':15,'full_type_endpoints':35,
'unchanged_accepted_dependencies':186,'changed_original_files':changes,
'unchanged_gate_methods':sorted(k for k in a if a[k]==b[k]),'unchanged_top_level_functions':sorted(af),
'complete_native_target_loop_unchanged':True,'source_7_types_unchanged':True,'all35audit_bodies_unchanged':True,
'actual_fresh_archive_preflight_exit':execution['exit'],'actual_original_failed_run':51712209722,
'failed_objects_reused':0,'new_native_processes':0,'P196_verdict':'UNRESOLVED',
'manual_review':['Entire new failure-binding helper inspected; it binds raw source, receipt, run/job/artifact metadata and exact original strict command.',
'Raw compiler diagnostic independently read and exact two proof edits independently verified; full original seven-type audit unchanged.',
'Runner diff adds only new failure binding, fixed repair schema and workflow name; complete strict native stage loop and acceptance checks are identical.']}
Path('/tmp/p196-root13-boundary-v2-control-review.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'review_sha256':H(Path('/tmp/p196-root13-boundary-v2-control-review.json').read_bytes()),'counts':[387,385,15,35,186],'native_processes':0}))
