from pathlib import Path
import ast,hashlib,json,tarfile,datetime
held=Path('/workspace/scratch/4b38b451f007/nonfull_b_backward_boundary_repair_v2')
released=Path('/workspace/scratch/4b38b451f007/nonfull_b_backward_boundary_repair_release_v2')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
h=json.loads((held/'gate/pins.json').read_text());r=json.loads((released/'gate/pins.json').read_text())
assert h['preparation_hold'] is True and r['preparation_hold'] is False
h['preparation_hold']=False;assert h==r
assert sha(released/'gate/pins.json')=='2f93756f52d8f66f7d919d2981c9175bebd38e55135c8bbe6c79bc99cdd81289'
for path,digest in r['prepared_files'].items():
 assert (held/'gate'/path).read_bytes()==(released/'gate'/path).read_bytes()
 assert sha(released/'gate'/path)==digest
assert len(r['prepared_files'])==385
manifest=json.loads((released/'ci/MANIFEST.json').read_text())
assert sha(released/'ci/MANIFEST.json')=='a1ff32631684a589dcee82306bef7712ae771b56d474828173ef4418be844833'
assert sha(released/'packet.tar.gz')=='bec754201a0382c758ed7160b6140f033e39ef0001bf47306128f7665f2bcb11'
with tarfile.open(released/'packet.tar.gz','r:gz') as a:
 members=a.getmembers();assert len(members)==387
 assert all(x.isfile() for x in members)
 contents={x.name:a.extractfile(x).read() for x in members}
 assert len(contents)==387
 assert {x['path'] for x in manifest['files']}|{'MANIFEST.json'}==set(contents)
 for x in manifest['files']:
  b=contents[x['path']];assert len(b)==x['bytes'] and hashlib.sha256(b).hexdigest()==x['sha256']
 for path in r['prepared_files']:assert contents[path]==(released/'gate'/path).read_bytes()
 assert contents['pins.json']==(released/'gate/pins.json').read_bytes()
yaml=released/'ci/serotine13-backward-boundary-repair-v2.yml'
assert sha(yaml)=='66c114a36f98aa50bbb864275f9bd72397e8f5b8cd6f7d717afc6eb2660c04ee'
s=yaml.read_text();start=s.index('          import hashlib, json, os, tarfile');end=s.index('          PY_PACKET',start)
code='\n'.join(x[10:] for x in s[start:end].splitlines());t=ast.parse(code)
constants=[n.value for n in ast.walk(t) if isinstance(n,ast.Constant) and isinstance(n.value,str)]
assert [ord(c) for c in next(x for x in constants if '\n' in x)]==[10]
assert [ord(c) for c in next(x for x in constants if '\\' in x)]==[92]
assert r['workflow_ref']=='refs/heads/research/serotine13-nonfull-b-verify-20261224'
assert 'cancel-in-progress: false' in s and 'if: always()' in s
assert 'expected_archive_sha256\': \''+sha(released/'packet.tar.gz') in s
e=json.loads((released/'ci/archive_preflight_execution.json').read_text())
q=json.loads((released/'ci/archive_preflight/receipt.json').read_text())
assert e['exit']==0 and e['proof_native_processes']==q['native_processes_started']==0
assert q['exact_transitive_dependency_count']==186 and q['prior_boundary_failure_preserved']
out={'status':'ROOT_HOLD_ONLY_RELEASE_REVIEW_PASSED_NATIVE_PENDING','at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'pins_sha256':sha(released/'gate/pins.json'),'archive_sha256':sha(released/'packet.tar.gz'),'manifest_sha256':sha(released/'ci/MANIFEST.json'),'workflow_sha256':sha(yaml),'unchanged_inputs':385,'archive_members':387,'modules':15,'full_type_endpoints':35,'accepted_dependencies':186,'changed_pin_fields':['preparation_hold'],'actual_archive_preflight_exit':e['exit'],'native_processes':0,'root_yaml_interpretation_correction':'Initial nested repr display was misinterpreted. Actual independently verified AST constants have length1 and codepoints10/92; original workflow bytes are correct and unchanged.','acceptance':'No new module accepted before real strict compile, SAME-object replay and full audit.'}
p=Path('/tmp/p196-root13-boundary-v2-release-review.json');p.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'sha256':sha(p)}))
