from pathlib import Path
import hashlib,json,tarfile
p=Path(__file__).resolve().parents[1];held=p.parent/'nonfull_b_backward_boundary_v1'
sha=lambda b:hashlib.sha256(b).hexdigest()
old=json.loads((held/'gate/pins.json').read_text());new=json.loads((p/'gate/pins.json').read_text())
assert old['preparation_hold'] is True and new['preparation_hold'] is False
assert dict(old,preparation_hold=False)==new
assert sha((p/'gate/pins.json').read_bytes())=='d5f36cb8c5718e6cc72d8bebc9a5c8f2b3e87d14e354a92c59f394202a30a13e'
assert new['prepared_files']==old['prepared_files'] and len(new['prepared_files'])==353
for path,h in new['prepared_files'].items():
    assert (p/'gate'/path).read_bytes()==(held/'gate'/path).read_bytes()
    assert sha((p/'gate'/path).read_bytes())==h
archive=p/'packet.tar.gz';manifest=p/'ci/MANIFEST.json'
assert archive.stat().st_size==1156449
assert sha(archive.read_bytes())=='e1e4565138ef3b36780fec4edc6393d27e79555013e1a87d9033ca14092e6378'
assert sha(manifest.read_bytes())=='3ffce1530d424ff4ebd326019f5d56efc11123ad07590f92b5098b3cb296414b'
m=json.loads(manifest.read_text())
with tarfile.open(archive,'r:gz') as t:
    members=t.getmembers();assert len(members)==len({x.name for x in members})==355
    assert all(x.isfile() and not Path(x.name).is_absolute() and '..' not in Path(x.name).parts for x in members)
    assert {x.name for x in members}=={r['path'] for r in m['files']}|{'MANIFEST.json'}
    for row in m['files']:
        b=t.extractfile(row['path']).read()
        assert sha(b)==row['sha256'] and len(b)==row['bytes']
        assert b==(p/'gate'/row['path']).read_bytes()==(p/'archive_packet'/row['path']).read_bytes()
    assert t.extractfile('MANIFEST.json').read()==manifest.read_bytes()
expected=(held/'ci/serotine13-backward-boundary-v1.yml').read_text().replace('8eddcf2a4ca1c76d174e4052448ccfd8b44be8bc9c7a5ad53819d4bdcbba0780','e1e4565138ef3b36780fec4edc6393d27e79555013e1a87d9033ca14092e6378').replace('3a13147741db9d7774ba23fd09864743897cc10ee475ce848650b8f7e5227e13','3ffce1530d424ff4ebd326019f5d56efc11123ad07590f92b5098b3cb296414b').replace('1156452','1156449')
assert expected==(p/'ci/serotine13-backward-boundary-v1.yml').read_text()
assert sha(expected.encode())=='92b9df844029135d1a38dafb2843a727063d8a212f0420018c9743fd82b62d4a'
e=json.loads((p/'ci/archive_preflight_execution.json').read_text());r=json.loads((p/'ci/archive_preflight/receipt.json').read_text())
assert e['exit']==0 and e['proof_native_processes']==0 and '--validate-only' in e['command']
assert r['status']=='SOURCE_PREFLIGHT_ONLY_NO_NATIVE' and r['preparation_hold'] is False
assert r['native_processes_started']==0 and r['exact_transitive_dependency_count']==186
assert r['candidate_module_count']==15 and r['audited_declaration_count']==35
out={'status':'FIFTEEN_MODULE_HOLD_ONLY_RELEASE_REVIEW_PASSED','only_pin_change':'preparation_hold true to false','unchanged_prepared_inputs':353,'archive_members_checked':355,'actual_fresh_archive_preflight_exit':0,'candidate_modules':15,'public_endpoints':35,'accepted_closure':186,'pins_sha256':sha((p/'gate/pins.json').read_bytes()),'archive_sha256':sha(archive.read_bytes()),'manifest_sha256':sha(manifest.read_bytes()),'workflow_sha256':sha(expected.encode()),'native_processes':0}
q=p/'ci/root_release_review.json';q.write_text(json.dumps(out,indent=2)+'\n');print(json.dumps({'status':out['status'],'sha256':sha(q.read_bytes()),'native':0}))
