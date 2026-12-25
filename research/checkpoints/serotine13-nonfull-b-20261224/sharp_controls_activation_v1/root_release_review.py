from pathlib import Path
import hashlib,json,tarfile

p=Path(__file__).resolve().parents[1]
held=p.parent/'nonfull_b_sharp_controls_v1'
sha=lambda b:hashlib.sha256(b).hexdigest()
old=json.loads((held/'gate/pins.json').read_text())
new=json.loads((p/'gate/pins.json').read_text())
assert old['preparation_hold'] is True and new['preparation_hold'] is False
assert {**old,'preparation_hold':False}==new
assert len(new['prepared_files'])==252
for name,ident in old['prepared_files'].items():
    b=(p/'gate'/name).read_bytes()
    assert b==(held/'gate'/name).read_bytes() and sha(b)==ident
binding=json.loads((p/'ci/release_binding.json').read_text())
archive=p/'ci/packet.tar.gz';manifest=(p/'ci/MANIFEST.json').read_bytes()
assert archive.stat().st_size==binding['archive_bytes']==850920
assert sha(archive.read_bytes())==binding['archive_sha256']=='6150c89510a1c0426ad550f0cf2d94ebd2c22992a9ef75ffb06712c45be1bcdd'
assert sha(manifest)==binding['manifest_sha256']=='e5406fbe1ee65a4935cc13d4cd397d499476e65731086c32d8a687d3e6fd1354'
with tarfile.open(archive,'r:gz') as t:
    members=t.getmembers();rows=json.loads(manifest)['files']
    assert len(members)==len({m.name for m in members})==254
    assert {m.name for m in members}=={r['path'] for r in rows}|{'MANIFEST.json'}
    assert all(m.isfile() and not Path(m.name).is_absolute() and '..' not in Path(m.name).parts for m in members)
    assert t.extractfile('MANIFEST.json').read()==manifest
    for row in rows:
        b=t.extractfile(row['path']).read()
        assert len(b)==row['bytes'] and sha(b)==row['sha256']
        assert b==(p/'gate'/row['path']).read_bytes()==(p/'ci/materialized_packet'/row['path']).read_bytes()
held_package=json.loads((held/'ci/package_receipt.json').read_text())
old_yaml=(held/'ci/serotine13-sharp-controls-v1.yml.txt').read_text()
new_yaml=(p/'ci/serotine13-sharp-controls-v1.yml').read_text()
expected=old_yaml.replace(held_package['archive_sha256'],binding['archive_sha256']).replace(held_package['manifest_sha256'],binding['manifest_sha256']).replace('850911','850920')
assert new_yaml==expected and sha(new_yaml.encode())==binding['workflow_sha256']
pre_raw=(p/'ci/archive_preflight/receipt.json').read_bytes();pre=json.loads(pre_raw)
run=json.loads((p/'ci/archive_preflight_execution.json').read_text())
assert run['exit']==run['actual_native_processes']==0
assert sha(pre_raw)==binding['source_preflight_receipt_sha256']=='8ea4cf48d8ffe639a94cec50bbf26022f333664fbbc5e696c482a802799efa49'
assert pre['status']=='SOURCE_PREFLIGHT_ONLY_NO_NATIVE' and not pre['preparation_hold']
assert pre['native_processes_started']==0 and not pre['all_requested_module_gates_passed']
assert pre['exact_transitive_dependency_count']==183 and pre['candidate_module_count']==12 and pre['audited_declaration_count']==50
out={'status':'RELEASE_PACKET_REVIEW_PASS_NATIVE_PENDING','held_parent':binding['held_parent'],'only_semantic_pin_change':'preparation_hold true to false','source_inputs_compared':252,'archive_members_compared':254,'modules':12,'complete_endpoints':50,'accepted_closure':183,'released_pins_sha256':sha((p/'gate/pins.json').read_bytes()),'archive_sha256':sha(archive.read_bytes()),'manifest_sha256':sha(manifest),'workflow_sha256':sha(new_yaml.encode()),'extracted_preflight_sha256':sha(pre_raw),'native_processes':0,'P196_verdict':'UNRESOLVED'}
f=p/'ci/root_release_review.json';f.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'sha256':sha(f.read_bytes())}))
