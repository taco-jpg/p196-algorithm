import base64, hashlib, json, zipfile
from pathlib import Path
root=Path('/tmp/p196_clause_semantics_published_copy_0001')
raw=base64.b64decode((root/'published_carrier.b64').read_bytes(), validate=True)
assert len(raw)==1567596
assert hashlib.sha256(raw).hexdigest()=='6e75a4f95ae76039c5ba65ba1be7a3047082c8631d2a498d2bb0b7797b1d4e30'
assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='c7ca14875a6dbd8e4516e46147c4e8180510f14f'
with (root/'published_carrier.zip').open('xb') as f: f.write(raw)
expected={
'accepted-vendor-objects/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ClauseSemantics/module.olean':'79d95757ee1316823f43a850ddd97ac7b8ea1142f5e45f8576d33a46aa8ae2da',
'accepted-vendor-objects/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ClauseSemantics/module.trace':'3ccde64da78b1c5e8490bafa836392b47c23ea5491e2492809694a97d6624437',
'accepted-vendor-objects/P196/FoldedDFAMonitor/NativeEncodingCompleteness/ClauseSemantics/source.lean':'9fc55bc17dde7d6408b8acb52eae5860233b3ca069acfbdc599126c31b6024da',
'accepted-vendor-objects/accepted_objects.json':'56a87a7aaad0a695756270234a455be816b9d3752b11f924ecd4e7e8594f291f',
'accepted-vendor-objects/lean-toolchain':'55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea'}
selected={}
with zipfile.ZipFile(root/'published_carrier.zip','r') as z:
    info=z.infolist()
    assert len(info)==10
    assert len({m.filename for m in info})==len(info)
    assert all(not m.is_dir() and not m.filename.startswith('/') and '..' not in m.filename.split('/') and not (m.flag_bits & 1) for m in info)
    assert sum(m.file_size for m in info)<=20000000
    for member,wanted in expected.items():
        m=z.getinfo(member)
        assert m.file_size<=8000000
        b=z.read(m)
        assert len(b)==m.file_size and hashlib.sha256(b).hexdigest()==wanted
        name=member.split('/')[-1]
        with (root/name).open('xb') as f:f.write(b)
        selected[member]={'local_file':name,'bytes':len(b),'sha256':wanted,'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'crc32':f'{m.CRC:08x}'}
    inventory=[{'member':m.filename,'bytes':m.file_size,'compressed_bytes':m.compress_size,'crc32':f'{m.CRC:08x}','body_read':m.filename in expected} for m in info]
manifest=json.loads((root/'accepted_objects.json').read_bytes())
module='P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseSemantics'
key=hashlib.sha256((root/'lean-toolchain').read_bytes().strip()+(root/'module.olean').read_bytes()+(root/'module.trace').read_bytes()).hexdigest()
assert key=='4308f841d99bffb61877060f22f4bf95e3d36060f4451a769e4e523a8e82eccf'
receipt={'schema':'p196-published-clause-semantics-object-custody-v1','status':'EXACT_ACCEPTED_PUBLISHED_OBJECT_RECOVERED','repository':'taco-jpg/p196-algorithm','read_commit':'9efee64bcc5b7ff22183df860cf2d1847d2c70f4','published_zip':{'path':'docs/audit/history/native_cnf_ce36d08_artifact.zip','git_blob':'c7ca14875a6dbd8e4516e46147c4e8180510f14f','sha256':'6e75a4f95ae76039c5ba65ba1be7a3047082c8631d2a498d2bb0b7797b1d4e30','bytes':len(raw)},'published_copy_acquisitions':1,'original_provider_artifact_acquisitions':0,'original_logs_read':0,'archive_open_count':1,'central_directory_entries':len(inventory),'selected_original_bodies_read':len(selected),'selected':selected,'accepted_module':module,'recomputed_accepted_module_key':key,'compile_calls':0,'proof_calls':0,'runtime_restorations':0,'query_calls':0,'decoder_calls':0,'matching_record':manifest,'inventory':inventory}
text=json.dumps(receipt,indent=2,sort_keys=True)+'\n'
with (root/'custody.json').open('x') as f:f.write(text)
print(text)
