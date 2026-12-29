import pathlib,json,zipfile,hashlib,shutil
B=pathlib.Path("/workspace/scratch/da84c8fe8002/p196-recovery211/runtime-parts")
v=json.loads((B/'BINDINGS.json').read_text())
out=B/'runtime36-original.zip'
H=hashlib.sha256();total=0
with out.open('wb') as dst:
 for p in v['reassembly']['parts']:
  name=v['parts'][p['index']]['file_name'];src=B/name
  with zipfile.ZipFile(src) as z:
   assert z.namelist()==[p['member']],(name,z.namelist())
   inner=hashlib.sha256();n=0
   with z.open(p['member']) as f:
    while chunk:=f.read(4*1024*1024):
     dst.write(chunk);H.update(chunk);inner.update(chunk);n+=len(chunk);total+=len(chunk)
   assert n==p['bytes'] and inner.hexdigest()==p['sha256'],name
assert total==v['reassembly']['archive']['bytes'] and H.hexdigest()==v['reassembly']['archive']['sha256']
with zipfile.ZipFile(out) as z:
 assert set(z.namelist())=={'files_manifest.json','runtime.tar.gz','export_receipt.json'}
 for name in ['files_manifest.json','export_receipt.json']:
  (B/name).write_bytes(z.read(name))
 th=hashlib.sha256();tn=0
 with z.open('runtime.tar.gz') as f,(B/'runtime.tar.gz').open('wb') as d:
  while chunk:=f.read(4*1024*1024):d.write(chunk);th.update(chunk);tn+=len(chunk)
assert tn==559328022 and th.hexdigest()=='0abff6b8f27b89fd44f5274dadc1f7fb4ac37cad1da065569d1ed94a5a1090a7'
mraw=(B/'files_manifest.json').read_bytes();assert hashlib.sha256(mraw).hexdigest()=='5e815ff6e9cc0103b0e54cd251810aadae9780b7f70d43b2b2f9b0bbe40c96b0'
m=json.loads(mraw)
report={'status':'EXACT_ARCHIVE_AND_TAR_REASSEMBLED','archive_bytes':total,'archive_sha256':H.hexdigest(),'tar_bytes':tn,'tar_sha256':th.hexdigest(),'manifest_type':type(m).__name__,'manifest_keys':list(m)[:15] if isinstance(m,dict) else None,'sample':m[:2] if isinstance(m,list) else {k:(x[:2] if isinstance(x,list) else x) for k,x in m.items()},'native_calls':0}
(B/'REASSEMBLY.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
