"""Preserve the measured identity base and frozen, unexecuted physical driver."""
from pathlib import Path
import base64,datetime,gzip,hashlib,io,json,tarfile
R=Path(__file__).resolve().parent
O=R.parent/'p196_thirteenth_compact_preparation_checkpoint_v1'
O.mkdir(exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
gitsha=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
assert not (R/'physical_window_1').exists(), 'Preparation must precede any physical execution'
pins=json.loads((R/'driver_pins.json').read_text())
for n,item in pins['prepared_files'].items():assert sha((R/n).read_bytes())==item['sha256']
files={str(p.relative_to(R)):p.read_bytes() for p in sorted(R.rglob('*'))
       if p.is_file() and '__pycache__' not in p.parts}
manifest={'schema':'p196-r13-compact-physical-preparation-v1',
    'created_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status':'IDENTITY_PASSED_PHYSICAL_DRIVER_PENDING_REVIEW',
    'input_graph_commit':'064ce0b3593c70795a014b17b57978b7389e6d17',
    'identity_exit_code':0,'identity_peak_rss_kib':53048,
    'physical_generator_calls':0,'native_processes':0,
    'limits':pins['limits'],'original_graph_open':True,
    'files':{n:{'bytes':len(b),'sha256':sha(b)} for n,b in sorted(files.items())}}
files['FILE_MANIFEST.json']=(json.dumps(manifest,indent=2)+'\n').encode()
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w',format=tarfile.USTAR_FORMAT) as tf:
    for n,b in sorted(files.items()):
        t=tarfile.TarInfo(n);t.size=len(b);t.mode=0o644;t.mtime=0;t.uid=t.gid=0;t.uname=t.gname=''
        tf.addfile(t,io.BytesIO(b))
archive=gzip.compress(buf.getvalue(),compresslevel=6,mtime=0)
prefix='research/checkpoints/serotine13-nonfull-b-20261224/thirteenth_compact_physical_preparation_v1'
parts=[]
for i,start in enumerate(range(0,len(archive),500000)):
    b=archive[start:start+500000];name=f'packet.tar.gz.part{i:03d}'
    (O/name).write_bytes(b)
    parts.append({'path':prefix+'/'+name,'bytes':len(b),'sha256':sha(b),
        'git_blob_sha':gitsha(b),'base64':base64.b64encode(b).decode()})
am={'archive_bytes':len(archive),'archive_sha256':sha(archive),'members':len(files),
    'parts':[{k:v for k,v in x.items() if k!='base64'} for x in parts]}
files['ARCHIVE_MANIFEST.json']=(json.dumps(am,indent=2)+'\n').encode()
text_files=[{'path':prefix+'/'+n,'content':b.decode(),'bytes':len(b),'sha256':sha(b),
             'git_blob_sha':gitsha(b)} for n,b in sorted(files.items()) if not n.endswith('.bin')]
payload={'repository_full_name':'taco-jpg/p196-algorithm',
    'parent_sha':'9007e0760bc0b9fcbe9a787aca54a7e4cf6d24cf',
    'base_tree_sha':'e341826d63857416182be944a4fe86c3476a2f4f',
    'prefix':prefix,'text_files':text_files,'binary_parts':parts,'archive':am}
(O/'publication_payload.json').write_text(json.dumps(payload)+'\n')
print(json.dumps({'archive':am,'text_files':len(text_files)},indent=2))
