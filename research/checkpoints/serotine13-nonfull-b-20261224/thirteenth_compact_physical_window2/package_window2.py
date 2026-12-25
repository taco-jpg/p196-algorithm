"""Archive all committed deltas, answers, cursors and genuine execution logs."""
from pathlib import Path
import base64,datetime,gzip,hashlib,io,json,tarfile
R=Path(__file__).resolve().parent
O=R.parent/'p196_thirteenth_compact_window2_checkpoint';O.mkdir(exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
gitsha=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
report=json.loads((R/'physical_window_1/report.json').read_text())
assert sha((R/'physical_window_1/report.json').read_bytes())=='f9fc61687388e9d039de392a7a55f43b15d0e6868735a21d123ff056396923cb'
assert report['newly_completed_sources']==181 and report['counts']['nodes']==169956
assert report['counts']['edges']==266463 and not report['physical_graph_closed']
paths=list((R/'physical_window_1').rglob('*'))
paths += [R/n for n in ['window2_started.json','window2_execution.json','window2.stdout.log',
    'window2.stderr.log','continue_physical.py','driver_pins.json','package_window2.py',
    'identity_receipt.json','independent_review/physical_driver_source_review.json']]
files={str(p.relative_to(R)):p.read_bytes() for p in sorted(set(paths)) if p.is_file()}
manifest={'schema':'p196-r13-compact-window2-checkpoint-v1',
    'created_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status':'BOUNDED_PHYSICAL_DELTA_GRAPH_STILL_OPEN',
    'parent_preparation_commit':'c9f952d1562e35bbdb4327a5e2e387324280b400',
    'original_graph_commit':'064ce0b3593c70795a014b17b57978b7389e6d17',
    'preparation_archive_sha256':'03093ce505cef12e30c25b91290bdc26fdefa3a941e302c8fac1fd98ca32a502',
    'report':report,'files':{n:{'bytes':len(b),'sha256':sha(b)} for n,b in sorted(files.items())}}
files['FILE_MANIFEST.json']=(json.dumps(manifest,indent=2)+'\n').encode()
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w',format=tarfile.USTAR_FORMAT) as tf:
    for n,b in sorted(files.items()):
        t=tarfile.TarInfo(n);t.size=len(b);t.mode=0o644;t.mtime=0;t.uid=t.gid=0;t.uname=t.gname=''
        tf.addfile(t,io.BytesIO(b))
archive=gzip.compress(buf.getvalue(),compresslevel=6,mtime=0)
prefix='research/checkpoints/serotine13-nonfull-b-20261224/thirteenth_compact_physical_window2'
parts=[]
for i,start in enumerate(range(0,len(archive),500000)):
    b=archive[start:start+500000];name=f'packet.tar.gz.part{i:03d}'
    (O/name).write_bytes(b)
    parts.append({'path':prefix+'/'+name,'bytes':len(b),'sha256':sha(b),
        'git_blob_sha':gitsha(b),'base64':base64.b64encode(b).decode()})
am={'archive_bytes':len(archive),'archive_sha256':sha(archive),'members':len(files),
    'parts':[{k:v for k,v in x.items() if k!='base64'} for x in parts]}
files['ARCHIVE_MANIFEST.json']=(json.dumps(am,indent=2)+'\n').encode()
published=[n for n in files if not n.startswith('physical_window_1/')]
published += ['physical_window_1/report.json','physical_window_1/manifest.json']
payload={'repository_full_name':'taco-jpg/p196-algorithm',
    'parent_sha':'e5fb49b32564db83a06be8562176a1550a908922',
    'base_tree_sha':'b12fa456f1c636fb8e741e8a15dcb91b7877f4d5','prefix':prefix,
    'text_files':[{'path':prefix+'/'+n,'content':files[n].decode(),'bytes':len(files[n]),
                  'sha256':sha(files[n]),'git_blob_sha':gitsha(files[n])} for n in sorted(published)],
    'binary_parts':parts,'archive':am}
(O/'publication_payload.json').write_text(json.dumps(payload)+'\n')
print(json.dumps({'archive':am,'text_files':len(published)},indent=2))
