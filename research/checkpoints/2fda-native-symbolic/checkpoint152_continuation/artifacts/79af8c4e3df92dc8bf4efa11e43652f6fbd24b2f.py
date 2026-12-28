"""Encode only the three new pzero objects and preserve their complete text history."""
from pathlib import Path
import base64,gzip,hashlib,io,json,zipfile

ROOT=Path(__file__).resolve().parent
BASE=ROOT/'native-pzero001'
OUT=ROOT/'proof-publication152/pzero3'
assert not OUT.exists()
OUT.mkdir(parents=True)

def pin(b):
    return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),
            'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}

def save(p,b):
    assert not p.exists()
    p.write_bytes(b)
    return {'path':str(p.relative_to(ROOT)),'pin':pin(b)}

objects=[]
rows=[]
for number in ['001','004','006']:
    gate=BASE/('gate'+number)/'result.json'
    g=json.loads(gate.read_text())
    assert g['status']=='PASSED' and g['same_object_after_replay_and_audit']
    assert g['parent_objects_unchanged'] and g['build_axioms']==g['imported_axioms']
    source=Path(g['source']);obj=Path(g['object'])
    assert pin(source.read_bytes())==g['source_pin']
    raw=obj.read_bytes();assert pin(raw)==g['object_pin']
    compressed=gzip.compress(raw,compresslevel=9,mtime=0)
    assert gzip.decompress(compressed)==raw
    encoded=save(OUT/(g['module'].split('.')[-1]+'.olean.gz.b64'),base64.b64encode(compressed)+b'\n')
    rows.extend([encoded,{'path':str(source.relative_to(ROOT)),'pin':g['source_pin']},
                 {'path':str(gate.relative_to(ROOT)),'pin':pin(gate.read_bytes())}])
    objects.append({'module':g['module'],'source':g['source_pin'],'object':g['object_pin'],
                    'gate':pin(gate.read_bytes()),'transport':encoded,'encoding':'gzip+base64',
                    'endpoints':g['endpoints'],'axioms':g['imported_axioms']})

members=[]
buffer=io.BytesIO()
with zipfile.ZipFile(buffer,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    paths=[p for p in BASE.rglob('*') if p.is_file() and p.suffix not in ['.olean','.pyc']
           and not any(a in ['lib','__pycache__'] for a in p.relative_to(BASE).parts)]
    paths.append(Path(__file__).resolve())
    for p in sorted(paths):
        raw=p.read_bytes();raw.decode('utf-8');name=str(p.relative_to(ROOT))
        info=zipfile.ZipInfo(name,(2026,12,23,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED
        info.external_attr=0o100644<<16;z.writestr(info,raw)
        members.append({'path':name,'pin':pin(raw)})
archive=buffer.getvalue()
with zipfile.ZipFile(io.BytesIO(archive)) as z:
    assert z.namelist()==[x['path'] for x in members]
    for x in members:assert pin(z.read(x['path']))==x['pin']
archive_transport=save(OUT/'PZero_Complete_Evidence.zip.b64',base64.b64encode(archive)+b'\n')
manifest={'schema':'p196.pzero-three.native-transport.v1','status':'THREE_STRICT_REPLAY_IMPORTED_AUDIT_PASS',
          'objects':objects,'archive':pin(archive),'archive_transport':archive_transport,
          'members':members,'member_count':len(members),'new_object_encodings':3,
          'prior_object_encodings_repeated':0,'publication_proof_invocations':0,
          'actual196_resolved':False,'failed_exclusion':'gate002 rejects an invalid b=1 exclusion; no b=0 theorem is claimed.',
          'failed_attempts_preserved':['gate002','gate003','gate005']}
mp=save(OUT/'pzero3-manifest.json',(json.dumps(manifest,indent=2)+'\n').encode())
rows.extend([archive_transport,mp,{'path':str(Path(__file__).resolve().relative_to(ROOT)),
                                  'pin':pin(Path(__file__).read_bytes())}])
index=save(OUT/'physical-index.json',(json.dumps(rows,indent=2)+'\n').encode())
print(json.dumps({'status':'COMPLETE','objects':len(objects),'endpoints':sum(len(x['endpoints'])for x in objects),
                  'physical_files':len(rows),'members':len(members),'index':index,'manifest':mp}))
