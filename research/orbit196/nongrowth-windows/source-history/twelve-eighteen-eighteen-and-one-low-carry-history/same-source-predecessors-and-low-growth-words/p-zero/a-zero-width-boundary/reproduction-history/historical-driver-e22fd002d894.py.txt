"""Archive only the new width-boundary object and its complete text history."""
from pathlib import Path
import base64,gzip,hashlib,io,json,zipfile
ROOT=Path(__file__).resolve().parent
BASE=ROOT/'native-pzero001'
OUT=ROOT/'proof-publication153/pzero-width-boundary';OUT.mkdir(parents=True,exist_ok=False)
def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def save(p,b):
 assert not p.exists();p.write_bytes(b);return {'path':str(p.relative_to(ROOT)),'pin':pin(b)}
gate=BASE/'gate011/result.json';g=json.loads(gate.read_text())
assert g['status']=='PASSED' and g['same_object_after_replay_and_audit']
source=Path(g['source']);obj=Path(g['object'])
assert pin(source.read_bytes())==g['source_pin']
intent={'schema':'p196.once-only-object-encoding.intent.v1','module':g['module'],'source':g['source_pin'],'object':g['object_pin'],'gate':pin(gate.read_bytes()),'algorithm':'gzip+base64','new_object_encodings_authorized':1,'old_object_reencodings_authorized':0,'proof_invocations_authorized':0}
save(OUT/'encoding-intent.json',(json.dumps(intent,indent=2)+'\n').encode())
raw=obj.read_bytes();assert pin(raw)==g['object_pin']
compressed=gzip.compress(raw,compresslevel=9,mtime=0)
transport=save(OUT/'PZeroWidthBoundary.olean.gz.b64',base64.b64encode(compressed)+b'\n')
members=[];buf=io.BytesIO()
with zipfile.ZipFile(buf,'w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 paths=[p for k in ['gate010','gate011'] for p in (BASE/k).rglob('*') if p.is_file()] + [source,BASE/'run_gate010.py',BASE/'run_gate011.py',BASE/'repair011.json',BASE/'queued-gate011-exit137.json']
 paths.append(Path(__file__).resolve())
 paths.append(OUT/'encoding-intent.json')
 for p in sorted(paths):
  data=p.read_bytes();data.decode('utf-8');name=str(p.relative_to(ROOT))
  info=zipfile.ZipInfo(name,(2026,12,23,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
  z.writestr(info,data);members.append({'path':name,'pin':pin(data)})
archive=buf.getvalue()
with zipfile.ZipFile(io.BytesIO(archive)) as z:
 assert z.namelist()==[x['path'] for x in members]
 for x in members:assert pin(z.read(x['path']))==x['pin']
at=save(OUT/'PZeroWidthBoundary_Complete_Evidence.zip.b64',base64.b64encode(archive)+b'\n')
manifest={'schema':'p196.native.pzero-width-boundary.transport.v1','status':'STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASSED','module':g['module'],'source':g['source_pin'],'object':g['object_pin'],'gate':pin(gate.read_bytes()),'object_transport':transport,'object_encoding':'gzip+base64','archive':pin(archive),'archive_transport':at,'members':members,'member_count':len(members),'endpoints':g['endpoints'],'new_object_encodings':1,'old_object_encodings_repeated':0,'raw_object_decodes':0,'proof_invocations':0,'actual196_resolved':False}
m=save(OUT/'pzero-width-boundary-manifest.json',(json.dumps(manifest,indent=2)+'\n').encode())
rows=[transport,at,m,{'path':str(source.relative_to(ROOT)),'pin':g['source_pin']},{'path':str(gate.relative_to(ROOT)),'pin':pin(gate.read_bytes())},{'path':str(Path(__file__).resolve().relative_to(ROOT)),'pin':pin(Path(__file__).read_bytes())}]
save(OUT/'endpoint-physical-index.json',(json.dumps(rows,indent=2)+'\n').encode())
print(json.dumps({'status':'COMPLETE','physical_files':len(rows),'members':len(members),'object_bytes':len(raw),'transport':transport,'manifest':m}))
