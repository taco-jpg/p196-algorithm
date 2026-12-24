from pathlib import Path
import json,hashlib,tarfile,io,gzip,difflib
root=Path('/workspace/scratch/4b38b451f007')
packet=root/'nonfull_b_twelfth_growth_hosted_v1'
ci=root/'nonfull_b_twelfth_growth_ci_v1';ci.mkdir(exist_ok=True)
base=root/'nonfull_b_eleventh_growth_run51670651123/evidence/frozen_packet'
pins=json.loads((packet/'pins.json').read_text())
rows=[]
for name in sorted(list(pins['prepared_files'])+['pins.json']):
 raw=(packet/name).read_bytes();rows.append(dict(path=name,bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest()))
manifest=dict(schema='p196-r13-twelfth-boundary-held-packet-v1',status='HELD_SOURCE_PACKET_NATIVE_PENDING',scope=pins['scope'],files=rows)
manifest_raw=(json.dumps(manifest,indent=2,sort_keys=True)+'\n').encode()
(ci/'MANIFEST.json').write_bytes(manifest_raw)
blob=io.BytesIO()
with gzip.GzipFile(fileobj=blob,mode='wb',mtime=0,filename='') as gz:
 with tarfile.open(fileobj=gz,mode='w') as tar:
  for row in rows+[dict(path='MANIFEST.json')]:
   raw=manifest_raw if row['path']=='MANIFEST.json' else (packet/row['path']).read_bytes()
   info=tarfile.TarInfo(row['path']);info.size=len(raw);info.mode=0o644;info.mtime=0;info.uid=info.gid=0;info.uname=info.gname=''
   tar.addfile(info,io.BytesIO(raw))
archive=blob.getvalue();(ci/'packet.tar.gz').write_bytes(archive)
for name in ['runner.py','accepted_research.py']:
 (ci/(name+'.diff')).write_text(''.join(difflib.unified_diff((base/name).read_text().splitlines(True),(packet/name).read_text().splitlines(True),fromfile='accepted_eleventh/'+name,tofile='twelfth/'+name)))
receipt=dict(status='HELD_PACKET_PREPARED_NO_NATIVE',archive_bytes=len(archive),archive_sha256=hashlib.sha256(archive).hexdigest(),manifest_sha256=hashlib.sha256(manifest_raw).hexdigest(),member_count=len(rows)+1,pins_sha256=hashlib.sha256((packet/'pins.json').read_bytes()).hexdigest(),runner_sha256=hashlib.sha256((packet/'runner.py').read_bytes()).hexdigest(),phase_helper_sha256=hashlib.sha256((packet/'accepted_phase.py').read_bytes()).hexdigest(),source_preflight_receipt_sha256=hashlib.sha256((ci/'source_preflight/receipt.json').read_bytes()).hexdigest(),phase_identity_receipt_sha256=hashlib.sha256((ci/'phase_identity_evidence/receipt.json').read_bytes()).hexdigest(),native_processes_started=0,ref_mutations=0)
(ci/'package_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
