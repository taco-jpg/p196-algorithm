"""Package existing saved vectors; no path or physical computation."""
from pathlib import Path
import base64,gzip,hashlib,io,json,tarfile
R=Path(__file__).resolve().parent
D=R.parent/'p196_thirteenth_terminal_vectors_checkpoint_v1';D.mkdir(exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
files={str(p.relative_to(R)):p.read_bytes() for p in R.rglob('*') if p.is_file() and '__pycache__' not in p.parts}
assert sha(files['result/report.json'])=='4faf19e970614b73c06e97e94c46d81faf5f7a9e63260295dafc8f03ee80fa10'
assert sha(files['independent_vector_review.json'])=='0d270717454805003a85242747661bf641ef94039f0a1967ce44201055a9982d'
for name in ['BThirteenthBackwardBoundarySpec.lean.txt','BThirteenthBackwardBoundarySpec.ImportedAudit.lean.txt']:
 files['lean_semantic_reference/'+name]=(R.parent/'p196_thirteenth_backward_boundary'/name).read_bytes()
files['README.md']=b'''# Saved thirteen-row terminal vectors

Exact DATA-ONLY materialization from census30b84fb8:393580 generic paths and
125268 paths with SAME last incoming tail([15,5],some0). Each path produced a
distinct vector. Both retain all ten source-centre digits. Raw DFS-order streams
and sorted distinct records are preserved, with independent data review0d270717.

Each record is14 bytes:13 chronological port codes, then source-centre DIGIT d.
The coefficient is2*d. Port encoding:h|(lo<<1)|(hi<<2)|8|((delay+1)<<4).
Sorted records use unsigned-byte lexicographic order and deterministic gzip.

One bounded run completed in5.797926 algorithm seconds,94360KiB peak,exit0;
caps were20seconds,512MiB,500000paths. No physical function, new forward edge,
ordinary orbit or native process was evaluated. Both actual logs and reviews
are retained. Progress checkpoints are superseded by the completed report.

The included unchanged seven-endpoint Lean semantic reference remains native
pending. No vector-count/completeness certificate is Lean-accepted here. No
actual196 membership, forward closure or P196 resolution is claimed.

Join packet.tar.gz.part000 onward in numeric order and decompress to restore
every exact raw/source/report byte. Manifests bind all parts and archive members.
No refs, workflows or verified main-build modules were changed.
'''
files['RAW_FILE_MANIFEST.json']=(json.dumps({'files':[{'path':p,'bytes':len(b),'sha256':sha(b)} for p,b in sorted(files.items())]},indent=2,sort_keys=True)+'\n').encode()
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w',format=tarfile.USTAR_FORMAT) as tar:
 for path,data in sorted(files.items()):
  item=tarfile.TarInfo(path);item.size=len(data);item.mtime=0;item.uid=item.gid=0;item.mode=0o644
  tar.addfile(item,io.BytesIO(data))
archive=gzip.compress(buf.getvalue(),mtime=0)
publication={p:b for p,b in files.items() if not(p.endswith('.bin') or p.endswith('.bin.gz'))}
parts=[]
for i,offset in enumerate(range(0,len(archive),500000)):
 name='packet.tar.gz.part'+str(i).zfill(3);part=archive[offset:offset+500000]
 (D/name).write_bytes(part);publication[name]=part
 parts.append({'path':name,'bytes':len(part),'sha256':sha(part)})
publication['PACKET_MANIFEST.json']=(json.dumps({'archive_sha256':sha(archive),'archive_bytes':len(archive),
 'archive_members':len(files),'parts':parts,'input_commit':'30b84fb8d33653a4078517df6707618f418c401c',
 'report_sha256':sha(files['result/report.json']),'independent_review_sha256':sha(files['independent_vector_review.json']),
 'native_status':'PENDING'},indent=2,sort_keys=True)+'\n').encode()
rows=[]
for path,data in sorted(publication.items()):
 encoding='base64' if path.startswith('packet.tar.gz.part') else 'utf-8'
 rows.append({'path':path,'bytes':len(data),'sha256':sha(data),'git_blob_sha':blob(data),
  'encoding':encoding,'content':base64.b64encode(data).decode() if encoding=='base64' else data.decode()})
payload={'repository':'taco-jpg/p196-algorithm','parent':'30b84fb8d33653a4078517df6707618f418c401c',
 'base_tree':'ef597b230eca86b5006c1152e61f467ac11bb254',
 'prefix':'research/checkpoints/serotine13-nonfull-b-20261224/thirteenth_terminal_vectors_v1',
 'message':'research: preserve complete correlated terminal vectors and independent data replay','files':rows}
(D/'publication_payload.json').write_text(json.dumps(payload,separators=(',',':')))
print(json.dumps({'archive_bytes':len(archive),'archive_sha256':sha(archive),'archive_members':len(files),
 'parts':len(parts),'files':len(rows),'payload_bytes':(D/'publication_payload.json').stat().st_size}))
