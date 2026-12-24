"""Package already verified cursor bytes for bounded GitHub connector reads."""
from pathlib import Path
import argparse,base64,gzip,hashlib,json
if not __debug__:raise RuntimeError("Assertions are required")
def sha(raw):return hashlib.sha256(raw).hexdigest()
def main():
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument('--source-root',type=Path,required=True)
 parser.add_argument('--out',type=Path,required=True)
 parser.add_argument('--published-commit',required=True)
 parser.add_argument('--artifact-id',type=int,required=True)
 args=parser.parse_args();source=args.source_root
 publication=json.loads((source/'publication_manifest.json').read_bytes())
 receipt_raw=(source/'recovery_review.json').read_bytes();receipt=json.loads(receipt_raw)
 assert publication['status']==receipt['status']=='PASS'
 assert publication['total_completed_refinements']==receipt['total_completed_refinements']==6805
 assert receipt['history']['iteration']==1869 and receipt['newly_completed_refinements']==1870
 assert receipt['native_state_reused'] is False and receipt['lean_theorem'] is False
 assert publication['original_artifact']==17759974122
 receipt_pin=[r for r in publication['files'] if Path(r['path']).name=='recovery_review.json']
 assert len(receipt_pin)==1 and receipt_pin[0]['sha256']==sha(receipt_raw)
 assert not args.out.exists();args.out.mkdir(parents=True)
 rows=[]
 for key in ['samples','cache']:
  pin=receipt[key];name=Path(pin['path']).name;raw=(source/name).read_bytes()
  assert sha(raw)==pin['sha256'] and len(raw)==pin['bytes']
  packed=gzip.compress(raw,compresslevel=9,mtime=0);encoded=base64.b64encode(packed).decode('ascii')
  chunks=[]
  for i,start in enumerate(range(0,len(encoded),262144)):
   chunk=(encoded[start:start+262144]+'\n').encode();path=args.out/(name+f'.{i:03d}.b64');path.write_bytes(chunk)
   chunks.append(dict(path=path.name,bytes=len(chunk),sha256=sha(chunk)))
  restored=base64.b64decode(b''.join((args.out/r['path']).read_bytes().strip() for r in chunks),validate=True)
  assert restored==packed and gzip.decompress(restored)==raw
  rows.append(dict(role=key,filename=name,raw_sha256=sha(raw),raw_bytes=len(raw),gzip_sha256=sha(packed),gzip_bytes=len(packed),encoding='gzip-mtime0-base64-chunks',chunks=chunks))
 exporter=Path(__file__).read_bytes();(args.out/'package_verified_cursor.py').write_bytes(exporter)
 report=dict(schema='p196-verified-cursor-portable-bytes-v1',status='BYTE_IDENTICAL_ROUNDTRIP_PASS',published_commit=args.published_commit,recovery_artifact_id=args.artifact_id,recovery_receipt_sha256=sha(receipt_raw),exporter_sha256=sha(exporter),files=rows,audit_repeated=False,solver_calls=0,new_trajectory_probes=0)
 (args.out/'manifest.json').write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps(report,indent=2))
if __name__=='__main__':main()
