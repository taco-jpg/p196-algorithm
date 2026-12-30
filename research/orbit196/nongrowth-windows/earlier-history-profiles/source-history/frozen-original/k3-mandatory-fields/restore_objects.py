#!/usr/bin/env python3
"""Restore exact checkpoint and accepted dependencies without native execution."""
import gzip,hashlib,json,os,sys
from pathlib import Path
checkpoint=Path(__file__).resolve().parent
destination=Path(sys.argv[1]).resolve()
provider=Path(os.environ['P196_PROVIDER_ROOT']).resolve()
if destination.exists() and any(destination.iterdir()):raise SystemExit('Destination must be new or empty')
verified=[]
for record in json.loads((checkpoint/'DEPENDENCIES.json').read_text())['providers']:
 rel=record.get('path') or ('P196/'+record['destination'].split('/P196/',1)[1])
 body=(provider/rel).read_bytes()
 if hashlib.sha256(body).hexdigest()!=record['sha256']:raise SystemExit('Provider mismatch: '+rel)
 verified.append((rel,body))
for record in json.loads((checkpoint/'MANIFEST.json').read_text())['original_files']:
 body=(checkpoint/record['checkpoint_path']).read_bytes()
 if hashlib.sha256(body).hexdigest()!=record['stored_sha256']:raise SystemExit('Stored body mismatch')
 if record['storage']=='gzip':body=gzip.decompress(body)
 if hashlib.sha256(body).hexdigest()!=record['original_sha256']:raise SystemExit('Original body mismatch')
 verified.append((record['original_path'],body))
for rel,body in verified:
 target=destination/rel;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(body)
print(destination)
