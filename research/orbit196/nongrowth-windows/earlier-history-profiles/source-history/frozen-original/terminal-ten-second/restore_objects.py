#!/usr/bin/env python3
"""Restore hash-pinned accepted providers and checkpoint bodies; no native execution."""
import gzip,hashlib,json,os,sys
from pathlib import Path
checkpoint=Path(__file__).resolve().parent
destination=Path(sys.argv[1]).resolve();provider=Path(os.environ['P196_PROVIDER_ROOT']).resolve()
if destination.exists() and any(destination.iterdir()):raise SystemExit('Destination must be new or empty')
dep=json.loads((checkpoint/'DEPENDENCIES.json').read_text());rows=[]
if 'providers' in dep:
 for r in dep['providers']:
  rel=r.get('path') or ('P196/'+r['destination'].split('/P196/',1)[1]);rows.append((rel,r['sha256']))
else:
 for r in dep['accepted_providers_reused_unchanged']:
  rel=r['module'].replace('.','/')
  rows += [(rel+'.lean',r['source_sha256']),(rel+'.olean',r['object_sha256'])]
 rows += [('P196/Foundations/LychrelDigitSums.lean',dep['foundation_source_sha256']),('P196/Foundations/LychrelDigitSums.olean',dep['foundation_object_sha256'])]
verified=[]
for rel,sha in rows:
 b=(provider/rel).read_bytes()
 if hashlib.sha256(b).hexdigest()!=sha:raise SystemExit('Provider mismatch: '+rel)
 verified.append((rel,b))
for r in json.loads((checkpoint/'MANIFEST.json').read_text())['original_files']:
 b=(checkpoint/r['checkpoint_path']).read_bytes()
 if hashlib.sha256(b).hexdigest()!=r['stored_sha256']:raise SystemExit('Stored mismatch')
 if r['storage']=='gzip':b=gzip.decompress(b)
 if hashlib.sha256(b).hexdigest()!=r['original_sha256']:raise SystemExit('Original mismatch')
 verified.append((r['original_path'],b))
for rel,b in verified:
 p=destination/rel;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
print(destination)
