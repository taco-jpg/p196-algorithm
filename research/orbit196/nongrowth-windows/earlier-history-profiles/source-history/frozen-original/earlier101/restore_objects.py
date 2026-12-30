#!/usr/bin/env python3
"""Restore exact checked objects and the accepted Foundation without native execution."""
import gzip,hashlib,json,os,shutil,sys
from pathlib import Path
checkpoint=Path(__file__).resolve().parent
destination=Path(sys.argv[1]).resolve()
provider=Path(os.environ['P196_LEAN_OBJECTS'])
row=json.loads((checkpoint/'DEPENDENCIES.json').read_text())['accepted_project_imports'][0]
foundation=provider/'P196/Foundations/LychrelDigitSums.olean'
if hashlib.sha256(foundation.read_bytes()).hexdigest()!=row['object_sha256']:
    raise SystemExit('Foundation object hash mismatch')
for record in json.loads((checkpoint/'MANIFEST.json').read_text())['original_files']:
    original=record['original_path']
    if not original.startswith('P196/Direct196Nongrowth/'):
        continue
    source=checkpoint/record['checkpoint_path']
    body=source.read_bytes()
    if record['storage']=='gzip':body=gzip.decompress(body)
    if hashlib.sha256(body).hexdigest()!=record['original_sha256']:
        raise SystemExit('Checkpoint body mismatch: '+original)
    target=destination/original
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_bytes(body)
target=destination/'P196/Foundations/LychrelDigitSums.olean'
target.parent.mkdir(parents=True,exist_ok=True)
shutil.copyfile(foundation,target)
(destination/'Audit101.lean').write_bytes((checkpoint/'Audit101.lean.in').read_bytes())
print(destination)
