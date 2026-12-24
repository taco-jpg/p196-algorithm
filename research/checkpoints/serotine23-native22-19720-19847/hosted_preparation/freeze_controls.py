#!/usr/bin/env python3
"""Freeze this inactive preparation. Never changes activation or proof files."""
from common import *
def main():
 files={}
 for p in sorted(CONTROL.rglob('*')):
  rel=p.relative_to(CONTROL)
  if not p.is_file() or '__pycache__' in rel.parts or 'reviews' in rel.parts:continue
  if rel.as_posix() in ['controls_manifest.json','PREPARATION_STATUS.json']:continue
  assert not p.is_symlink() and p.suffix not in ['.olean','.lean','.zip','.gz']
  files[rel.as_posix()]={'sha256':sha(p),'bytes':p.stat().st_size}
 save(CONTROL/'controls_manifest.json',{'schema':'p196-root23-hosted-controls-manifest-v1','files':files,'scope':'Two exact new targets; original proofs and acceptance evidence unchanged. Activation is separate explicit metadata.'})
 print(json.dumps({'control_files':len(files),'control_bytes':sum(x['bytes'] for x in files.values()),'manifest_sha256':sha(CONTROL/'controls_manifest.json'),'activation_enabled':read_json(CONTROL/'activation.json')['enabled']}))
if __name__=='__main__':main()
