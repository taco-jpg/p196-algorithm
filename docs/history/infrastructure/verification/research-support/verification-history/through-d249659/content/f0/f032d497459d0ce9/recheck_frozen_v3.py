#!/usr/bin/env python3
"""Re-run literal read-only v3 checks, routing only new readiness output outside the freeze."""
from pathlib import Path
import hashlib,json,sys
D=Path(__file__).resolve().parent
W=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root125-next687-remaining-three-native-v3')
OUT=D/'fresh_readiness';OUT.mkdir(exist_ok=True)
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
Mraw=(W/'controls/manifest.json').read_bytes()
assert pin(Mraw)==dict(bytes=57710,sha256='01da3b1b83fbf250cac2affc9b62b337a840469a46cf7d1b46bc028f76ddd07c',git_blob='391ca76c96bc087e24ea4255797714056156f903')
M=json.loads(Mraw)
def freeze():
 for r in M['files']:
  p=W/r['relative_path'];assert p.is_file() and not p.is_symlink()
  assert pin(p.read_bytes())=={k:r[k] for k in ('bytes','sha256','git_blob')},r['relative_path']
freeze()
original=(W/'preflight.py').read_text()
assert pin(original.encode())['git_blob']=='33746c70d9dec64340393a6b559c9fb7759e66ab'
replacements=[
 ("W=Path(__file__).resolve().parent;sys.path.insert",f"W=Path({str(W)!r});OUT=Path({str(OUT)!r});sys.path.insert"),
 ("prior=list(W.glob('readiness_attempt*.json'))","prior=list(OUT.glob('readiness_attempt*.json'))"),
 ("attempt=W/f'readiness_attempt","attempt=OUT/f'readiness_attempt"),
 ("(W/'readiness.json').write_bytes","(OUT/'readiness.json').write_bytes")]
selected=original
for old,new in replacements:
 assert selected.count(old)==1,old
 selected=selected.replace(old,new,1)
inverse=selected
for old,new in reversed(replacements):inverse=inverse.replace(new,old,1)
assert inverse==original
(D/'preflight_external_output.py').write_text(selected)
adaptation=dict(schema='p196.root126.literal-readiness-output-routing.v1',original=pin(original.encode()),selected=pin(selected.encode()),replacements=[{'original':a,'selected':b} for a,b in replacements],check_logic_changed=False,native_actions=0)
(D/'readiness_output_routing.json').write_text(json.dumps(adaptation,indent=2)+'\n')
try:
 exec(compile(selected,str(D/'preflight_external_output.py'),'exec'),{'__name__':'__main__','__file__':str(W/'preflight.py')})
finally:
 freeze()
 (OUT/'frozen_manifest_recheck.json').write_text(json.dumps(dict(status='ALL_FROZEN_FILES_IDENTICAL_BEFORE_AND_AFTER_READINESS',manifest=pin(Mraw),files=len(M['files']),native_actions=0),indent=2)+'\n')

