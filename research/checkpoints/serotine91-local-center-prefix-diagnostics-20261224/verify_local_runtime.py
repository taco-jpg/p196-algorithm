from pathlib import Path,PurePosixPath
import hashlib,json,os,stat
ROOT=Path(__file__).resolve().parent
raw=(ROOT/'accepted_runtime_manifest.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'
m=json.loads(raw)
base=Path('/workspace/scratch/efe76f9f3d86/manager181/local_runtime_recovery_0412/owned_instance_v2')
rows=[];errors=[]
for r in m['files']:
 rel=PurePosixPath(r['path']);assert not rel.is_absolute() and '..' not in rel.parts
 p=base/rel;ok=True;details=[]
 if r['type']=='directory':ok=p.is_dir() and not p.is_symlink()
 elif r['type']=='file':
  if not p.is_file() or p.is_symlink():ok=False
  else:
   with p.open('rb') as f:h=hashlib.file_digest(f,'sha256').hexdigest()
   ok=p.stat().st_size==r['bytes'] and h==r['sha256']
   if ok and rel.parts[:2]==('runtime','toolchain'):
    alt=Path('/tmp/p196-toolchain-recovery04/lean-4.19.0-linux').joinpath(*rel.parts[2:])
    if alt.is_file() and not alt.is_symlink():
     with alt.open('rb') as f:ah=hashlib.file_digest(f,'sha256').hexdigest()
     if ah!=h:details.append('alternate_toolchain_differs')
    else:details.append('alternate_toolchain_missing')
 elif r['type']=='symlink':
  target=r.get('target',r.get('linkname',r.get('link_target')))
  ok=p.is_symlink() and (target is None or os.readlink(p)==target)
 else:ok=False;details.append('unknown_type')
 if ok and not p.is_symlink():
  if stat.S_IMODE(p.stat().st_mode)!=r['mode']:details.append('mode_differs')
 row={'path':r['path'],'type':r['type'],'bytes_and_type_match':ok,'notes':details};rows.append(row)
 if not ok or details:errors.append(row)
result={'status':'PASS_EXACT_RUNTIME_FILES' if not errors else 'RUNTIME_DIFFERENCES_RETAINED',
 'manifest_sha256':hashlib.sha256(raw).hexdigest(),'root':str(base),'rows':len(rows),
 'errors':errors,'checked':rows,'native_launches':0,'readonly':True,
 'timing':'Post-diagnostic verification; does not invent pre-execution snapshot evidence.'}
(ROOT/'LOCAL_RUNTIME_BINDING.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'rows':len(rows),'errors':len(errors),'first_errors':errors[:8]},indent=2))
