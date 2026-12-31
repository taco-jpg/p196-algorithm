#!/usr/bin/env python3
"""Restore exact authorized Library runtime bytes. No Lean/checker execution."""
from pathlib import Path,PurePosixPath
import hashlib,json,os,stat,tarfile,zipfile,zstandard
D=Path(__file__).resolve().parent
C=json.loads((D/'input/selected_config.json').read_bytes())
Mraw=(D/'input/official_runtime_manifest.json').read_bytes()
def pin(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def exact(b,p):
 assert pin(b)=={k:p[k] for k in ('bytes','sha256','git_blob')}
def write(path,b,mode=0o644):
 path=Path(path)
 assert not path.is_symlink() and all(not q.is_symlink() for q in path.parents)
 if path.exists():assert path.read_bytes()==b
 else:
  path.parent.mkdir(parents=True,exist_ok=True)
  with path.open('xb') as f:f.write(b)
 os.chmod(path,mode)
def digest(path):
 h=hashlib.sha256()
 with path.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
exact(Mraw,C['runtime_manifest'])
M=json.loads(Mraw);wanted={r['path']:r for r in M['files']}
assert len(wanted)==len(M['files'])==4617
archive=D/'library_runtime/P196_Lean419_Official_Linux_Runtime_51630362515.zip'
inner=D/'artifacts/lean-4.19.0-linux.tar.zst'
with zipfile.ZipFile(archive) as z:
 assert set(z.namelist())=={'lean-4.19.0-linux.tar.zst','runtime_manifest.json'}
 exact(z.read('runtime_manifest.json'),C['runtime_manifest'])
 info=z.getinfo('lean-4.19.0-linux.tar.zst')
 assert info.file_size==343842845 and not stat.S_ISLNK(info.external_attr>>16)
 assert not inner.exists()
 with z.open(info) as f,inner.open('xb') as out:
  h=hashlib.sha256();count=0
  for b in iter(lambda:f.read(1048576),b''):count+=len(b);h.update(b);out.write(b)
 assert count==343842845 and h.hexdigest()=='6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe'
official=Path(C['runtime_paths']['official_root'])
assert not official.exists()
official.mkdir(parents=True)
seen=set();links=[]
with inner.open('rb') as compressed,zstandard.ZstdDecompressor().stream_reader(compressed) as stream,tarfile.open(fileobj=stream,mode='r|') as tar:
 for m in tar:
  path=PurePosixPath(m.name)
  assert not path.is_absolute() and '..' not in path.parts and '\\' not in m.name and path.parts[0]=='lean-4.19.0-linux'
  rel=PurePosixPath(*path.parts[1:])
  if m.isdir():
   (official/rel).mkdir(parents=True,exist_ok=True);continue
  name=str(rel);assert name in wanted and name not in seen,name
  seen.add(name);r=wanted[name];dst=official/rel
  assert all(not p.is_symlink() for p in dst.parents)
  dst.parent.mkdir(parents=True,exist_ok=True)
  if m.issym():
   assert r['type']=='symlink' and r['target']==m.linkname
   links.append((dst,m.linkname));continue
  assert m.isfile() and r['type']=='file' and m.size==r['bytes'] and m.mode==r['mode'],name
  h=hashlib.sha256();count=0
  with tar.extractfile(m) as inp,dst.open('xb') as out:
   for b in iter(lambda:inp.read(1048576),b''):count+=len(b);h.update(b);out.write(b)
  assert count==r['bytes'] and h.hexdigest()==r['sha256'],name
  os.chmod(dst,r['mode'])
assert seen==set(wanted)
for dst,target in links:os.symlink(target,dst)
observed={p.relative_to(official).as_posix() for p in official.rglob('*') if p.is_file() or p.is_symlink()}
assert observed==set(wanted)
for name,r in wanted.items():
 p=official/name
 if r['type']=='symlink':
  assert p.is_symlink() and os.readlink(p)==r['target']
  p.resolve(strict=True).relative_to(official.resolve())
 else:
  assert p.is_file() and not p.is_symlink() and p.stat().st_size==r['bytes']
  assert stat.S_IMODE(p.stat().st_mode)==r['mode'] and digest(p)==r['sha256'],name
minimal=D/'library_runtime/P196_Lean419_Minimal_Runtime_717.tar.gz'
found={};checker=Path(C['runtime_paths']['checker'])
with tarfile.open(minimal,'r:gz') as t:
 for name in ('minimal_manifest.json','checker/.lake/build/bin/lean4checker'):
  m=t.getmember(name);assert m.isfile()
  with t.extractfile(m) as f:b=f.read()
  if name=='minimal_manifest.json':
   exact(b,{'bytes':337567,'sha256':'a491115fdc003c4d048f0165fc824ae684af3aed4b2b208ba4098cb4dffd2b24','git_blob':'858ca14016f9df43d53d6d08c6bc40e76b96a6a7'})
   write(D/'input/original_minimal_manifest.json',b)
  else:
   assert len(b)==154840392 and hashlib.sha256(b).hexdigest()==C['runtime']['checker_sha256']
   assert m.mode==0o755
   write(checker,b,m.mode)
  found[name]=pin(b)
compiler=Path(C['runtime_paths']['compiler'])
assert compiler.stat().st_size==8880 and digest(compiler)==C['runtime']['compiler_sha256']
write(Path(C['runtime_paths']['root'])/'official/runtime_manifest.json',Mraw)
result=dict(schema='p196.root126.exact-runtime-restoration.v1',status='EXACT_4617_OFFICIAL_ENTRIES_AND_ORIGINAL_CHECKER',official_manifest=pin(Mraw),runtime_paths=C['runtime_paths'],compiler=pin(compiler.read_bytes()),checker=pin(checker.read_bytes()),original_minimal_manifest=found['minimal_manifest.json'],library_archives=json.loads((D/'runtime_library_inventory.json').read_bytes())['archives'],verified_entries=len(wanted),tool_executions=0,native_actions=0,accepted_provider_builds=0,accepted_provider_replays=0,original8810='HOST_LOSS_UNKNOWN_NOT_ACCESSED',original_v3='NOT_RUN')
for a in result['library_archives']:a.pop('members',None)
write(D/'runtime_restoration_result.json',(json.dumps(result,indent=2)+'\n').encode())
print(json.dumps({k:result[k] for k in ('status','verified_entries','tool_executions','native_actions')}))

