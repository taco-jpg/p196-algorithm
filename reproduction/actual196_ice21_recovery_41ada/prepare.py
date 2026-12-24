"""Restore pinned inputs and inspect an ended artifact; never start a solver."""
from pathlib import Path,PurePosixPath
import argparse,ast,hashlib,json,os,shutil,stat,subprocess,sys,zipfile
if not __debug__: raise RuntimeError("Assertions are required; Python -O is forbidden")
ROOT=Path('/workspace/scratch/41adaf5a294f')
ARTIFACT_SHA='dbbf9bf66156a1879e8b229405ba66faf3f25062cbb70af3a4bb1332fd78a708'
ARTIFACT_BYTES=57859011
PACKET_MANIFEST_SHA='b12c1919e395c6571df02f682ff293427b71f95d3ba7a81ed1b4ceddbc5987f2'
MATERIALIZER_SHA='46a4b1d00978e6046a3858660e1e7143a3f13ddf5e5fb0a6996babf639d5cdd1'
OWN_SOURCES={'recover_completed_run_hosted.py':'b9e5eb01d0e65764b0bf8a7251f149ff5c81e95fee75efe8d9b540a2576b6b02','derive_continuation.py':'c2d1d533bc41d83f72d4bc9bf4ec64b5f78194a84763bd942d92efa3df3ee682'}
def sha(raw):return hashlib.sha256(raw).hexdigest()
def digest(path):
 h=hashlib.sha256()
 with path.open('rb') as f:
  while chunk:=f.read(1<<20):h.update(chunk)
 return h.hexdigest()
def put(path,value):
 path.parent.mkdir(parents=True,exist_ok=True)
 raw=(json.dumps(value,sort_keys=True,separators=(',',':'))+'\n').encode()
 with path.open('xb') as f:f.write(raw);f.flush();os.fsync(f.fileno())
 return sha(raw)
def main():
 parser=argparse.ArgumentParser(description=__doc__)
 parser.add_argument('--artifact',type=Path,required=True)
 parser.add_argument('--repository',type=Path,required=True)
 args=parser.parse_args()
 package=Path(__file__).resolve().parent
 original=args.repository/'reproduction/actual196_ice21_continuation_41ada'
 assert sha((original/'manifest.json').read_bytes())==PACKET_MANIFEST_SHA
 assert sha((original/'materialize.py').read_bytes())==MATERIALIZER_SHA
 for name,pin in OWN_SOURCES.items():
  raw=(package/name).read_bytes();assert sha(raw)==pin,name;ast.parse(raw,filename=name)
 assert ROOT.is_dir() and not ROOT.is_symlink() and not any(ROOT.iterdir())
 subprocess.run([sys.executable,str(original/'materialize.py'),'--materialize','--root',str(ROOT)],check=True)
 assert args.artifact.stat().st_size==ARTIFACT_BYTES and digest(args.artifact)==ARTIFACT_SHA
 area=ROOT/'native_continuation_actions21';area.mkdir()
 rawdir=area/'raw_artifact';rawdir.mkdir()
 with zipfile.ZipFile(args.artifact) as archive:
  infos=archive.infolist();names=[row.filename for row in infos]
  assert len(names)==len(set(names))
  assert sum(row.file_size for row in infos)<(1<<30)
  for row in infos:
   name=PurePosixPath(row.filename)
   assert name.parts and not name.is_absolute() and '..' not in name.parts
   assert not row.flag_bits&1 and stat.S_IFMT(row.external_attr>>16)!=stat.S_IFLNK
   target=rawdir.joinpath(*name.parts)
   if row.is_dir():target.mkdir(parents=True,exist_ok=True);continue
   target.parent.mkdir(parents=True,exist_ok=True)
   with archive.open(row) as source,target.open('xb') as output:
    shutil.copyfileobj(source,output,1<<20)
   assert target.stat().st_size==row.file_size
 candidates=[p.parent for p in rawdir.rglob('run.json') if p.parent.name=='actions_51563774211_1']
 assert len(candidates)==1,candidates
 rd=candidates[0]
 cfg=json.loads((rd/'config.json').read_text());run=json.loads((rd/'run.json').read_text())
 assert cfg['protocol']=='warm-ice-one-owned-attempt-v3' and cfg['states']==21
 assert run['phase']=='FINISHED'
 inventory=[]
 for p in sorted(rd.rglob('*')):
  assert not p.is_symlink()
  if p.is_file():inventory.append(dict(path=str(p.relative_to(rd)),bytes=p.stat().st_size,sha256=digest(p)))
 invsha=put(area/'payload_inventory.json',inventory)
 for p in rawdir.rglob('*'):
  if p.is_file():p.chmod(0o444)
 for p in sorted((p for p in rawdir.rglob('*') if p.is_dir()),key=lambda x:len(x.parts),reverse=True):p.chmod(0o555)
 rawdir.chmod(0o555)
 destinations={'recover_completed_run_hosted.py':area/'recover_completed_run_hosted.py',
               'derive_continuation.py':ROOT/'native_artifact_recovery/derive_continuation.py'}
 for name,target in destinations.items():
  raw=(package/name).read_bytes();assert sha(raw)==OWN_SOURCES[name]
  target.parent.mkdir(parents=True,exist_ok=True)
  with target.open('xb') as f:f.write(raw)
 pin=dict(schema='p196-hosted-native21-artifact-readback-v1',run=51563774211,
  artifact_id=17759974122,artifact_sha256=ARTIFACT_SHA,artifact_bytes=ARTIFACT_BYTES,
  original_head='35928a26f15e4ba6f9368d2785b8ec28d20620eb',run_dir=str(rd),
  run_relative_to_artifact=str(rd.relative_to(rawdir)),payload_inventory_sha256=invsha,
  original_packet_manifest_sha256=PACKET_MANIFEST_SHA,hosted_sources=OWN_SOURCES,
  solver_started=False,new_trajectory_probes=0,raw_artifact_read_only=True)
 put(area/'native_artifact_readback.json',pin)
 print(json.dumps(pin,indent=2),flush=True)
if __name__=='__main__':main()
