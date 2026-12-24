#!/usr/bin/env python3
"""Restore only already pinned checker/source bytes; never run a constructor."""
from pathlib import Path
import argparse, hashlib, json, os, subprocess, sys

def need(ok,message):
 if not ok:raise ValueError(message)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def main():
 p=argparse.ArgumentParser();p.add_argument('--root',type=Path,required=True);a=p.parse_args()
 package=Path(__file__).resolve().parent;repo=package.parents[1]
 raw=(package/'manifest.json').read_bytes();manifest=json.loads(raw)
 dispatch=json.loads((package/'dispatch.json').read_text())
 need(__debug__ and manifest['schema']=='p196-saved-direct22-proof-readback-v1','Wrong guarded readback')
 need(dispatch['attempt']==1 and dispatch['native_solver_calls']==0 and dispatch['manifest_git_blob']==blob(raw)==os.environ['P196_READBACK_MANIFEST_BLOB'],
  'Unbound dispatch')
 need(os.environ['GITHUB_REF_NAME']=='research/41ada-direct22-proof-readback','Wrong readback branch')
 parents=subprocess.check_output(['git','show','-s','--format=%P','HEAD'],text=True).strip().split()
 need(parents==[manifest['native_source_commit']],'Not the original single readback dispatch')
 for path,pin in manifest['source_files'].items():
  need(blob((package/path).read_bytes())==pin,'Readback source differs: '+path)
  if path.endswith('.py'):compile((package/path).read_bytes(),str(package/path),'exec')
 need(str(a.root)=='/workspace/scratch/41adaf5a294f' and a.root.is_dir() and not any(a.root.iterdir()),
  'A fresh owned workspace is required')
 base=repo/'reproduction/actual196_ice21_continuation_41ada'
 overlay=repo/'reproduction/actual196_direct_closure_41ada/packet'
 native=repo/'reproduction/actual196_direct22_41ada'
 for folder,pin in [(base,'b12c1919e395c6571df02f682ff293427b71f95d3ba7a81ed1b4ceddbc5987f2'),
  (overlay,'5e250848205acdb70ac239eac12b2768322feb760c0c819fb5773cd32c75f700'),
  (native,'38037b235108440cb27a07f6e4f8a975753acec2190571199b2a852838188ca1')]:
  need(sha((folder/'manifest.json').read_bytes())==pin,'Pinned inherited manifest differs')
 need(blob((base/'materialize.py').read_bytes())=='b7b47e8fdeded27b8c2178d2ed393db376190464','Original base materializer differs')
 need(blob((overlay/'materialize_overlay.py').read_bytes())=='a7380b3f037800ab699cefef015179a9b3641b1f','Original overlay materializer differs')
 subprocess.run([sys.executable,'-B',str(base/'materialize.py'),'--materialize','--root',str(a.root)],check=True)
 subprocess.run([sys.executable,'-B',str(overlay/'materialize_overlay.py'),'--materialize','--root',str(a.root)],check=True)
 data=json.loads((native/'manifest.json').read_text());written=[]
 for row in data['files']:
  path=Path(row['path'])
  need(not path.is_absolute() and '..' not in path.parts and path.parts[0]=='dfa196_search','Unsafe native source path')
  raw=(native/'source'/path).read_bytes()
  need(len(raw)==row['bytes'] and sha(raw)==row['sha256'],'Native source pin differs')
  target=a.root/path;target.parent.mkdir(parents=True,exist_ok=True)
  with target.open('xb') as stream:stream.write(raw);stream.flush();os.fsync(stream.fileno())
  if target.suffix=='.py':compile(raw,str(target),'exec')
  written.append(dict(path=str(path),sha256=sha(raw),bytes=len(raw)))
 result=dict(status='EXACT_EXISTING_CHECKERS_MATERIALIZED_NO_NATIVE_EXECUTION',native_source_commit=manifest['native_source_commit'],
  native_run=51587108787,readback_source_files=manifest['source_files'],new_native_files=written,
  native_solver_calls=0,lean_started=False)
 (a.root/'direct22_readback_preparation.json').write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps(result),flush=True)
if __name__=='__main__':main()
