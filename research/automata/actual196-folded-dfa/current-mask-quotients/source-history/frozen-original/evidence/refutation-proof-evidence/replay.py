from pathlib import Path
import os,sys,subprocess,hashlib,json,time,resource
ROOT=Path('/tmp/p196-r532');PROJ=ROOT/'lean';E=ROOT/'refutation-proof-evidence'
module=sys.argv[1];label=sys.argv[2]
folder=E/(module.split('.')[-1]+'-'+label)
r=json.loads((folder/'receipt.json').read_text());assert r['status']=='compiled'
obj=Path(r['object']);assert hashlib.sha256(obj.read_bytes()).hexdigest()==r['object_sha256']
env=os.environ.copy();env['PATH']='/tmp/lean-4.19.0-linux/bin:/usr/local/bin:/usr/bin:/bin'
checker='/workspace/scratch/p196-manager365-native-recovery/runtime36/checker/.lake/build/bin/lean4checker'
cmd=['lake','env',checker,module];t0=time.monotonic()
with (folder/'replay.stdout').open('w') as out,(folder/'replay.stderr').open('w') as err:
 p=subprocess.run(cmd,cwd=PROJ,env=env,stdout=out,stderr=err,timeout=1200)
r['replay']={'command':cmd,'exit_code':p.returncode,'elapsed_seconds':time.monotonic()-t0,'max_rss_kb':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'checker_sha256':hashlib.sha256(Path(checker).read_bytes()).hexdigest(),'object_after_sha256':hashlib.sha256(obj.read_bytes()).hexdigest()}
assert r['replay']['object_after_sha256']==r['object_sha256']
r['status']='compiled_and_replayed' if p.returncode==0 else 'replay_failed'
(folder/'receipt.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps({'module':module,'status':r['status'],'replay':r['replay']}));sys.exit(p.returncode)
