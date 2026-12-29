from pathlib import Path
import hashlib,json,os,resource,subprocess,sys,time
root=Path(__file__).resolve().parent
label=sys.argv[1]
command=sys.argv[2:]
record=root/(label+'.json')
if record.exists():
    raise SystemExit('Stage receipt exists; choose a new label')
env=os.environ.copy()
env['PATH']='/tmp/lean-4.19.0-linux/bin:'+env.get('PATH','')
env['LEAN_PATH']=str(root)+':/workspace/scratch/2636d75f0462/p5_growing:/workspace/scratch/03204fd2f5d1/o11-native/objects'
def identity(p):
    b=p.read_bytes()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
source=root/'P5GrowingWidthBounds.lean'
(root/'revisions').mkdir(exist_ok=True)
snapshot=root/'revisions'/(label+'.lean.txt')
snapshot.write_bytes(source.read_bytes())
objects=lambda:{str(p):identity(p) for p in (root/'P5GrowingWidthBounds.olean',) if p.exists()}
result={'label':label,'command':command,'cwd':str(root),'LEAN_PATH':env['LEAN_PATH'],
        'source':identity(source),'source_snapshot':str(snapshot.relative_to(root)),
        'objects_before':objects(),'limits':{'address_space_bytes':8*1024**3,'cpu_seconds':1200,'wall_seconds':1200}}
record.write_text(json.dumps(result,indent=2)+'\n')
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
t=time.monotonic()
with (root/(label+'.stdout.log')).open('wb') as out,(root/(label+'.stderr.log')).open('wb') as err:
    try:
        code=subprocess.run(command,cwd=root,env=env,stdout=out,stderr=err,timeout=1200,preexec_fn=limits).returncode
    except subprocess.TimeoutExpired:
        code='WALL_TIMEOUT'
result.update({'returncode':code,'seconds':time.monotonic()-t,'objects_after':objects(),
               'stdout':label+'.stdout.log','stderr':label+'.stderr.log'})
record.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'label':label,'returncode':code,'seconds':result['seconds']}))
print((root/(label+'.stdout.log')).read_text())
print((root/(label+'.stderr.log')).read_text())
