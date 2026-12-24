"""Scoped compilation, official same-object replay, and imported axiom audit.
This does not replace or claim the repository's canonical verify.py gate.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib,json,os,re,resource,subprocess,sys,time
ROOT=Path(__file__).resolve().parents[3];LEAN=ROOT/'lean'
RUNTIME=Path('/workspace/scratch/ffba608bf883/native_runtime/runtime');HERE=Path(__file__).resolve().parent
OUT=HERE/'new_gates';OUT.mkdir(exist_ok=True)
ENV=dict(os.environ,LEAN_SYSROOT=str(RUNTIME/'toolchain'),LD_LIBRARY_PATH=str(RUNTIME/'toolchain/lib/lean')+os.pathsep+str(RUNTIME/'toolchain/lib'),PATH=str(RUNTIME/'toolchain/bin')+os.pathsep+os.environ['PATH'],
         LEAN_PATH=str(ROOT.parent/'x07-endpoint')+os.pathsep+str(LEAN)+os.pathsep+str(RUNTIME/'toolchain/lib/lean'))
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def limits():
    os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_AS,(2*1024**3,2*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
def call(command,log):
    start=time.monotonic()
    started_at=datetime.now(timezone.utc).isoformat()
    with log.open('w') as f:
        p=subprocess.run(command,cwd=LEAN,env=ENV,stdout=f,stderr=subprocess.STDOUT,
                         preexec_fn=limits,timeout=1200)
    return {'command':command,'returncode':p.returncode,'seconds':time.monotonic()-start,
            'started_at_utc':started_at,'finished_at_utc':datetime.now(timezone.utc).isoformat(),
            'completed_children_peak_rss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
            'log':str(log.relative_to(ROOT)),'log_sha256':sha(log)}
for mod in sys.argv[1:]:
    src=LEAN/Path(*mod.split('.')).with_suffix('.lean');obj=src.with_suffix('.olean')
    digest=sha(src);prefix=mod+'.'+digest[:12]
    accepted=False
    for prior in sorted(OUT.glob(prefix+'.attempt*.json')):
        old=json.loads(prior.read_text())
        if old.get('status')=='PASS_SCOPED' and obj.exists() and sha(obj)==old['object_sha256']:
            print(mod+': reused exact successful receipt',flush=True);accepted=True;break
    if accepted:continue
    attempt=1
    while Path(str(OUT/(prefix+'.attempt%03d'%attempt))+'.compile.log').exists():attempt+=1
    base=OUT/(prefix+'.attempt%03d'%attempt);receipt=Path(str(base)+'.json')
    Path(str(base)+'.source.lean.txt').write_text(src.read_text())
    ns=re.search(r'^namespace\s+(\S+)',src.read_text(),re.M).group(1)
    names=[ns+'.'+name for name in re.findall(r'^theorem\s+(\S+)',src.read_text(),re.M)]
    item={'module':mod,'source_sha256':digest,'source_path':str(src.relative_to(ROOT)),
          'endpoints':names,'resource_limits':{'address_space_bytes':2*1024**3,
          'cpu_seconds':1200,'wall_seconds':1200,'threads':1,'Elab.async':False},
          'lean_version':'4.19.0','canonical_gate':False}
    item['compile']=call([str(RUNTIME/'toolchain/bin/lean'),'-j1','-DElab.async=false',
                         '-DwarningAsError=true','-o',str(obj.relative_to(LEAN)),
                         str(src.relative_to(LEAN))],Path(str(base)+'.compile.log'))
    if item['compile']['returncode']:
        item['status']='COMPILE_FAILED';receipt.write_text(json.dumps(item,indent=2)+'\n')
        print(json.dumps(item),flush=True);raise SystemExit(1)
    item['object_sha256']=sha(obj)
    item['replay']=call([str(RUNTIME/'checker/.lake/build/bin/lean4checker'),mod],
                        Path(str(base)+'.replay.log'))
    if item['replay']['returncode']:
        item['status']='REPLAY_FAILED';receipt.write_text(json.dumps(item,indent=2)+'\n')
        print(json.dumps(item),flush=True);raise SystemExit(1)
    assert sha(src)==digest and sha(obj)==item['object_sha256']
    audit=Path(str(base)+'.Audit.lean.txt')
    audit.write_text('import '+mod+'\n'+'\n'.join('#print axioms '+n for n in names)+'\n')
    item['audit']=call([str(RUNTIME/'toolchain/bin/lean'),'-j1','-DElab.async=false',
                      '-DwarningAsError=true',str(audit)],Path(str(base)+'.audit.log'))
    audit_text=(ROOT/item['audit']['log']).read_text()
    inventories=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",audit_text)
    allowed={'propext','Classical.choice','Quot.sound'}
    for inv in inventories:
        assert {x.strip() for x in inv.split(',') if x.strip()} <= allowed,inv
    assert item['audit']['returncode']==0,audit_text
    assert len(inventories)+audit_text.count('does not depend on any axioms')==len(names),audit_text
    item['audit']['allowed_axioms_only']=True
    item['status']='PASS_SCOPED';receipt.write_text(json.dumps(item,indent=2)+'\n')
    print(json.dumps(item),flush=True)
