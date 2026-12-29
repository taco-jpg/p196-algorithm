from pathlib import Path
import hashlib, os, sys, subprocess, resource, json, shutil, re, time
base=Path.cwd()
providers=base.parent.parent/'rot-evidence'
spatial=base.parent.parent/'decimal-physical'
lean=Path(os.environ.get('P196_LEAN','../../lean-4.19.0-linux/bin/lean')).resolve()
checker=Path(os.environ.get('P196_CHECKER','../../rot-checker/.lake/build/bin/lean4checker')).resolve()
sha=lambda f:hashlib.sha256(Path(f).read_bytes()).hexdigest()
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
 resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
def run(phase,args):
 before=sha(src)
 t=time.monotonic()
 env=dict(os.environ,PATH=str(lean.parent)+':'+os.environ['PATH'],LEAN_PATH=':'.join(str(v) for v in [base,providers/'src',providers/'obj',spatial/'build']),LEAN_NUM_THREADS="1")
 p=subprocess.run(args,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env,timeout=1200,preexec_fn=limits)
 spent=round(time.monotonic()-t,6)
 (snap/(phase+'.log')).write_bytes(p.stdout)
 rec=dict(command=' '.join(map(str,args)),exit=p.returncode,seconds=spent,source=before,log=sha(snap/(phase+'.log')),object=sha(obj) if obj.exists() else None,lean_path=env['LEAN_PATH'],lean=sha(lean),checker=sha(checker))
 (snap/(phase+'.json')).write_text(json.dumps(rec,indent=2)+'\n')
 print(phase,p.returncode,spent,p.stdout.decode()[:4000],flush=True)
 assert before==sha(src)
 if p.returncode:sys.exit(p.returncode)
 if phase=='audit':
  txt=p.stdout.decode()
  assert txt.count('depends on axioms:')+txt.count('does not depend on any axioms')==audit.read_text().count('#print axioms')
  for a in re.findall(r'depends on axioms: \[([^\]]*)\]',txt):
   assert set(a.split(', ')) <= {'propext','Classical.choice','Quot.sound'}
assert sha(lean)=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert sha(checker)=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
assert sha(providers/'src/Cycle.olean')=='de3f67215cec0c42e867359620df00c094682927d5523747115a8a5b8c00b582'
assert sha(spatial/'build/W20Spatial/Inverse.olean')=='8fe3687907c98fe01ff3750637a76d1a0574cad31d546849e9b4ce846db32a35'
name=sys.argv[1]
module=name
src=Path(module.replace('.','/')+'.lean')
obj=src.with_suffix('.olean')
audit=Path(name+'Audit.lean')
stages=['compile','replay','audit']
first=stages.index(sys.argv[2]) if len(sys.argv)>2 else 0
snap=Path('logs')/(name+'-%02d'%(1+len(list(Path('logs').glob(name+'-*')))))
snap.mkdir(parents=True)
flags=[str(lean),'-D','Elab.async=false','-D','warningAsError=true','-j1']
if first==0:
 assert not obj.exists()
 assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',src.read_text())
 shutil.copy(src,snap/'source.lean.txt')
 run('compile',flags+['-o',str(obj),str(src)])
h=sha(obj)
if first<=1:
 run('replay',[str(checker),module])
 assert h==sha(obj)
shutil.copy(audit,snap/'audit.lean.txt')
run('audit',flags+[str(audit)])
assert h==sha(obj)
print('PASSED',name,'source',sha(src),'object',h,'audit',sha(audit))

