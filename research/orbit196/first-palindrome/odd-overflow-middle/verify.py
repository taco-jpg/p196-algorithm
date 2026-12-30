from pathlib import Path
import hashlib, os, sys, subprocess, resource, json, shutil, re, time
base=Path.cwd()
providers=base/'imports'
lean=Path(os.environ.get('P196_LEAN','../../lean-4.19.0-linux/bin/lean')).resolve()
checker=Path(os.environ.get('P196_CHECKER','../../rot-checker/.lake/build/bin/lean4checker')).resolve()
sha=lambda f:hashlib.sha256(Path(f).read_bytes()).hexdigest()
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
 resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
def run(phase,args):
 before=sha(src)
 t=time.monotonic()
 env=dict(os.environ,PATH=str(lean.parent)+':'+os.environ['PATH'],LEAN_PATH=str(base)+':'+str(providers),LEAN_NUM_THREADS="1")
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
for f,h in [('Foundations/LychrelDigitSums','a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'),('Direct196Overflow/CarryPartition','2b7e33dc2cb2161ffb78927914325275522ee6bd2908d46a08a092a4a984e8a3'),('Drafts/ResearchMainExistenceAttempt/PrefixObstruction','d9d0de75de2312341174a403f67b2deedf7396f688b79fc5636dae7a69484e92')]:
 assert sha(providers/('P196/'+f+'.olean'))==h
assert sha('P196/Direct196Overflow/StrideCounts.olean')=='afc01c06cf8ef46fe5cfc91b48e496249fe320e84efc5e90b2316349f8e92d4e'
assert sha('P196/Direct196Overflow/CanonicalGap.olean')=='8d243c4910b92c459336207fe5e885a5c378503ebd4891d80e8370da9cb67cc4'
assert sha('P196/Direct196Overflow/BinaryCode.olean')=='85a749bad581970f00181b101736edea1bfb186353da9838c54bc489f7cf96c4'
name=sys.argv[1]
if name=='OddProfileOrbit':
 assert sha('P196/Direct196Overflow/BinaryFrontier.olean')=='08ea1c6125a10bfbeb27730b299971ba095a9d3f6cdcc7c6e35c1b771a25ec52'
 assert sha('P196/Direct196Overflow/BinaryOrbit.olean')=='120074df1baab2726998ab2bd154fb577fe918a49c42f4a1df1df6431d97720f'
 assert sha('P196/Direct196Overflow/OddProfile.olean')=='78ca1f647658b42f3a6b7ca62150d1cfc47a57c394d34dc8937a6b266a804e11'
 assert sha('P196/Direct196Overflow/OddProfileCut.olean')=='3950dbd1fe2561a89391fcaca3ab1c39c859619a78ba001823074fb3f4cd630f'
module='P196.Direct196Overflow.'+name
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
