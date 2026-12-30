from pathlib import Path
import os, time, subprocess, hashlib, sys, re, shutil, json
sys.path.insert(0,'../decimal-audit/tools')
from lean_source import strip
name,num=sys.argv[1:3]
src=Path(name+'.lean')
ole=Path('objects')/(name+'.olean')
audit=Path(name+'Audit.lean')
def sha(f):return hashlib.sha256(Path(f).read_bytes()).hexdigest()
srcHash=sha(src)
def run(cmd,phase):
 log=Path('receipts')/(name+'.'+num+'.'+phase+'.log')
 if log.exists(): raise RuntimeError(str(log))
 t=time.monotonic()
 with log.open('w') as out:
  print('command:', ' '.join(cmd),'\nsource sha256:',srcHash,file=out,flush=True)
  p=subprocess.run(cmd,stdout=out,stderr=subprocess.STDOUT,timeout=1200)
  assert srcHash==sha(src)
  print('exit:',p.returncode,'seconds:',round(time.monotonic()-t,5),file=out)
  if ole.exists():print('object sha256:',sha(ole),file=out)
 print(log.read_text()[-3700:],flush=True)
 if p.returncode!=0:
  shutil.copy(src,Path('attempts')/(name+'.'+num+'.lean.in'))
  sys.exit(p.returncode)
if '--audit-only' not in sys.argv:run(['lean','-j1','-s131072','-o',str(ole),str(src)],'compile')
compiled=sha(ole)
if '--audit-only' not in sys.argv:run([os.environ['CHECKER'],'-v',name],'replay')
assert compiled==sha(ole)
ns='Fusion196.ExactJoin'
names=re.findall(r'^theorem\s+(\S+)',strip(src.read_text()),re.M)
audit.write_text('import '+name+'\nopen '+ns+'\n'+'\n'.join('#check '+ns+'.'+n+'\n#print axioms '+ns+'.'+n for n in names)+'\n')
run(['lean','-j1','-s131072',str(audit)],'audit')
assert compiled==sha(ole)
s=(Path('receipts')/(name+'.'+num+'.audit.log')).read_text()
assert len(names)==s.count('depends on axioms')+s.count('does not depend on any axioms')
assert all(set(g.replace(' ','').split(','))<={'propext','Classical.choice','Quot.sound'} for g in re.findall(r'depends on axioms: \[([^\]]*)\]',s))
print('VERIFIED',name,len(names),'source',srcHash,'object',compiled,flush=True)
