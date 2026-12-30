import os,re,sys,subprocess,hashlib,time,shutil,json
from pathlib import Path
name,version=sys.argv[1:3]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
src=Path(name+'.lean')
obj=Path('objects') / (name+'.olean')
audit=Path(name+'Audit.lean')
ns='Fusion196.AnchoredBudget'
def check(phase,cmd):
 log=Path('receipts')/(name+'-'+version+'-'+phase+'.txt')
 start=time.monotonic()
 with log.open('x') as out:
  print('$',' '.join(cmd),file=out,flush=True)
  print('source sha256',sha(src),file=out,flush=True)
  p=subprocess.run(cmd,stdout=out,stderr=subprocess.STDOUT,timeout=1200)
  print('elapsed',round(time.monotonic()-start,5),'exit',p.returncode,file=out)
  if obj.exists():print('object sha256',sha(obj),file=out)
 t=log.read_text()
 print(t if phase!='audit' else t[-1200:],flush=True)
 if p.returncode:
  shutil.copyfile(src,Path('attempts')/(name+'-'+version+'.lean.in'))
  sys.exit(p.returncode)
 return t
check('compile',['lean','-j1','-DwarningAsError=true','-o',str(obj),str(src)])
digest=sha(obj)
check('replay',[os.environ['CHECKER'],'-v',name])
names=re.findall(r'^theorem\s+(\S+)',src.read_text(),re.M)
audit.write_text('import '+name+'\n'+'\n'.join('#check '+ns+'.'+x+'\n#print axioms '+ns+'.'+x for x in names)+'\n')
r=check('audit',['lean','-j1','-DwarningAsError=true',str(audit)])
assert digest==sha(obj)
assert len(names)==r.count('depends on axioms')+r.count('does not depend on any axioms')
assert all(set(x.replace(' ','').split(','))<= {'propext','Classical.choice','Quot.sound'} for x in re.findall(r'depends on axioms: \[([^\]]*)\]',r))
print('PASS',name,names,'source',sha(src),'object',digest)
