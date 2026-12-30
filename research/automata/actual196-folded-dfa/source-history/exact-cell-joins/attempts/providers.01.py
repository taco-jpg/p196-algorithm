from pathlib import Path
import os, subprocess, sys, hashlib, json, time
root=Path('../decimal-audit/lean')
core=Path(os.environ['CORE'])
out=Path('objects').resolve()
seen=set()
def load(module):
 if module in seen:return
 seen.add(module)
 p=Path(module.replace('.','/'))
 s=root/p.with_suffix('.lean')
 f=out/p.with_suffix('.olean')
 common=core/p.with_suffix('.olean')
 if common.is_file():
  print('Using shared',module,flush=True);return
 for l in s.read_text().splitlines():
  if l.startswith('import P196.'):load(l.split()[1])
 if f.exists():return
 f.parent.mkdir(exist_ok=True,parents=True)
 assert subprocess.check_output(['git','-C',str(root),'rev-parse','HEAD:'+str('lean/'+p.as_posix()+'.lean')],text=True).strip()==subprocess.check_output(['git','hash-object',s],text=True).strip()
 cmd=['lean','-j2','-o',str(f),str(p.with_suffix('.lean'))]
 print('Recovering missing import only',module,cmd,flush=True)
 subprocess.run(cmd,cwd=root,check=True,timeout=1200)
 print('stored',module,hashlib.sha256(f.read_bytes()).hexdigest(),flush=True)
for x in sys.argv[1:]:load(x)
