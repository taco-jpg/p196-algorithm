#!/usr/bin/env python3
"""Reproduce the frozen canonical121 continuation with pinned source identities."""
from pathlib import Path
import argparse,base64,gzip,hashlib,json,os,re,shutil,subprocess,tempfile,time

ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--lean',default='lean')
ap.add_argument('--checker',default='lean4checker')
ap.add_argument('--reuse-dir',type=Path)
ap.add_argument('--work',type=Path)
ap.add_argument('--check-only',action='store_true')
args=ap.parse_args()
packet=Path(__file__).resolve().parent
manifest=json.loads((packet/'manifest.json').read_text())
digest=lambda data:hashlib.sha256(data).hexdigest()
modules={}
for name,item in manifest['dependencies'].items():
 modules[name]={**item,'source':packet/item['source_path'],'new':False}
for name,item in manifest['new_modules'].items():
 modules[name]={**item,'source':packet/(name+'.lean.in'),'new':True}
for name,item in modules.items():
 assert digest(item['source'].read_bytes())==item['source_sha256'],('source',name)
 if item['new']:
  audit=packet/(name+'Audit.lean.in')
  assert digest(audit.read_bytes())==item['audit_sha256'],('audit',name)
  obj=gzip.decompress(base64.b64decode((packet/'objects'/(name+'.olean.gz.b64')).read_bytes()))
  assert digest(obj)==item['object_sha256'],('object',name)
print('Validated',len(modules),'source modules and 5 saved new objects.',flush=True)
if args.check_only:
 raise SystemExit(0)
lean=shutil.which(args.lean) or args.lean
checker=shutil.which(args.checker) or args.checker
version=subprocess.check_output([lean,'--version'],text=True)
assert 'version 4.19.0,' in version,version
work=args.work.resolve() if args.work else Path(tempfile.mkdtemp(prefix='canonical121-replay-'))
work.mkdir(parents=True,exist_ok=True)
env=os.environ.copy();env['LEAN_PATH']=str(work);env['LEAN_NUM_THREADS']='1'
env['PATH']=str(Path(lean).resolve().parent)+os.pathsep+env.get('PATH','')
for name,item in modules.items():
 dest=work/(name.replace('.','/')+'.lean');dest.parent.mkdir(parents=True,exist_ok=True)
 shutil.copyfile(item['source'],dest)
 if item['new']:shutil.copyfile(packet/(name+'Audit.lean.in'),work/(name+'Audit.lean'))
done=set();visiting=set();order=[]
def visit(name):
 if name in done:return
 assert name not in visiting,('import cycle',name)
 visiting.add(name)
 for line in modules[name]['source'].read_text().splitlines():
  if line.startswith('import '):
   for dep in line[7:].split():
    if dep in modules:visit(dep)
    else:assert dep=='Std' or dep.startswith(('Std.','Lean.')) or dep=='Lean',('missing import',name,dep)
 visiting.remove(name);done.add(name);order.append(name)
for name in modules:visit(name)
receipts=[]
def run(name,stage,command):
 log=work/'verification'/(name+'.'+stage+'.log');log.parent.mkdir(exist_ok=True)
 start=time.monotonic()
 with log.open('w') as output:
  output.write('COMMAND '+json.dumps(command)+'\n');output.flush()
  code=subprocess.run(command,cwd=work,env=env,stdout=output,stderr=subprocess.STDOUT,timeout=1200).returncode
  elapsed=time.monotonic()-start;output.write(f'\nEXIT {code}\nELAPSED_SECONDS {elapsed:.6f}\n')
 receipts.append({'module':name,'stage':stage,'command':command,'exit':code,'elapsed_seconds':elapsed,'log':str(log)})
 (work/'verification.json').write_text(json.dumps(receipts,indent=2)+'\n')
 print(name,stage,'exit',code,flush=True)
 if code:raise SystemExit(code)
for name in order:
 item=modules[name];rel=name.replace('.','/');obj=work/(rel+'.olean')
 reused=False
 if not item['new'] and args.reuse_dir:
  cached=args.reuse_dir/(rel+'.olean')
  if cached.exists() and digest(cached.read_bytes())==item['object_sha256']:
   shutil.copyfile(cached,obj);reused=True
 if not reused:run(name,'compile',[lean,'-DwarningAsError=true','-DElab.async=false','-j1','-o',rel+'.olean',rel+'.lean'])
 assert digest(obj.read_bytes())==item['object_sha256'],('object identity',name)
 if item['new']:
  run(name,'replay',[checker,name])
  run(name,'audit',[lean,'-DwarningAsError=true','-DElab.async=false','-j1',name+'Audit.lean'])
  log=(work/'verification'/(name+'.audit.log')).read_text()
  for endpoint,expected in item['axioms'].items():
   found=re.search("'"+re.escape(endpoint)+"' depends on axioms: \\[([^\\]]*)\\]",log)
   if found:actual=[v.strip() for v in found.group(1).split(',') if v.strip()]
   else:
    assert "'"+endpoint+"' does not depend on any axioms" in log,endpoint
    actual=[]
   assert set(actual)==set(expected),(endpoint,actual,expected)
  assert digest(obj.read_bytes())==item['object_sha256'],('object changed',name)
print('Verified all 26 endpoints. P196 remains undecided. Evidence:',work,flush=True)
