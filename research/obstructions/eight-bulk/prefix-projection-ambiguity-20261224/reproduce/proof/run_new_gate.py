from pathlib import Path
import os,json,hashlib,subprocess,resource,time,sys
ROOT=Path('/workspace/scratch/ee28969dc423')
SRC=ROOT/'proof';OBJ=ROOT/'object_overlay';OUT=ROOT/'evidence'/'new_gate';OUT.mkdir(parents=True,exist_ok=True)
LEAN='/tmp/lean419-r11/bin/lean';CHECKER='/tmp/lean419-r11/lean4checker/.lake/build/bin/lean4checker'
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
manifest=json.loads((ROOT/'evidence/dependencies.json').read_text())
for p in manifest['pairs']:
 for key,ext in [('source','.lean'),('object','.olean')]:
  source=Path(p[key]); assert sha(source)==p[key+'_sha256'],p['module']
  target=OBJ/Path(*p['module'].split('.')).with_suffix(ext);target.parent.mkdir(parents=True,exist_ok=True)
  if target.exists(): assert sha(target)==sha(source)
  else: os.link(source,target)
base='P196.NeutralNineCap.EightBulkSuffixProjectionAmbiguity'
basepath=Path(*base.split('.'))
for ext in ['.lean','.olean']:
 target=OBJ/basepath.with_suffix(ext);source=SRC/basepath.with_suffix(ext)
 if not target.exists(): os.link(source,target)
 else: assert sha(target)==sha(source)
ENV=os.environ.copy();ENV['LEAN_PATH']=str(OBJ);ENV['LEAN_NUM_THREADS']='1';ENV['PATH']='/tmp/lean419-r11/bin:'+ENV['PATH']
def limit():
 resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
 resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
def run(stage,command,module):
 stem=stage+'-'+module.split('.')[-1]; n=1
 source=SRC/Path(*module.split('.')).with_suffix('.lean'); obj=OBJ/Path(*module.split('.')).with_suffix('.olean')
 for old in sorted(OUT.glob(stem+'-*.json')):
  prior=json.loads(old.read_text())
  if prior.get('returncode')==0 and prior.get('source_sha256')==sha(source) and obj.exists() and prior.get('object_after_sha256')==sha(obj):
   assert sha(prior['log'])==prior['log_sha256']
   print(json.dumps({'stage':stage,'module':module,'status':'REUSED_EXACT_SUCCESS','receipt':str(old)}),flush=True)
   return prior
 while any(OUT.glob(stem+f'-{n:03}.*')): n+=1
 ident=stem+f'-{n:03}'; started=time.time()
 source=SRC/Path(*module.split('.')).with_suffix('.lean'); obj=OBJ/Path(*module.split('.')).with_suffix('.olean')
 record={'stage':stage,'module':module,'command':command,'cwd':str(SRC),'environment':{'LEAN_PATH':str(OBJ),'LEAN_NUM_THREADS':'1','PATH':ENV['PATH']},'source_sha256':sha(source),'object_before_sha256':sha(obj) if obj.exists() else None,'limits':{'memory_bytes':8*1024**3,'cpu_seconds':1200},'compiler_version':subprocess.check_output([LEAN,'--version'],text=True).strip()}
 (OUT/(ident+'.source.lean')).write_bytes(source.read_bytes())
 with (OUT/(ident+'.log')).open('wb') as log:
  p=subprocess.run(command,cwd=SRC,env=ENV,stdout=log,stderr=subprocess.STDOUT,preexec_fn=limit,timeout=1260)
 record.update(returncode=p.returncode,elapsed_seconds=time.time()-started,log=str(OUT/(ident+'.log')),log_sha256=sha(OUT/(ident+'.log')),object_after_sha256=sha(obj) if obj.exists() else None)
 (OUT/(ident+'.json')).write_text(json.dumps(record,indent=2)+'\n')
 print(json.dumps({'stage':stage,'module':module,'returncode':p.returncode,'elapsed_seconds':record['elapsed_seconds'],'receipt':str(OUT/(ident+'.json'))}),flush=True)
 if p.returncode:
  print((OUT/(ident+'.log')).read_text()[-15000:]);sys.exit(p.returncode)
 return record
mode=sys.argv[1] if len(sys.argv)>1 else 'compile'
mod='P196.NeutralNineCap.EightBulkSuffixStateAmbiguity'
if mode=='compile':
 obj=OBJ/Path(*mod.split('.')).with_suffix('.olean')
 if obj.exists(): obj.unlink()
 run('compile',[LEAN,'-j1','-DwarningAsError=true','-o',str(obj),str(Path(*mod.split('.')).with_suffix('.lean'))],mod)
elif mode=='verify':
 for module in [base,mod]:
  r=run('replay',[CHECKER,module],module)
  assert r['object_before_sha256']==r['object_after_sha256']
  source=SRC/Path(*module.split('.')).with_suffix('.lean')
  ns='NeutralNineCap.'+module.split('.')[-1]
  endpoints=[line.split()[-1] for line in source.read_text().splitlines() if line.startswith('#print axioms ')]
  audit=SRC/('Audit'+module.split('.')[-1]+'.lean')
  audit.write_text('import '+module+'\nset_option Elab.async false\n'+''.join('#print axioms '+ns+'.'+x+'\n' for x in endpoints))
  r=run('audit',[LEAN,'-j1','-DwarningAsError=true',str(audit)],module)
  text=Path(r['log']).read_text()
  assert 'sorryAx' not in text
  print(text,flush=True)
