from pathlib import Path
import os,subprocess,time,json,resource,hashlib
p=Path(__file__).resolve().parent
rt=Path('/workspace/scratch/ffba608bf883/native_runtime/runtime')
env=os.environ.copy()
env['PATH']=str(rt/'toolchain/bin')+':'+env['PATH']
env['LEAN_PATH']=str(p)
env['LEAN_NUM_THREADS']='1'
def digest(q):
 b=q.read_bytes()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
obj=p/'P196/DeletionRankFinite.olean'
assert not obj.exists()
assert digest(p/'P196/DeletionRankFinite.lean')['sha256']=='abd9c25b6634619025e0a5c61246d04bf13edce10a44d0bb7b1b5a607c5c61d7'
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
 resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
report={'schema':'p196-lost-object-restoration-1','reason':'One authorized restoration after original verified object was lost with /tmp reset. No new mathematical credit.','source':digest(p/'P196/DeletionRankFinite.lean'),'stages':[]}
stages=[
 ('compile',[str(rt/'toolchain/bin/lean'),'-DwarningAsError=true','-o','P196/DeletionRankFinite.olean','P196/DeletionRankFinite.lean']),
 ('replay',[str(rt/'checker/.lake/build/bin/lean4checker'),'P196.DeletionRankFinite']),
 ('audit',[str(rt/'toolchain/bin/lean'),'-DwarningAsError=true','Audit.lean'])]
def save():
 (p/'reconstruction-receipt.json').write_text(json.dumps(report,indent=2)+'\n')
save()
for name,cmd in stages:
 t=time.monotonic()
 out=p/(name+'.stdout.log');err=p/(name+'.stderr.log')
 with out.open('xb') as o,err.open('xb') as e:
  c=subprocess.run(cmd,cwd=p,env=env,stdout=o,stderr=e,timeout=1210,preexec_fn=limits)
 report['stages'].append({'name':name,'command':cmd,'cwd':str(p),'exit_code':c.returncode,'wall_seconds':time.monotonic()-t,'cumulative_children_peak_rss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'stdout':digest(out),'stderr':digest(err)})
 if obj.exists():
  report['object']=digest(obj)
  report['matches_original_object']=report['object']['sha256']=='09f2ba6f768dcbd8bbea8a5e95056e100f378200801e9bb60e34369a643365da'
 save()
 if c.returncode:raise SystemExit(c.returncode)
report['status']='COMPLETE'
save()
print(json.dumps(report))
