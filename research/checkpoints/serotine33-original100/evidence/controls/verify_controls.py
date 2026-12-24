#!/usr/bin/env python3
"""Official SAME-object replay and a separate imported axiom audit."""
import hashlib,json,os,resource,subprocess,time
from pathlib import Path
ROOT=Path('/workspace/scratch/28b42a0e9b1e/work')
LOGROOT=ROOT/'controls'
SOURCE=ROOT/'lean/P196/Direct196History100/Controls.lean'
OBJECT=SOURCE.with_suffix('.olean')
SCALAR=SOURCE.with_name('Scalar.lean')
SCALAR_OBJECT=SCALAR.with_suffix('.olean')
CHECKER=Path('/tmp/lean419-r11/lean4checker/.lake/build/bin/lean4checker')
ENDPOINTS=['canonical_source','original_word','actual_carries','actual_overflow','projected_pairs_allowed','actual_next_word','actual_next_center','actual_next_canonical','actual_next_center_not_low','projected_pairs_not_sufficient']
AUDIT=LOGROOT/'ImportedAudit.lean'
AUDIT.write_text('import P196.Direct196History100.Controls\n'+'\n'.join('#print axioms Direct196History100.Controls.'+x for x in ENDPOINTS)+'\n')
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(3*1024**3,3*1024**3))
env=os.environ.copy()
env.update({'LEAN_PATH':str(ROOT/'lean'),'LEAN_NUM_THREADS':'1','LEAN_SYSROOT':'/tmp/lean419-r11','PATH':'/tmp/lean419-r11/bin:'+env.get('PATH','')})
assert OBJECT.is_file()
original=digest(OBJECT)
commands={
 'official_replay':['timeout','1200',str(CHECKER),'-v','P196.Direct196History100.Controls'],
 'imported_audit':['timeout','1200','/tmp/lean419-r11/bin/lean','-j1','-DwarningAsError=true',str(AUDIT)]
}
receipt={'source_sha256':digest(SOURCE),'object_sha256_before':original,'foundation_source_sha256':digest(ROOT/'lean/P196/Foundations/LychrelDigitSums.lean'),'foundation_object_sha256':digest(ROOT/'lean/P196/Foundations/LychrelDigitSums.olean'),'scalar_source_sha256':digest(SCALAR),'scalar_object_sha256':digest(SCALAR_OBJECT),'checker_sha256':digest(CHECKER),'checker_commit':subprocess.run(['git','-C','/tmp/lean419-r11/lean4checker','rev-parse','HEAD'],capture_output=True,text=True,check=True).stdout.strip(),'environment':{k:env[k] for k in ['LEAN_PATH','LEAN_NUM_THREADS','LEAN_SYSROOT']},'cwd':str(ROOT/'lean'),'address_space_limit_bytes':3*1024**3,'stages':{}}
for label,cmd in commands.items():
 start=time.monotonic()
 with (LOGROOT/(label+'.log')).open('wb') as log:
  proc=subprocess.run(cmd,cwd=ROOT/'lean',env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=limits)
 receipt['stages'][label]={'command':cmd,'elapsed_seconds':time.monotonic()-start,'returncode':proc.returncode,'log':str(LOGROOT/(label+'.log'))}
 (LOGROOT/'verification.json').write_text(json.dumps(receipt,indent=2)+'\n')
 print(label,proc.returncode,flush=True)
 if proc.returncode != 0:
  print((LOGROOT/(label+'.log')).read_text())
  raise SystemExit(proc.returncode)
receipt['object_sha256_after']=digest(OBJECT)
receipt['source_sha256_after']=digest(SOURCE)
assert receipt['object_sha256_after']==original,'Object changed during verification'
text=(LOGROOT/'imported_audit.log').read_text()
for endpoint in ENDPOINTS:
 assert "'Direct196History100.Controls."+endpoint+"'" in text,endpoint
for line in text.splitlines():
 if 'depends on axioms:' in line:
  names=line.split('[',1)[1].split(']',1)[0].split(',')
  assert set(s.strip() for s in names)<= {'propext','Classical.choice','Quot.sound'},line
 assert 'sorryAx' not in line and 'error:' not in line,line
receipt['status']='new_target_replay_and_imported_audit_pass'
receipt['endpoints']=ENDPOINTS
(LOGROOT/'verification.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2))
print(text)
