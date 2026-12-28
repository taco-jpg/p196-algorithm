from pathlib import Path
import json, hashlib, shutil
ROOT=Path('/workspace/scratch/p196-direct386-original8-L-native-v105')
RUNROOT=ROOT/'modules/GrowingSixteenFourthProfiles/attempt-0001'
INTAKE=json.loads((ROOT/'CFFF_INTAKE.json').read_text())
INDEX=json.loads((ROOT/'SOURCE_INDEX.json').read_text())
DONOR=Path('/workspace/scratch/p196-root370-first-j-six-actual-K-native-v104')
def pin(p):
 p=Path(p); size=p.stat().st_size; s=hashlib.sha256(); g=hashlib.sha1(b'blob '+str(size).encode()+b'\0'); n=0
 with p.open('rb') as f:
  while True:
   b=f.read(1024*1024)
   if not b:break
   s.update(b);g.update(b);n+=len(b)
 assert n==size
 return {'path':str(p),'bytes':n,'sha256':s.hexdigest(),'git_blob':g.hexdigest()}
def write(p,x):
 p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('x',encoding='utf8',newline='\n') as f:f.write(json.dumps(x,indent=2)+'\n')
assert not RUNROOT.exists(), 'Do not repeat materialization'
RUNROOT.mkdir(parents=True)
source=INDEX[INTAKE['module']]
assert source['pin']['git_blob']==INTAKE['source']
rel=Path(*INTAKE['module'].split('.')).with_suffix('.lean')
sp=RUNROOT/'sources'/rel;sp.parent.mkdir(parents=True,exist_ok=True);sp.write_text(source['raw'])
ap=RUNROOT/'audit/ImportedAudit.lean';ap.parent.mkdir(parents=True,exist_ok=True);ap.write_text(INTAKE['audit']['raw'])
assert pin(sp)['git_blob']==INTAKE['source']
assert pin(ap)['git_blob']==INTAKE['audit']['pin']['git_blob']
result=json.loads((DONOR/'RESULT.json').read_text())
assert result['status']=='THREEPASS_EXACT_SELECTED_TARGET'
foundation=next(x for x in result['accepted_additional_dependencies'] if x['module']=='P196.Foundations.LychrelDigitSums')
deps={}
for kind,base in [('source','sources'),('object','objects')]:
 old=foundation[kind];q=Path(old['path']);assert pin(q)['sha256']==old['sha256']
 dest=RUNROOT/base/('P196/Foundations/LychrelDigitSums.lean' if kind=='source' else 'P196/Foundations/LychrelDigitSums.olean')
 dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(q,dest)
 deps[kind]=pin(dest);assert deps[kind]['sha256']==old['sha256']
runtime=result['runtime']
input_data={'schema':'direct386-first-original8-L-missing-core-input-v1','root':str(RUNROOT),'module':INTAKE['module'],
 'source':source['raw'],'sourcePin':pin(sp),'audit':INTAKE['audit']['raw'],'auditPin':pin(ap),
 'dependency':{'sourceSHA256':deps['source']['sha256'],'objectSHA256':deps['object']['sha256'],'acceptedKey':{'authority':pin(DONOR/'RESULT.json'),'module':foundation['module'],'selected':foundation}},
 'compiler':runtime['compiler']['path'],'compilerSHA256':runtime['compiler']['sha256'],
 'checker':runtime['checker']['path'],'checkerSHA256':runtime['checker']['sha256'],'sysroot':runtime['sysroot'],
 'claim':INTAKE['claim'],'bounds':INTAKE['budgets'],
 'endpoints':['P196.Direct196Nongrowth.GrowingSixteenFourthProfiles.growing_sixteen_fourth_profiles'],
 'prior_native_calls':0,'prior_native_charges':{'active_seconds':0.0,'cleanup_seconds':0.0,'scope':INTAKE['prior_invocation_visibility']},
 'source_revision':'exact original cfff7593; no source or audit changes','source_peer':INTAKE['source_peer']}
write(RUNROOT/'INPUT.json',input_data)
write(RUNROOT/'MATERIALIZATION.json',{'schema':'direct386-native-materialization-v1','root':str(RUNROOT),'source':pin(sp),'audit':pin(ap),'dependency_source':deps['source'],'dependency_object':deps['object'],'additional_dependencies':[],'provider_builds':0,'native_processes':0})
runner=Path('/workspace/scratch/p196-root370-first-j-six-actual-L-native-v104/RUN.py').read_text()
runner=runner.replace('verification387-direct-native','direct386-original8-L-native').replace('"operator":387','"operator":386')
runner=runner.replace('total=0.0; cleanup_total=0.0; stages=[]; same_object=None','total=float((p.get("prior_native_charges") or {}).get("active_seconds",0.0)); cleanup_total=float((p.get("prior_native_charges") or {}).get("cleanup_seconds",0.0)); stages=[]; same_object=None')
assert '"operator":387' not in runner
(RUNROOT/'RUN.py').write_text(runner)
print(json.dumps({'root':str(RUNROOT),'source':pin(sp),'audit':pin(ap),'input':pin(RUNROOT/'INPUT.json'),'runner':pin(RUNROOT/'RUN.py'),'native_processes':0},indent=2))
