#!/usr/bin/env python3
"""Exact byte-copy restoration only. No codecs, compiler, checker, or parent replay."""
from pathlib import Path
import hashlib,json,os,re,stat

DURABLE=Path('/workspace/scratch/p196-manager365-native-recovery/recovered158-construction')
OLD=Path('/workspace/scratch/p196-manager365-native-recovery/recovered153-construction/cp157-nine-sixteen-continuation-initial')
BASE=Path('/dev/shm/p196_2fda_native149/recovered158-construction')
PRIOR=Path('/dev/shm/p196_2fda_native149/restored-live77/construction')
ADDITIONS=Path('/dev/shm/p196_2fda_native149/restored-live79/additions')
MODULE='P196.Actual196TwoFourteenOuterOneZeroNineSixteenContinuation'
LAST='P196.Actual196TwoFourteenOuterOneZeroNineSixteenRestriction'
MANIFEST={'blob':'10fcb96a65a5f72945442ee78c690abc99fa37db','sha256':'96dc0ffa4c670f059578e59eaaa22ab4ac71b60c8eba59b39ab4388f8cc5497e','bytes':133874}
SOURCE={'blob':'6e5132c733268ba2fc380777b3580e445eee7b42','sha256':'ca70b537a0d5a5ebabf4349c03365886832fa755ece01f6a9188b76c3a8d62bb','bytes':36997}

def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}

def raw_file(path,expected):
 s=path.lstat()
 assert stat.S_ISREG(s.st_mode) and not path.is_symlink(),str(path)
 raw=path.read_bytes()
 assert pin(raw)==expected,{'path':str(path),'actual':pin(raw),'expected':expected}
 return raw,s

def clean_lean(t):
 out=[];i=0;depth=0
 while i<len(t):
  if depth:
   if t.startswith('/-',i):depth+=1;i+=2
   elif t.startswith('-/',i):depth-=1;i+=2
   else:
    if t[i]=='\n':out.append('\n')
    i+=1
  elif t.startswith('/-',i):depth=1;out.append(' ');i+=2
  elif t.startswith('--',i):
   j=t.find('\n',i)
   i=len(t) if j<0 else j
  elif t[i]=='"':
   out.append(' ');i+=1
   while i<len(t):
    if t[i]=='\\':i+=2
    elif t[i]=='"':i+=1;break
    else:
     if t[i]=='\n':out.append('\n')
     i+=1
  else:out.append(t[i]);i+=1
 assert depth==0
 return ''.join(out)

def imports(t):
 out=[]
 for line in clean_lean(t).splitlines():
  if re.match(r'^\s*import\b',line):
   m=re.fullmatch(r'\s*import\s+([A-Za-z0-9_. \t]+)\s*',line)
   assert m,line
   out.extend(m.group(1).split())
 return out

def write_exact(path,raw):
 path.parent.mkdir(parents=True,exist_ok=True)
 fd=os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
 with os.fdopen(fd,'wb') as f:f.write(raw)
 path.chmod(0o444)
 s=path.lstat()
 assert stat.S_ISREG(s.st_mode) and s.st_nlink==1 and stat.S_IMODE(s.st_mode)==0o444
 assert path.read_bytes()==raw
 return {'path':str(path),'pin':pin(raw),'mode':'0444','single_link':True,'symlink':False}

def main():
 assert not BASE.exists()
 manraw,_=raw_file(OLD/'manifest.json',MANIFEST)
 man=json.loads(manraw)
 assert man['root']==MODULE and man['counts']['prior_objects']==137 and len(man['rows'])==138
 names=[r['module'] for r in man['rows']]
 assert len(set(names))==138 and names==man['topological_order']
 rank={n:i for i,n in enumerate(names)}
 project=[];standard=[]
 for r in man['rows']:
  for dep in r['imports']:
   if dep.startswith('P196.'):
    assert dep in rank and rank[dep]<rank[r['module']]
    project.append([r['module'],dep])
   else:
    assert dep=='Std'
    standard.append([r['module'],dep])
 assert sorted(project)==sorted(man['project_edges'])
 assert sorted(standard)==sorted(man['standard_edges'])
 assert man['rows'][-1]['source']==SOURCE and man['rows'][-1]['object'] is None
 parentgate=json.loads((DURABLE/'parent-gate019-result.json').read_text())
 parentplanraw=(DURABLE/'parent-gate019-plan.json').read_bytes()
 assert pin(parentplanraw)==parentgate['plan']
 parentplan=json.loads(parentplanraw)
 assert parentgate['status']=='PASSED' and parentgate['audited_public_theorems']==18
 for tool in (parentplan['compiler'],parentplan['checker']):
  assert hashlib.sha256(Path(tool['path']).read_bytes()).hexdigest()==tool['sha256']
 BASE.mkdir()
 (BASE/'gates').mkdir();(BASE/'recovery').mkdir()
 rows=[]
 for r in man['rows']:
  n=r['module'];rel=n.replace('.','/')
  origin=ADDITIONS if n==LAST else PRIOR
  src=OLD/'source.lean' if n==MODULE else origin/'sources'/(rel+'.lean')
  raw,ss=raw_file(src,r['source'])
  assert imports(raw.decode('utf-8'))==r['imports'],n
  row={'module':n,'imports':r['imports'],'original_source':str(src),'original_source_mode':format(stat.S_IMODE(ss.st_mode),'04o'),'source':write_exact(BASE/'sources'/(rel+'.lean'),raw)}
  if r['object'] is not None:
   obj=origin/'lib'/(rel+'.olean')
   raw,so=raw_file(obj,r['object'])
   row['original_object']=str(obj)
   row['original_object_mode']=format(stat.S_IMODE(so.st_mode),'04o')
   row['object']=write_exact(BASE/'lib'/(rel+'.olean'),raw)
  else:row['object']=None
  rows.append(row)
 for name,raw in (
  ('minimal-closure-gate021.json',manraw),
  ('parent-gate019-plan.json',parentplanraw),
  ('parent-gate019-result.json',(DURABLE/'parent-gate019-result.json').read_bytes()),
  ('gate020-preserved-state.json',(DURABLE/'gate020-preserved-state.json').read_bytes())):
  write_exact(BASE/'recovery'/name,raw)
 driver=(DURABLE/'run-gate021.py').read_bytes()
 compile(driver,'run-gate021.py','exec')
 write_exact(BASE/'run-gate021.py',driver)
 assert len(list((BASE/'lib').rglob('*.olean')))==137
 assert len(list((BASE/'sources').rglob('*.lean')))==138
 receipt={'schema':'p196.construction.recovered158.gate021-exact-materialization.v1','status':'PASS','fresh_root':str(BASE),'original_manifest':MANIFEST,'current_source':SOURCE,'original_gate020':'UNKNOWN_UNRECOVERED','original_gate014':'UNKNOWN_UNRECOVERED','current_gate':'NOT_STARTED','parent_copy_authority':'Root restored-live77 construction136 and restored-live79 additions1','rows':rows,'topological_order':names,'project_edges':project,'standard_edges':standard,'parent_count':137,'source_count':138,'object_bytes':sum(r['object']['pin']['bytes'] for r in rows if r['object']),'compiler':parentplan['compiler'],'checker':parentplan['checker'],'limits':parentplan['limits'],'parent_codecs':0,'parent_proof_invocations':0,'parent_replays':0,'original_files_modified':False,'driver':pin(driver)}
 raw=(json.dumps(receipt,indent=2)+'\n').encode()
 write_exact(BASE/'recovery/materialization-gate021.json',raw)
 write_exact(DURABLE/'materialization-gate021.json',raw)
 print(json.dumps({'status':'PASS','receipt':pin(raw),'parents':137,'sources':138,'parent_codecs':0,'proof_invocations':0,'old_gate020':'UNKNOWN_UNRECOVERED'}),flush=True)
if __name__=='__main__':main()
