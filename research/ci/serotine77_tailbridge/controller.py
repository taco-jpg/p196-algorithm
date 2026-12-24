#!/usr/bin/env python3
"""One frozen target; accepted imports are restored without proof execution."""
from pathlib import Path
import argparse,base64,datetime,gzip,hashlib,io,json,os,re,resource,signal,subprocess,time,traceback,zipfile
HERE=Path(__file__).resolve().parent
MODULE='P196.UniformSixRelaxationProbe.StationaryTripleTailBridge'
SOURCE_SHA='66e4f59b30e40852371efd29f968c4770820e333c85497d49fa56a913138cf85'
COMPILER_SHA='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
CHECKER_COMMIT='e11f65c651edd58d68ba260015d2bfde5102cd7f'
ALLOWED={'propext','Classical.choice','Quot.sound'}
def digest(data):return hashlib.sha256(data).hexdigest()
def sha(p):return digest(Path(p).read_bytes())
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def atomic(p,v):
 p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
 q=p.with_name(p.name+'.tmp');q.write_text(json.dumps(v,indent=2)+'\n');q.replace(p)
def imports(data):return re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',data.decode(),re.M)
def gitblob(data):return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def read_blob(root,oid,expected=None,size=None):
 data=(root/oid).read_bytes();assert gitblob(data)==oid
 if expected is not None:assert digest(data)==expected
 if size is not None:assert len(data)==size
 return data

def control(expected):
 assert os.environ['GITHUB_REPOSITORY']=='taco-jpg/p196-algorithm'
 assert os.environ['GITHUB_REF_NAME']=='research/serotine77-tailbridge-verify-20261224'
 assert os.environ['GITHUB_EVENT_NAME']=='push' and os.environ['GITHUB_RUN_ATTEMPT']=='1'
 assert sha(HERE/'manifest.json')==expected
 c=json.loads((HERE/'manifest.json').read_text());p=json.loads((HERE/'original_prefix_plan.json').read_text())
 assert c['controller_sha256']==sha(__file__)
 assert c['bounded_sha256']==sha(HERE/'bounded.py')
 assert c['required_blobs_sha256']==sha(HERE/'required_blobs.txt')
 assert sha(HERE/'original_prefix_plan.json')==c['original_prefix_plan_sha256']
 assert sha(HERE/'StationaryTripleTailBridge.lean.txt')==SOURCE_SHA
 assert sha(HERE/'AuditTailBridge.lean')==c['audit_sha256']
 assert p['target_order']==[MODULE] and len(p['accepted_modules'])==88 and not p['pending_dependencies']
 assert c['endpoints']==p['targets'][MODULE]['endpoints'] and len(c['endpoints'])==4
 assert p['targets'][MODULE]['source_sha256']==SOURCE_SHA
 assert c['limits']=={'address_space_bytes':4294967296,'cpu_seconds':1200,'wall_seconds':1200,'cpu_count':1,'threads':1}
 visited=set();pending=list(p['targets'][MODULE]['imports'])
 while pending:
  name=pending.pop()
  if name.startswith('P196.') and name not in visited:
   assert name in p['accepted_modules'];visited.add(name);pending.extend(p['accepted_modules'][name]['imports'])
 assert visited==set(p['accepted_modules'])
 c['_manifest_sha256']=expected
 return c,p

def put(path,data,expected,size=None):
 assert digest(data)==expected
 if size is not None:assert len(data)==size
 path=Path(path);path.parent.mkdir(parents=True,exist_ok=True);assert not path.exists()
 path.write_bytes(data);path.chmod(0o444)

def check(c,p,out,object_sha=None):
 assert sha(HERE/'manifest.json')==c['_manifest_sha256'] and sha(__file__)==c['controller_sha256']
 payload=out/'payload';expected_objects=set()
 for name,v in p['accepted_modules'].items():
  rel=Path(*name.split('.'))
  assert v['source']=='sources/'+rel.with_suffix('.lean').as_posix()
  assert v['object']=='lib/'+rel.with_suffix('.olean').as_posix()
  src=payload/v['source'];obj=payload/v['object']
  assert not src.is_symlink() and not obj.is_symlink()
  assert sha(src)==v['source_sha256'] and sha(obj)==v['object_sha256']
  assert imports(src.read_bytes())==v['imports']
  assert all(n in p['accepted_modules'] for n in v['imports'] if n.startswith('P196.'))
  expected_objects.add(obj.relative_to(payload/'lib').as_posix())
 t=p['targets'][MODULE];src=payload/t['source'];obj=payload/t['object']
 assert src.is_file() and not src.is_symlink()
 assert sha(src)==SOURCE_SHA and imports(src.read_bytes())==t['imports']
 assert all(n in p['accepted_modules'] for n in t['imports'] if n.startswith('P196.'))
 assert not re.search(rb'\b(?:sorry|admit|axiom|native_decide)\b',src.read_bytes())
 assert sha(out/'AuditTailBridge.lean')==c['audit_sha256']
 if object_sha is None:assert not obj.exists()
 else:
  assert obj.is_file() and not obj.is_symlink() and sha(obj)==object_sha
  expected_objects.add(obj.relative_to(payload/'lib').as_posix())
 actual={f.relative_to(payload/'lib').as_posix() for f in (payload/'lib').rglob('*.olean')}
 assert actual==expected_objects,('Unexpected import objects',actual^expected_objects)

def prepare(c,p,out,blob_root):
 assert not (out/'prepared.json').exists()
 payload=out/'payload';assert not payload.exists();payload.mkdir()
 cat=p['transport_catalog'];zips={};observations=[]
 for key in ['d13_base_zip','periodfree_delta_zip']:
  v=cat[key]
  if key=='d13_base_zip':
   parts=[];size=0
   for part in v['parts']:
    assert size==part['offset'];data=read_blob(blob_root,part['git_blob_sha1'],part['sha256'],part['bytes'])
    parts.append(data);size+=len(data)
   raw=b''.join(parts)
  else:raw=read_blob(blob_root,v['git_blob'],v['sha256'],v['bytes'])
  assert digest(raw)==v['sha256'] and len(raw)==v['bytes']
  zips[key]=zipfile.ZipFile(io.BytesIO(raw))
  assert len(zips[key].namelist())==len(set(zips[key].namelist()))
  observations.append({'transport':key,'sha256':digest(raw),'bytes':len(raw)})
 decoded={}
 for key in ['author_Countermodel_gzip_base64','author_TripleCountermodel_gzip_base64','cycle_original_gzip_base64']:
  v=cat[key];encoded=read_blob(blob_root,v.get('object_transport_git_blob',v.get('git_blob')),v.get('object_transport_sha256',v.get('sha256')),v.get('object_transport_bytes'))
  compressed=base64.b64decode(encoded)
  if 'gzip_sha256' in v:assert digest(compressed)==v['gzip_sha256']
  data=gzip.decompress(compressed);assert digest(data)==v['object_sha256'] and len(data)==v['object_bytes']
  decoded[key]=data;observations.append({'transport':key,'transport_sha256':digest(encoded),'object_sha256':digest(data),'object_bytes':len(data)})
 for name,v in p['accepted_modules'].items():
  for field,hf,bf in [('source','source_sha256','source_transport_binding'),('object','object_sha256','object_transport_binding')]:
   binding=v[bf]
   if binding.get('kind')=='git-blob':data=read_blob(blob_root,binding['git_blob'])
   elif binding.get('member') is not None:data=zips[binding['transport']].read(binding['member'])
   else:data=decoded[binding['transport']]
   put(payload/v[field],data,v[hf],binding.get('bytes',v.get('object_bytes') if field=='object' else None))
 for z in zips.values():z.close()
 t=p['targets'][MODULE]
 put(payload/t['source'],(HERE/'StationaryTripleTailBridge.lean.txt').read_bytes(),SOURCE_SHA,4046)
 put(out/'AuditTailBridge.lean',(HERE/'AuditTailBridge.lean').read_bytes(),c['audit_sha256'])
 for item in c['recovered_evidence']:
  put(out/'original_evidence'/item['name'],(HERE/'recovered_evidence'/item['name']).read_bytes(),item['sha256'],item['bytes'])
 (out/'original_prefix_plan.json').write_bytes((HERE/'original_prefix_plan.json').read_bytes())
 (out/'manifest.json').write_bytes((HERE/'manifest.json').read_bytes())
 check(c,p,out)
 atomic(out/'prepared.json',{'status':'prepared','source_commit':os.environ['GITHUB_SHA'],'manifest_sha256':c['_manifest_sha256'],'accepted_modules':88,'accepted_source_object_files':176,'new_targets':1,'new_endpoints':4,'accepted_dependency_compilation':False,'accepted_dependency_replay':False,'transports':observations,'time_utc':utc()})

def bind_runtime(out,toolchain,checker_root,archive):
 record={'status':'running','started_utc':utc(),'actions':[],'source_commit':os.environ['GITHUB_SHA']}
 atomic(out/'runtime.json',record)
 try:
  compiler=toolchain/'bin/lean';assert sha(compiler)==COMPILER_SHA
  env=runtime_env(toolchain)
  def query(args):return subprocess.check_output(args,cwd=checker_root,env=env,text=True,timeout=30).strip()
  assert query(['git','rev-parse','HEAD'])==CHECKER_COMMIT
  assert query(['git','remote','get-url','origin']).removesuffix('.git')=='https://github.com/leanprover/lean4checker'
  assert query(['git','status','--porcelain','--untracked-files=no'])==''
  checker=checker_root/'.lake/build/bin/lean4checker';assert not checker.exists()
  action=run('official-checker-bootstrap',[str(toolchain/'bin/lake'),'build','lean4checker'],out,checker_root,env)
  record['actions'].append(action);assert action['passed']
  assert sha(checker)==CHECKER_SHA and query(['git','status','--porcelain','--untracked-files=no'])==''
  record.update(status='passed',compiler=str(compiler),compiler_sha256=sha(compiler),checker=str(checker),checker_sha256=sha(checker),checker_source_commit=CHECKER_COMMIT,toolchain=str(toolchain),official_release_archive_sha256=sha(archive),official_release_url='https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst',version=subprocess.check_output([str(compiler),'--version'],env=env,text=True,timeout=30).strip())
 except BaseException as error:
  record.update(status='failed',error=repr(error),traceback=traceback.format_exc());raise
 finally:record['completed_utc']=utc();atomic(out/'runtime.json',record)

def axioms(log,endpoints):
 found={}
 for name,body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",Path(log).read_text()):
  assert name in endpoints and name not in found
  found[name]=[v.strip() for v in body.split(',') if v.strip()]
 for name in re.findall(r"'([^']+)' does not depend on any axioms",Path(log).read_text()):
  assert name in endpoints and name not in found;found[name]=[]
 assert set(found)==set(endpoints),('Missing or duplicate endpoint audit',found)
 assert all(set(v)<=ALLOWED for v in found.values()),found
 return found

def verify(c,p,out):
 assert (out/'prepared.json').exists() and not (out/'strict-object-verification.json').exists()
 rt=json.loads((out/'runtime.json').read_text());assert rt['status']=='passed'
 compiler=Path(rt['compiler']);checker=Path(rt['checker']);toolchain=Path(rt['toolchain'])
 assert sha(compiler)==COMPILER_SHA and sha(checker)==CHECKER_SHA
 check(c,p,out);payload=out/'payload';t=p['targets'][MODULE];src=payload/t['source'];obj=payload/t['object']
 obj.parent.mkdir(parents=True,exist_ok=True);assert not obj.exists()
 env=runtime_env(toolchain);env['LEAN_PATH']=str(payload/'lib')
 rec={'status':'running','source_commit':os.environ['GITHUB_SHA'],'mathematical_source_commit':p['target_source_checkpoint'],'module':MODULE,'source_sha256':sha(src),'source_git_blob':t['source_git_blob'],'endpoints':c['endpoints'],'manifest_sha256':c['_manifest_sha256'],'controller_sha256':sha(__file__),'compiler_sha256':sha(compiler),'checker_sha256':sha(checker),'started_utc':utc(),'actions':[],'accepted_imports':88,'accepted_dependency_compilation':False,'accepted_dependency_replay':False}
 receipt=out/'strict-object-verification.json';atomic(receipt,rec)
 try:
  a=run('strict-compile',[str(compiler),'-j1','-s65536','-DwarningAsError=true','-o',str(obj),str(src)],out,payload/'sources',env)
  rec['actions'].append(a);atomic(receipt,rec);assert a['passed'] and obj.is_file(),'Strict compilation failed'
  rec['object_sha256']=sha(obj);rec['object_bytes']=obj.stat().st_size
  rec['compile_axioms']=axioms(out/'strict-compile.log',c['endpoints']);obj.chmod(0o444)
  check(c,p,out,rec['object_sha256']);atomic(receipt,rec)
  a=run('official-same-object-replay',[str(checker),MODULE],out,payload/'sources',env)
  rec['actions'].append(a);atomic(receipt,rec)
  assert a['passed'] and sha(obj)==rec['object_sha256'],'Official same-object replay failed'
  check(c,p,out,rec['object_sha256'])
  a=run('imported-types-and-axioms',[str(compiler),'-j1','-s65536','-DwarningAsError=true',str(out/'AuditTailBridge.lean')],out,payload/'sources',env)
  rec['actions'].append(a);atomic(receipt,rec);assert a['passed'],'Imported type/axiom audit failed'
  rec['imported_axioms']=axioms(out/'imported-types-and-axioms.log',c['endpoints'])
  assert rec['imported_axioms']==rec['compile_axioms']
  check(c,p,out,rec['object_sha256']);assert sha(compiler)==COMPILER_SHA and sha(checker)==CHECKER_SHA
  rec.update(status='passed',same_object_replayed=True,source_unchanged=True,accepted_imports_unchanged=True)
 except BaseException as error:
  if obj.exists():rec['failure_observed_object_sha256']=sha(obj);rec['failure_observed_object_bytes']=obj.stat().st_size
  rec.update(status='failed',error=repr(error),traceback=traceback.format_exc());raise
 finally:rec['completed_utc']=utc();atomic(receipt,rec)

def main():
 ap=argparse.ArgumentParser();ap.add_argument('mode',choices=['prepare','runtime','verify'])
 ap.add_argument('--out',required=True);ap.add_argument('--manifest-sha',required=True)
 ap.add_argument('--blob-root');ap.add_argument('--toolchain');ap.add_argument('--checker-root');ap.add_argument('--archive');a=ap.parse_args()
 out=Path(a.out).resolve();out.mkdir(parents=True,exist_ok=True)
 try:
  c,p=control(a.manifest_sha)
  import bounded
  globals()['run']=bounded.run;globals()['runtime_env']=bounded.runtime_env
  if a.mode=='prepare':prepare(c,p,out,Path(a.blob_root).resolve())
  elif a.mode=='runtime':bind_runtime(out,Path(a.toolchain).resolve(),Path(a.checker_root).resolve(),Path(a.archive).resolve())
  else:verify(c,p,out)
 except BaseException as error:
  atomic(out/(a.mode+'-failure.json'),{'mode':a.mode,'time_utc':utc(),'error':repr(error),'traceback':traceback.format_exc(),'source_commit':os.environ.get('GITHUB_SHA')});raise
if __name__=='__main__':main()
