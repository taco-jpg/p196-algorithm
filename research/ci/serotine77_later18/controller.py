#!/usr/bin/env python3
"""Three fixed original targets; all 391 accepted imports are copy-only."""
from pathlib import Path
import argparse,base64,datetime,gzip,hashlib,io,json,os,re,subprocess,tarfile,traceback
HERE=Path(__file__).resolve().parent
TARGETS=['P196.UniformSixRelaxationProbe.'+n for n in ['StationaryFourthTerminalBridge','StationaryFourthTerminalCore','StationaryFourthSavedCore']]
SOURCE_PINS=['0ad096746c27a7847b329aa49cc309283d49eab993142614c0045a9206aae3f6','880845afbbb22d87766deaf64443589dc8c36dddd18636d837b7df274a901fde','75761ae2967768e7a8e24c00d985cdc705073b2cf5b1b3059db6db2d94d122fd']
AUDIT_PINS=['32e28ef0be091322b80c93276644d0dc8da4ec554c448f97fb74b1ad70137be3','8d8e3c6ab50c6ec850683903fe73e3bf92a22061a469e23d1eb708aa014fcae2','756dc341444d60eed78d3dc7e70b35fbe5f390d17d17c71acce6620d3e07f606']
PRIOR_CANDIDATE='b4e6ed3611e772bb596dcff927ba6eced946a6f2'
PRIOR_CONTROLLER_SHA='c93eeaa32c0f520c916ee31652cbd201b289065598af51b17fbd489a1711494e'
PRIOR_MANIFEST_SHA='74da700235ccf4431e1d614a5936f9367c3011b9def3ed30a4959b4940c583f6'
RESUME_OBJECT_SHA='7f767f73ad0079200e7c78cc128f2f7f61e1db45eb48aa3c8d5672a695ab63fe'
ENDPOINT_COUNTS=[10,4,4]
COMPILER_SHA='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
CHECKER_COMMIT='e11f65c651edd58d68ba260015d2bfde5102cd7f'
BOUNDED_SHA='aa23bc3c4157176593f53dfdc12fc1acf385dfac4d15f19aa982dcfac3ee587a'
ALLOWED={'propext','Classical.choice','Quot.sound'}
def digest(data):return hashlib.sha256(data).hexdigest()
def sha(path):return digest(Path(path).read_bytes())
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def atomic(path,value):
 path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
 tmp=path.with_name(path.name+'.tmp');tmp.write_text(json.dumps(value,indent=2)+'\n');tmp.replace(path)
def imports(data):return re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',data.decode(),re.M)
def gitblob(data):return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def relative_file(root,name):
 rel=Path(name);assert not rel.is_absolute() and '..' not in rel.parts
 path=root/rel;assert path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(root.resolve())
 return path
def read_blob(root,oid,filename,expected=None,size=None):
 data=relative_file(root,filename).read_bytes();assert gitblob(data)==oid
 if expected is not None:assert digest(data)==expected
 if size is not None:assert len(data)==size
 return data
def fixed_paths(name,record):
 rel=Path(*name.split('.'))
 assert record['source']=='sources/'+rel.with_suffix('.lean').as_posix()
 assert record['object']=='lib/'+rel.with_suffix('.olean').as_posix()
def put(path,data,expected,size=None):
 assert digest(data)==expected
 if size is not None:assert len(data)==size
 path=Path(path);path.parent.mkdir(parents=True,exist_ok=True);assert not path.exists()
 path.write_bytes(data);path.chmod(0o444)
def target_dir(out,index,name):return out/'targets'/f'{index:03d}_{name.rsplit(".",1)[1]}'

def control(expected):
 assert os.environ['GITHUB_REPOSITORY']=='taco-jpg/p196-algorithm'
 assert os.environ['GITHUB_REF_NAME']=='research/serotine77-tailbridge-verify-20261224'
 assert os.environ['GITHUB_EVENT_NAME']=='push' and os.environ['GITHUB_RUN_ATTEMPT']=='1'
 assert sha(HERE/'manifest.json')==expected
 c=json.loads((HERE/'manifest.json').read_text());p=json.loads((HERE/'input_plan.json').read_text())
 assert c['ready_to_execute'] is True and c['launch_enabled'] is True
 assert sha(__file__)==c['controller_sha256']
 assert sha(HERE/'bounded.py')==c['bounded_sha256']==BOUNDED_SHA
 assert sha(HERE/'input_plan.json')==c['input_plan_sha256']
 assert sha(HERE/'existing_blob_bindings.json')==c['existing_blob_bindings_sha256']
 assert sha(HERE/'required_blobs.txt')==c['required_blobs_sha256']
 assert sha(HERE/'source_audit/manifest.json')==c['source_audit_manifest_sha256']
 sa=json.loads((HERE/'source_audit/manifest.json').read_text())
 assert p['target_order']==sa['target_order']==c['target_order']==TARGETS
 assert p['target_source_checkpoint']==c['source_checkpoint']==sa['source_checkpoint']=='1686a9cf7f29227a7ea63de4c67ffe75b16d0768'
 assert not p['pending_dependencies'] and len(p['accepted_modules'])==391 and p['input_bindings_complete'] is True
 assert not set(TARGETS)&set(p['accepted_modules'])
 assert c['limits']=={'address_space_bytes':4294967296,'cpu_seconds':1200,'wall_seconds':1200,'cpu_count':1,'threads':1,'stack_bytes':67108864}
 all_records=p['accepted_modules']|p['targets'];visited=set();active=set()
 def visit(name):
  if not name.startswith('P196.') or name in visited:return
  assert name in all_records and name not in active,name
  active.add(name)
  for dep in all_records[name]['imports']:visit(dep)
  active.remove(name);visited.add(name)
 available=set(p['accepted_modules'])
 for i,name in enumerate(TARGETS):
  t=p['targets'][name];a=sa['targets'][name];fixed_paths(name,t)
  assert t['source_sha256']==a['source_sha256']==SOURCE_PINS[i]
  assert t['audit_sha256']==a['audit_sha256']==AUDIT_PINS[i]
  assert t['endpoints']==a['endpoints'] and len(t['endpoints'])==ENDPOINT_COUNTS[i]
  source=relative_file(HERE,t['source_file']);audit=relative_file(HERE,t['audit_file'])
  assert sha(source)==SOURCE_PINS[i] and source.stat().st_size==t['source_bytes']
  assert gitblob(source.read_bytes())==t['source_git_blob']
  assert sha(audit)==AUDIT_PINS[i] and imports(audit.read_bytes())==[name]
  assert imports(source.read_bytes())==t['imports']
  assert not re.search(rb'\b(?:sorry|admit|axiom|native_decide)\b',source.read_bytes())
  assert re.findall(r'^#print axioms (\S+)\s*$',audit.read_text(),re.M)==t['endpoints']
  assert len(re.findall(r'^example\s*:',audit.read_text(),re.M))==ENDPOINT_COUNTS[i]
  assert all(dep in available for dep in t['imports'] if dep.startswith('P196.'))
  available.add(name);visit(name)
 assert visited==set(all_records) and len(visited)==394
 for name,t in p['accepted_modules'].items():fixed_paths(name,t)
 c['_manifest_sha256']=expected
 prior_evidence(c,p,HERE)
 return c,p

def check_inputs(c,p,out,fresh):
 assert sha(HERE/'manifest.json')==c['_manifest_sha256'] and sha(__file__)==c['controller_sha256']
 assert sha(HERE/'bounded.py')==BOUNDED_SHA and sha(HERE/'input_plan.json')==c['input_plan_sha256']
 prior_evidence(c,p,out)
 payload=out/'payload';expected_objects=set()
 for name,v in p['accepted_modules'].items():
  src=payload/v['source'];obj=payload/v['object']
  assert src.is_file() and obj.is_file() and not src.is_symlink() and not obj.is_symlink()
  assert sha(src)==v['source_sha256'] and sha(obj)==v['object_sha256']
  assert imports(src.read_bytes())==v['imports']
  assert all(dep in p['accepted_modules'] for dep in v['imports'] if dep.startswith('P196.'))
  expected_objects.add(obj.relative_to(payload/'lib').as_posix())
 for i,name in enumerate(TARGETS):
  t=p['targets'][name];src=payload/t['source'];obj=payload/t['object']
  assert src.is_file() and not src.is_symlink() and sha(src)==SOURCE_PINS[i]
  assert imports(src.read_bytes())==t['imports']
  assert sha(target_dir(out,i,name)/'AuditTarget.lean')==AUDIT_PINS[i]
  if name in fresh:
   assert obj.is_file() and not obj.is_symlink() and sha(obj)==fresh[name]
   expected_objects.add(obj.relative_to(payload/'lib').as_posix())
  else:assert not obj.exists()
 actual={f.relative_to(payload/'lib').as_posix() for f in (payload/'lib').rglob('*.olean')}
 assert actual==expected_objects,('Unexpected object inventory',actual^expected_objects)

def prior_evidence(c,p,root):
 assert sha(root/'prior_stage_bindings.json')==c['prior_stage_bindings_sha256']
 b=json.loads((root/'prior_stage_bindings.json').read_text())
 assert b['original_run']==51665626824 and b['original_job']==159705260632
 assert b['original_candidate']==PRIOR_CANDIDATE and b['module']==TARGETS[0]
 assert b['source_sha256']==SOURCE_PINS[0] and b['object_sha256']==RESUME_OBJECT_SHA and b['object_bytes']==246840
 assert b['original_failed_audit_retained'] is True and b['new_target_acceptance'] is False
 expected={'StationaryFourthTerminalBridge.olean.gz.b64','prepared.json','global-verification.json','runtime.json','invocation.json','AuditTarget.lean','strict-object-verification.json'}
 expected|={label+ext for label in ['strict-compile','official-same-object-replay','imported-types-and-axioms'] for ext in ['.json','.log']}
 assert set(b['files'])==expected
 for name,v in b['files'].items():
  assert v['file']=='resume_inputs/'+name
  read_blob(root,v['git_blob'],v['file'],v['sha256'],v['bytes'])
 assert b['object_transport']==b['files']['StationaryFourthTerminalBridge.olean.gz.b64']
 assert b['primary_receipt']==b['files']['strict-object-verification.json']
 def read(name):return json.loads(relative_file(root,b['files'][name]['file']).read_text())
 original=root/'prior_controls'
 pins={'input_plan.json':'c1cbaebccb63cb8abc70564e11f4002beed5e90b69de74b1ff7e4780cbfcd52b','manifest.json':PRIOR_MANIFEST_SHA,
  'controller.py':PRIOR_CONTROLLER_SHA,'source_audit/manifest.json':'ff2a80d53e6a61f66d6bce444c13f16ca28399762414e472fa06dbb7f952afda'}
 for file,pin in pins.items():assert sha(relative_file(original,file))==pin
 old=json.loads((original/'input_plan.json').read_text())
 assert old['accepted_modules']==p['accepted_modules']
 assert old['target_order']==p['target_order']==TARGETS
 assert sha(root/'audit_repair.json')==c['audit_repair_sha256']
 repair=json.loads((root/'audit_repair.json').read_text());assert len(repair['changes'])==3
 assert repair['original_candidate']==PRIOR_CANDIDATE and repair['theorem_source_changes']==0 and repair['warningAsError_retained'] is True
 for name,change in zip(TARGETS,repair['changes']):
  t=p['targets'][name];o=old['targets'][name]
  for field in ['source_sha256','source_bytes','source_git_blob','source','object','imports','endpoints']:assert t[field]==o[field]
  assert Path(t['audit_file']).name==change['file'] and change['old_sha256']==o['audit_sha256']
  assert change['new_sha256']==t['audit_sha256'] and change['new_git_blob']==t['audit_git_blob'] and change['new_bytes']==t['audit_bytes']
  text=relative_file(HERE,t['audit_file']).read_text()
  for identifier in change['renamed_binders']:text=re.sub(r'\b_'+re.escape(identifier)+r'\b',identifier,text)
  assert digest(text.encode())==o['audit_sha256'],'Audit repair changed more than binder names'
 invocation=read('invocation.json')
 assert invocation['GITHUB_REPOSITORY']=='taco-jpg/p196-algorithm' and invocation['GITHUB_SHA']==PRIOR_CANDIDATE
 assert invocation['GITHUB_RUN_ID']=='51665626824' and invocation['GITHUB_RUN_ATTEMPT']=='1'
 assert invocation['GITHUB_REF_NAME']=='research/serotine77-tailbridge-verify-20261224' and invocation['GITHUB_EVENT_NAME']=='push'
 primary=read('strict-object-verification.json');runtime=read('runtime.json');global_receipt=read('global-verification.json');prepared=read('prepared.json')
 for record in [primary,runtime,global_receipt,prepared]:assert record['source_commit']==PRIOR_CANDIDATE
 for record in [primary,global_receipt,prepared]:assert record['manifest_sha256']==PRIOR_MANIFEST_SHA
 assert runtime['status']=='passed' and runtime['compiler_sha256']==COMPILER_SHA and runtime['checker_sha256']==CHECKER_SHA
 assert runtime['checker_source_commit']==CHECKER_COMMIT
 assert runtime['official_release_archive_sha256']=='6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe'
 assert primary['status']=='failed' and primary['target_index']==0 and primary['module']==TARGETS[0]
 assert primary['mathematical_source_commit']==p['target_source_checkpoint']
 assert primary['controller_sha256']==PRIOR_CONTROLLER_SHA
 assert primary['compiler_sha256']==COMPILER_SHA and primary['checker_sha256']==CHECKER_SHA
 assert primary['source_sha256']==SOURCE_PINS[0] and primary['source_git_blob']==p['targets'][TARGETS[0]]['source_git_blob']
 assert primary['endpoints']==p['targets'][TARGETS[0]]['endpoints'] and primary['earlier_verified_objects']=={}
 assert primary['object_sha256']==primary['failure_observed_object_sha256']==RESUME_OBJECT_SHA
 assert primary['object_bytes']==primary['failure_observed_object_bytes']==246840
 assert primary['accepted_imports']==391 and primary['accepted_dependency_compilation'] is False and primary['accepted_dependency_replay'] is False
 assert global_receipt['status']=='failed' and global_receipt['failed_target']==TARGETS[0] and global_receipt['verified_targets']==[]
 assert prepared['accepted_modules']==391 and prepared['new_targets']==3 and prepared['new_endpoints']==18
 labels=['strict-compile','official-same-object-replay','imported-types-and-axioms']
 actions=[read(label+'.json') for label in labels]
 assert primary['actions']==actions and b['prior_actions']==actions[:2]
 old_payload=Path(actions[0]['cwd']).parent
 t=p['targets'][TARGETS[0]]
 commands=[[runtime['compiler'],'-j1','-s65536','-DwarningAsError=true','-o',str(old_payload/t['object']),str(old_payload/t['source'])],
  [runtime['checker'],TARGETS[0]],
  [runtime['compiler'],'-j1','-s65536','-DwarningAsError=true',str(target_dir(old_payload.parent,0,TARGETS[0])/'AuditTarget.lean')]]
 for i,(label,action) in enumerate(zip(labels,actions)):
  assert action['label']==label and action['command']==commands[i]
  assert action['cwd']==str(old_payload/'sources') and action['LEAN_PATH']==str(old_payload/'lib')
  assert action['status']==('passed' if i<2 else 'failed') and action['passed'] is (i<2)
  assert action['exit_code']==(0 if i<2 else 1) and action['wall_timeout'] is False
  assert action['log']==label+'.log' and action['log_sha256']==b['files'][label+'.log']['sha256']
  assert action['address_space_bytes']==4294967296 and action['cpu_seconds_limit']==action['wall_seconds_limit']==1200
  assert action['stack_bytes']==67108864 and action['LEAN_NUM_THREADS']=='1' and len(action['cpu_affinity'])==1
 compile_axioms=axioms(root/b['files']['strict-compile.log']['file'],t['endpoints'])
 assert primary['compile_axioms']==compile_axioms
 assert sha(root/b['files']['AuditTarget.lean']['file'])==old['targets'][TARGETS[0]]['audit_sha256']
 return b,primary

def restore_prior(c,p,out,blob_root):
 b,primary=prior_evidence(c,p,blob_root)
 for v in b['files'].values():
  put(out/v['file'],relative_file(blob_root,v['file']).read_bytes(),v['sha256'],v['bytes'])
 for file in ['input_plan.json','manifest.json','controller.py','source_audit/manifest.json']:
  data=relative_file(HERE/'prior_controls',file).read_bytes();put(out/'prior_controls'/file,data,digest(data))
 for file,pin in [('prior_stage_bindings.json',c['prior_stage_bindings_sha256']),('audit_repair.json',c['audit_repair_sha256'])]:
  put(out/file,(HERE/file).read_bytes(),pin)
 encoded=relative_file(out,b['object_transport']['file']).read_bytes()
 data=gzip.decompress(base64.b64decode(encoded))
 put(out/'payload'/p['targets'][TARGETS[0]]['object'],data,RESUME_OBJECT_SHA,246840)
 atomic(out/'prior-stage-reuse.json',{'status':'prior_successful_stages_validated_not_new_acceptance',
  'original_run':51665626824,'original_candidate':PRIOR_CANDIDATE,'primary_receipt_sha256':b['primary_receipt']['sha256'],
  'reused_stages':['strict-compile','official-same-object-replay'],'original_imported_audit_status':'failed',
  'object_sha256':RESUME_OBJECT_SHA,'object_bytes':246840,'new_native_calls':0})
 return {TARGETS[0]:RESUME_OBJECT_SHA}

def prepare(c,p,out,blob_root):
 assert not (out/'prepared.json').exists()
 payload=out/'payload';assert not payload.exists();payload.mkdir()
 bindings=json.loads((HERE/'existing_blob_bindings.json').read_text())
 assert len(bindings)==782
 assert set((HERE/'required_blobs.txt').read_text().splitlines())=={v['git_blob'] for v in bindings.values()}
 target_files={p['targets'][name][field] for name in TARGETS for field in ['source_file','audit_file']}
 assert len(target_files)==6
 checked=[]
 for filename,b in bindings.items():
  assert filename==b['file'] and (filename.startswith('inputs/') or filename in target_files)
  data=read_blob(blob_root,b['git_blob'],filename,b['sha256'],b['bytes'])
  put(out/'original_inputs'/filename,data,b['sha256'],b['bytes'])
  checked.append({'file':filename,'git_blob':b['git_blob'],'sha256':digest(data),'bytes':len(data)})
 atomic(out/'transport-verification.json',{'status':'passed','verified_files':checked,'count':len(checked)})
 archives={};archive_observations=[]
 for key,v in p['transport_catalog'].items():
  assert v['kind']=='EXISTING_ARCHIVE_PARTS' and v['format']=='tar.gz'
  pieces=[];offset=0
  for part in v['parts']:
   assert part['offset']==offset
   data=read_blob(blob_root,part['git_blob_sha1'],part['file'],part['sha256'],part['bytes'])
   pieces.append(data);offset+=len(data)
  raw=b''.join(pieces);assert len(raw)==v['bytes'] and digest(raw)==v['sha256']
  archive=tarfile.open(fileobj=io.BytesIO(raw),mode='r:gz')
  names=archive.getnames();assert len(names)==len(set(names));archives[key]=archive
  archive_observations.append({'transport':key,'sha256':digest(raw),'bytes':len(raw),'parts':len(v['parts'])})
 def material(binding):
  kind=binding['kind']
  if kind=='archive-member':
   archive=archives[binding['transport']];member=archive.getmember(binding['member']);assert member.isfile()
   stream=archive.extractfile(member);assert stream is not None;data=stream.read()
  elif kind=='git-blob':
   data=read_blob(blob_root,binding['git_blob'],binding['file'],binding['sha256'],binding['bytes'])
  elif kind=='gzip-base64-git-blob':
   encoded=read_blob(blob_root,binding['git_blob'],binding['file'],binding['transport_sha256'],binding['transport_bytes'])
   data=gzip.decompress(base64.b64decode(encoded))
  else:raise AssertionError(('Unexpected transport',kind))
  assert digest(data)==binding['sha256'] and len(data)==binding['bytes']
  return data
 for name,v in p['accepted_modules'].items():
  for field in ['source','object']:
   data=material(v[field+'_transport_binding'])
   put(payload/v[field],data,v[field+'_sha256'],v[field+'_bytes'])
 for archive in archives.values():archive.close()
 for i,name in enumerate(TARGETS):
  t=p['targets'][name]
  put(payload/t['source'],relative_file(HERE,t['source_file']).read_bytes(),SOURCE_PINS[i],t['source_bytes'])
  put(target_dir(out,i,name)/'AuditTarget.lean',relative_file(HERE,t['audit_file']).read_bytes(),AUDIT_PINS[i],t['audit_bytes'])
 for filename in ['manifest.json','input_plan.json','existing_blob_bindings.json','required_blobs.txt']:
  (out/filename).write_bytes((HERE/filename).read_bytes())
 (out/'source-audit-manifest.json').write_bytes((HERE/'source_audit/manifest.json').read_bytes())
 resumed=restore_prior(c,p,out,blob_root)
 check_inputs(c,p,out,resumed)
 atomic(out/'prepared.json',{'status':'prepared','source_commit':os.environ['GITHUB_SHA'],'manifest_sha256':c['_manifest_sha256'],
  'accepted_modules':391,'accepted_source_object_files':782,'existing_transport_files':len(checked),
  'new_targets':3,'new_endpoints':18,'target_order':TARGETS,'archives':archive_observations,
  'reused_partial_object_count':1,'fresh_compilation_targets':2,'prior_run':51665626824,
  'accepted_dependency_compilation':False,'accepted_dependency_replay':False,'time_utc':utc()})

def bind_runtime(out,toolchain,checker_root,archive):
 assert (out/'prepared.json').exists()
 record={'status':'running','started_utc':utc(),'actions':[],'source_commit':os.environ['GITHUB_SHA']}
 atomic(out/'runtime.json',record)
 try:
  assert sha(archive)=='6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe'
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
  record.update(status='passed',compiler=str(compiler),compiler_sha256=sha(compiler),checker=str(checker),checker_sha256=sha(checker),
   checker_source_commit=CHECKER_COMMIT,toolchain=str(toolchain),official_release_archive_sha256=sha(archive),
   official_release_url='https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst',
   version=subprocess.check_output([str(compiler),'--version'],env=env,text=True,timeout=30).strip())
 except BaseException as error:
  record.update(status='failed',error=repr(error),traceback=traceback.format_exc());raise
 finally:record['completed_utc']=utc();atomic(out/'runtime.json',record)

def axioms(log,endpoints):
 found={};text=Path(log).read_text()
 for name,body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text):
  assert name in endpoints and name not in found
  found[name]=[v.strip() for v in body.split(',') if v.strip()]
 for name in re.findall(r"'([^']+)' does not depend on any axioms",text):
  assert name in endpoints and name not in found;found[name]=[]
 assert set(found)==set(endpoints),('Missing or duplicate endpoint audit',found)
 assert all(set(v)<=ALLOWED for v in found.values()),found
 return found

def resume_first(c,p,out,compiler,checker,env):
 name=TARGETS[0];t=p['targets'][name];current={name:RESUME_OBJECT_SHA}
 check_inputs(c,p,out,current);b,prior=prior_evidence(c,p,out)
 payload=out/'payload';src=payload/t['source'];obj=payload/t['object']
 directory=target_dir(out,0,name);receipt=directory/'strict-object-verification.json'
 assert not receipt.exists() and sha(obj)==RESUME_OBJECT_SHA and obj.stat().st_size==246840
 rec={'status':'running','module':name,'target_index':0,'source_commit':os.environ['GITHUB_SHA'],
  'mathematical_source_commit':p['target_source_checkpoint'],'source_sha256':sha(src),'source_git_blob':t['source_git_blob'],
  'endpoints':t['endpoints'],'manifest_sha256':c['_manifest_sha256'],'controller_sha256':sha(__file__),
  'compiler_sha256':sha(compiler),'checker_sha256':sha(checker),'earlier_verified_objects':{},
  'accepted_imports':391,'accepted_dependency_compilation':False,'accepted_dependency_replay':False,
  'object_sha256':RESUME_OBJECT_SHA,'object_bytes':246840,'compile_axioms':prior['compile_axioms'],
  'original_run':51665626824,'original_candidate':PRIOR_CANDIDATE,'original_primary_receipt':b['primary_receipt'],
  'original_imported_audit_status':'failed','reused_actions':prior['actions'][:2],
  'reused_stage_evidence':{name:b['files'][name] for name in ['strict-compile.json','strict-compile.log','official-same-object-replay.json','official-same-object-replay.log']},
  'new_compilation':False,'new_official_replay':False,'started_utc':utc(),'actions':[]}
 atomic(receipt,rec)
 try:
  a=run('imported-types-and-axioms',[str(compiler),'-j1','-s65536','-DwarningAsError=true',str(directory/'AuditTarget.lean')],directory,payload/'sources',env)
  rec['actions'].append(a);atomic(receipt,rec);assert a['passed'],'Resumed imported type/axiom audit failed'
  rec['imported_axioms']=axioms(directory/'imported-types-and-axioms.log',t['endpoints'])
  assert rec['imported_axioms']==rec['compile_axioms']
  check_inputs(c,p,out,current);assert sha(obj)==RESUME_OBJECT_SHA
  assert sha(compiler)==COMPILER_SHA and sha(checker)==CHECKER_SHA
  rec.update(status='passed',same_object_replayed=True,replay_origin='original_run_51665626824',
   source_unchanged=True,accepted_imports_unchanged=True,earlier_targets_unchanged=True)
 except BaseException as error:
  if obj.exists():rec['failure_observed_object_sha256']=sha(obj);rec['failure_observed_object_bytes']=obj.stat().st_size
  rec.update(status='failed',error=repr(error),traceback=traceback.format_exc());raise
 finally:rec['completed_utc']=utc();atomic(receipt,rec)
 return rec

def verify_one(c,p,out,index,name,verified,compiler,checker,env):
 assert index in (1,2)
 assert list(verified)==TARGETS[:index]
 check_inputs(c,p,out,verified)
 payload=out/'payload';t=p['targets'][name];src=payload/t['source'];obj=payload/t['object']
 directory=target_dir(out,index,name);receipt=directory/'strict-object-verification.json'
 assert not receipt.exists() and not obj.exists();obj.parent.mkdir(parents=True,exist_ok=True)
 rec={'status':'running','module':name,'target_index':index,'source_commit':os.environ['GITHUB_SHA'],
  'mathematical_source_commit':p['target_source_checkpoint'],'source_sha256':sha(src),'source_git_blob':t['source_git_blob'],
  'endpoints':t['endpoints'],'manifest_sha256':c['_manifest_sha256'],'controller_sha256':sha(__file__),
  'compiler_sha256':sha(compiler),'checker_sha256':sha(checker),'earlier_verified_objects':dict(verified),
  'accepted_imports':391,'accepted_dependency_compilation':False,'accepted_dependency_replay':False,
  'started_utc':utc(),'actions':[]}
 atomic(receipt,rec)
 try:
  a=run('strict-compile',[str(compiler),'-j1','-s65536','-DwarningAsError=true','-o',str(obj),str(src)],directory,payload/'sources',env)
  rec['actions'].append(a);atomic(receipt,rec);assert a['passed'] and obj.is_file(),'Strict compilation failed'
  rec['object_sha256']=sha(obj);rec['object_bytes']=obj.stat().st_size
  rec['compile_axioms']=axioms(directory/'strict-compile.log',t['endpoints']);obj.chmod(0o444)
  current=dict(verified);current[name]=rec['object_sha256']
  check_inputs(c,p,out,current);atomic(receipt,rec)
  a=run('official-same-object-replay',[str(checker),name],directory,payload/'sources',env)
  rec['actions'].append(a);atomic(receipt,rec)
  assert a['passed'] and sha(obj)==rec['object_sha256'],'Official same-object replay failed'
  check_inputs(c,p,out,current)
  a=run('imported-types-and-axioms',[str(compiler),'-j1','-s65536','-DwarningAsError=true',str(directory/'AuditTarget.lean')],directory,payload/'sources',env)
  rec['actions'].append(a);atomic(receipt,rec);assert a['passed'],'Imported type/axiom audit failed'
  rec['imported_axioms']=axioms(directory/'imported-types-and-axioms.log',t['endpoints'])
  assert rec['imported_axioms']==rec['compile_axioms']
  check_inputs(c,p,out,current);assert sha(compiler)==COMPILER_SHA and sha(checker)==CHECKER_SHA
  rec.update(status='passed',same_object_replayed=True,source_unchanged=True,accepted_imports_unchanged=True,earlier_targets_unchanged=True)
 except BaseException as error:
  if obj.exists():rec['failure_observed_object_sha256']=sha(obj);rec['failure_observed_object_bytes']=obj.stat().st_size
  rec.update(status='failed',error=repr(error),traceback=traceback.format_exc());raise
 finally:rec['completed_utc']=utc();atomic(receipt,rec)
 return rec

def verify(c,p,out):
 assert (out/'prepared.json').exists() and not (out/'global-verification.json').exists()
 rt=json.loads((out/'runtime.json').read_text());assert rt['status']=='passed'
 compiler=Path(rt['compiler']);checker=Path(rt['checker']);toolchain=Path(rt['toolchain'])
 assert sha(compiler)==COMPILER_SHA and sha(checker)==CHECKER_SHA
 verified={};check_inputs(c,p,out,{TARGETS[0]:RESUME_OBJECT_SHA})
 env=runtime_env(toolchain);env['LEAN_PATH']=str(out/'payload/lib')
 rec={'status':'running','source_commit':os.environ['GITHUB_SHA'],'mathematical_source_commit':p['target_source_checkpoint'],
  'manifest_sha256':c['_manifest_sha256'],'target_order':TARGETS,'new_endpoint_count':18,'accepted_imports':391,
  'accepted_dependency_compilation':False,'accepted_dependency_replay':False,'verified_targets':[],
  'resumed_prior_run':51665626824,'reused_prior_native_stages':2,'expected_new_proof_native_stages':7,
  'started_utc':utc(),'p196_resolution_claim':False}
 receipt=out/'global-verification.json';atomic(receipt,rec)
 try:
  for index,name in enumerate(TARGETS):
   rec['current_target']=name;atomic(receipt,rec)
   result=resume_first(c,p,out,compiler,checker,env) if index==0 else verify_one(c,p,out,index,name,verified,compiler,checker,env)
   assert result['status']=='passed';verified[name]=result['object_sha256']
   target_receipt=target_dir(out,index,name)/'strict-object-verification.json'
   rec['verified_targets'].append({'module':name,'source_sha256':result['source_sha256'],
    'object_sha256':result['object_sha256'],'object_bytes':result['object_bytes'],
    'receipt':target_receipt.relative_to(out).as_posix(),'receipt_sha256':sha(target_receipt),
    'endpoint_count':len(result['endpoints']),'status':'passed',
    'compile_replay_origin':PRIOR_CANDIDATE if index==0 else os.environ['GITHUB_SHA']})
   atomic(receipt,rec)
  check_inputs(c,p,out,verified)
  rec.update(status='passed',verified_endpoint_count=18,all_sources_unchanged=True,all_imports_unchanged=True)
 except BaseException as error:
  rec.update(status='failed',failed_target=rec.get('current_target'),error=repr(error),traceback=traceback.format_exc());raise
 finally:rec['completed_utc']=utc();atomic(receipt,rec)

def main():
 ap=argparse.ArgumentParser();ap.add_argument('mode',choices=['prepare','runtime','verify'])
 ap.add_argument('--out',required=True);ap.add_argument('--manifest-sha',required=True)
 ap.add_argument('--blob-root',default=str(HERE));ap.add_argument('--toolchain');ap.add_argument('--checker-root');ap.add_argument('--archive')
 args=ap.parse_args();out=Path(args.out).resolve();out.mkdir(parents=True,exist_ok=True)
 try:
  c,p=control(args.manifest_sha)
  import bounded
  globals()['run']=bounded.run;globals()['runtime_env']=bounded.runtime_env
  if args.mode=='prepare':prepare(c,p,out,Path(args.blob_root).resolve())
  elif args.mode=='runtime':bind_runtime(out,Path(args.toolchain).resolve(),Path(args.checker_root).resolve(),Path(args.archive).resolve())
  else:verify(c,p,out)
 except BaseException as error:
  atomic(out/(args.mode+'-failure.json'),{'mode':args.mode,'time_utc':utc(),'error':repr(error),'traceback':traceback.format_exc(),'source_commit':os.environ.get('GITHUB_SHA')});raise
if __name__=='__main__':main()
