"""Held LengthTransport4 gate. LoadedTables11 acceptance is not yet available."""
from pathlib import Path
import argparse,base64,datetime,hashlib,io,json,os,re,subprocess,sys,traceback,zipfile
HERE=Path(__file__).resolve().parent
TARGET='P196.K1WindowRetention.LengthTransport'
LOADED='P196.K1WindowRetention.LoadedTables'
SOURCE_SHA='eaa69dfbbdfe9085bf2e6defbca82900ca777cb6305f31d9fdd5fe48cde144fa'
AUDIT_SHA='3630d54c2187988141bc4d2cccf7394ae20ae2f288f854d7dd384ef0f85e88a2'
CONTRACTS_SHA='cdb750c560fccbf3353e99dd244d1e3a031774fd5fdb1f3508192069f31645d2'
REVIEW_SHA='bd481326c910e339843a9f1e954af5a07db1c581c71d93eb92aa2a4ce8461637'
LOADED_SOURCE_SHA='01221bb6ec8633208270a7a36a4b4187db34dfa5674e6f74a3d6b0d6554598bb'
LOADED_ACCEPTANCE_INTAKE_SHA=None
BOUNDED_SHA='aa23bc3c4157176593f53dfdc12fc1acf385dfac4d15f19aa982dcfac3ee587a'
COMPILER_SHA='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
CHECKER_COMMIT='e11f65c651edd58d68ba260015d2bfde5102cd7f'
ARCHIVE_SHA='046808fe775c8f004fc1d18920816cec30b0086c1676d2aa7fb1158b5c1ac54f'
ALLOWED={'propext','Classical.choice','Quot.sound'}
LIMITS={'address_space_bytes':4294967296,'cpu_seconds':1200,'wall_seconds':1200,'cpu_count':1,'threads':1,'stack_bytes':67108864}
FLAGS=['-j1','-s65536','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true']
ENDPOINTS=[TARGET+'.'+v for v in [
 'constructor_offset_residue','same_clock_geometry','feasible_eq_of_length_residue',
 'feasible_eq_constructor_representative']]
DEPENDENCY_PINS={
 "P196.K1MaskNormalization.Norm": [
  "befc00439816df4c99b1746717caa0704ea0063312b7c3fd5221eff188c5f025",
  "c5fe9415c8252fca26554f52ff37e76d9c5eb5c1394a862aa8906b2bbb501e55"
 ],
 "P196.K1MaskNormalization.ClearBit": [
  "1d95d8fc8cf3f332e00e12e5912f2a3f60a9ef70db79ea77fb0751da8916e04c",
  "beab9ea32d25ba0cda27c91d06a76f7cf01bb9b53d673e5396516e0dc906ebed"
 ],
 "P196.K1MaskNormalization.PairSum": [
  "058e7e022d132e55f5f9dde63b8fc82e0d83679de20148ed5ca94b892feec479",
  "d6a96c9725beb552413f0124cd746c497ac1af2f3937e32e7899b20947a3cea9"
 ],
 "P196.K1WindowRetention.Scans": [
  "49968977cb9a0cf1d771ceb1940e81ab640c1520b39a419945e2996456b4388d",
  "e5f25d37f7f05e01587047ad2621f1912957796f02013ef58650444475859463"
 ],
 "P196.K1WindowRetention.Step": [
  "5925e3fa838658b5a252370743ec3649666b9c1945b897e409cd385b2517ddc7",
  "0773cddd8caeed3994d6bcad2deea6633f5b6e1bf7074cc762a001ea84548f4c"
 ],
 "P196.K1WindowRetention.Horizon": [
  "2d1e6939a0db6dd975f671e35b12c90dfac78fa22916b377768d5efd0f777ce8",
  "b1476bb86315a102d33fbfa735446e4833a2f44ec38616c379118924982afca8"
 ]
}

def digest(data):return hashlib.sha256(data).hexdigest()
def sha(path):return digest(Path(path).read_bytes())
def gitblob(data):return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def atomic(path,value):
 path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
 temp=path.with_name(path.name+'.tmp');temp.write_text(json.dumps(value,indent=2)+'\n');temp.replace(path)
def imports(data):return re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',data.decode(),re.M)
def relative_file(root,name):
 rel=Path(name);assert not rel.is_absolute() and '..' not in rel.parts
 path=root/rel;assert path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(root.resolve())
 return path
def put(path,data,expected,size=None):
 assert digest(data)==expected
 if size is not None:assert len(data)==size
 path=Path(path);path.parent.mkdir(parents=True,exist_ok=True);assert not path.exists()
 path.write_bytes(data);path.chmod(0o444)
def fixed_paths(name,record):
 rel=Path(*name.split('.'))
 assert record['source']=='sources/'+rel.with_suffix('.lean').as_posix()
 assert record['object']=='lib/'+rel.with_suffix('.olean').as_posix()



def validate_metadata(expected):
 assert sha(HERE/'manifest.json')==expected
 c=json.loads((HERE/'manifest.json').read_text());p=json.loads((HERE/'input_plan.json').read_text())
 assert c['repository']==p['repository']=='taco-jpg/p196-algorithm'
 assert c['branch']=='research/serotine77-tailbridge-verify-20261224'
 assert c['ready_to_execute'] is False and c['launch_enabled'] is False
 assert c['controller_sha256']==sha(__file__)
 assert c['bounded_sha256']==sha(HERE/'bounded.py')==BOUNDED_SHA
 for file,key in [('input_plan.json','input_plan_sha256'),('existing_blob_bindings.json','existing_blob_bindings_sha256'),
                  ('existing_blob_tree_entries.json','existing_blob_tree_entries_sha256'),('required_blobs.txt','required_blobs_sha256')]:
  assert sha(HERE/file)==c[key]
 assert c['limits']==LIMITS and c['strict_flags']==FLAGS and c['allowed_axioms']==sorted(ALLOWED)
 assert c['compiler_sha256']==COMPILER_SHA and c['checker_sha256']==CHECKER_SHA and c['checker_source_commit']==CHECKER_COMMIT
 assert c['official_release_archive_sha256']=='6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe'
 assert c['target_order']==p['target_order']==[TARGET] and set(p['targets'])=={TARGET}
 assert set(p['accepted_modules'])==set(DEPENDENCY_PINS)
 assert c['accepted_module_count']==p['accepted_module_count']==6
 assert c['required_accepted_module_count']==p['required_accepted_module_count']==7
 assert c['new_endpoint_count']==p['new_endpoint_count']==4 and p['closure_node_count']==8
 assert p['accepted_dependency_compilations']==p['accepted_dependency_replays']==0 and p['new_target_native_stages']==3
 for name,v in p['accepted_modules'].items():
  fixed_paths(name,v)
  assert [v['source_sha256'],v['object_sha256']]==DEPENDENCY_PINS[name]
  assert v['dependency_compilation'] is False and v['dependency_replay'] is False
  original=v['original_acceptance']
  assert original['module']==name and original['source_sha256']==v['source_sha256'] and original['object_sha256']==v['object_sha256']
  assert all(dep in DEPENDENCY_PINS for dep in v['imports'] if dep.startswith('P196.'))
 assert p['accepted_modules']['P196.K1MaskNormalization.Norm']['original_acceptance']['original_compile_receipt']['warning_as_error'] is False
 assert p['norm_qualification']['warning_as_error'] is False
 for filename,b in p['source_audit_metadata_files'].items():
  data=relative_file(HERE,filename).read_bytes()
  assert digest(data)==b['sha256'] and len(data)==b['bytes'] and gitblob(data)==b['git_blob']
 t=p['targets'][TARGET];fixed_paths(TARGET,t)
 assert t['source_sha256']==c['source_sha256']==SOURCE_SHA and t['audit_sha256']==c['audit_sha256']==AUDIT_SHA
 assert t['contracts_sha256']==c['contracts_sha256']==CONTRACTS_SHA
 assert t['source_checkpoint']==c['source_checkpoint']=='ddc6c77fcec175b8dc3ca8c49c32a204e5c61c8c'
 assert t['source_checkpoint_path']=='research/checkpoints/serotine88-k1-source/length-transport/LengthTransport.lean.txt'
 assert t['source_git_blob']=='9aaf23d53076e5a8424ff8cbf2b00fc92a74867a'
 assert t['audit_git_blob']=='90bfee20cc9450eaacd28caaf02b39bba9e75332'
 assert t['source_file']=='source/LengthTransport.lean.txt' and t['audit_file']=='source/LengthTransportImportedAudit.lean.txt'
 assert t['contracts_file']=='source/contracts.json'
 assert t['object_sha256'] is None and t['object_bytes'] is None and t['acceptance_receipt'] is None
 source=relative_file(HERE,t['source_file']).read_bytes();audit=relative_file(HERE,t['audit_file']).read_bytes()
 assert digest(source)==SOURCE_SHA and len(source)==t['source_bytes']==11855
 assert digest(audit)==AUDIT_SHA and len(audit)==t['audit_bytes']==2540
 assert imports(source)==t['imports']==[LOADED,'Init.Data.Nat.Dvd'] and imports(audit)==[TARGET]
 assert not re.search(rb'\b(?:sorry|admit|native_decide)\b',source+audit)
 assert not re.search(rb'^\s*(?:unsafe\s+)?axiom\b',source+audit,re.M)
 assert t['endpoints']==ENDPOINTS and len(re.findall(r'^example(?:\s|\()',audit.decode(),re.M))==4
 assert re.findall(r'^#print axioms (\S+)\s*$',audit.decode(),re.M)==ENDPOINTS
 printed=re.findall(r'^#print axioms (\S+)\s*$',source.decode(),re.M)
 assert [v if v.startswith(TARGET+'.') else TARGET+'.'+v for v in printed]==ENDPOINTS
 ledger=json.loads(relative_file(HERE,t['contracts_file']).read_text())
 assert ledger['producer']['sha256']==SOURCE_SHA and ledger['audit']['sha256']==AUDIT_SHA
 assert ledger['endpoint_count']==4 and [e['endpoint'] for e in ledger['entries']]==ENDPOINTS
 norm=lambda text:re.sub(r'\s+','',text)
 for e in ledger['entries']:
  assert norm(e['complete_type'])==norm(e['producer_contract'])==norm(e['audit_contract'])
  assert e['actual_named_arguments']==[[name,name] for name in e['parameter_order']]
  assert e['producer_audit_binding_equal_modulo_whitespace'] and e['all_outer_parameters_explicitly_applied']
 assert sum(len(e['parameter_order']) for e in ledger['entries'])==23
 assert sha(HERE/'provenance/INDEPENDENT_REVIEW.md')==c['reused_independent_review_sha256']==REVIEW_SHA
 assert p['reused_independent_source_review']['sha256']==REVIEW_SHA
 assert p['reused_independent_source_review']['new_mathematical_review_performed'] is False
 assert p['pending_dependencies']==[LOADED] and set(p['pending_modules'])=={LOADED}
 assert p['input_bindings_complete'] is False and LOADED_ACCEPTANCE_INTAKE_SHA is None
 assert p['loaded_acceptance_intake'] is None and p['loaded_transport'] is None
 pending=p['pending_modules'][LOADED];fixed_paths(LOADED,pending)
 assert pending['accepted'] is False and pending['status']=='UNACCEPTED_PENDING_ORIGINAL_LOADEDTABLES11_INTAKE'
 assert pending['source_sha256']==LOADED_SOURCE_SHA and pending['source_bytes']==10518
 assert sha(relative_file(HERE,pending['source_file']))==LOADED_SOURCE_SHA
 assert imports(relative_file(HERE,pending['source_file']).read_bytes())==pending['imports']==['P196.K1WindowRetention.Horizon','Init.Data.Int.DivMod.Lemmas']
 for key in ['object_sha256','object_bytes','object_transport_binding','source_transport_binding','acceptance_intake_file',
             'acceptance_intake_sha256','acceptance_checkpoint','strict_compile_receipt','same_object_replay_receipt',
             'full11_type_axiom_audit_receipt','raw_receipt_log_transports','independent_acceptance_intake_review']:
  assert pending[key] is None
 assert len(pending['required_full_audit_endpoints'])==11 and len(set(pending['required_full_audit_endpoints']))==11
 assert re.findall(r'^#print axioms (\S+)\s*$',relative_file(HERE,pending['historical_source_only_audit_file']).read_text(),re.M)==pending['required_full_audit_endpoints']
 records=p['accepted_modules']|p['pending_modules']|p['targets'];visited=set();active=set()
 def visit(name):
  if not name.startswith('P196.') or name in visited:return
  assert name in records and name not in active,name
  active.add(name)
  for dep in records[name]['imports']:visit(dep)
  active.remove(name);visited.add(name)
 visit(TARGET)
 assert visited==set(records) and sorted(visited)==p['project_closure'] and len(visited)==8
 transport=p['transport'];bindings=json.loads((HERE/'existing_blob_bindings.json').read_text())
 assert transport['kind']=='EXISTING_BASE64_ZIP_PARTS' and len(transport['parts'])==len(bindings)==33
 assert transport['archive_sha256']==ARCHIVE_SHA and transport['archive_bytes']==4773561
 assert transport['accepted_checkpoint']=='0479fca08ce2c03869c84882222ae762c0f93023'
 assert transport['selected_source_object_pairs']==6 and transport['restore_nested_archives'] is False
 assert {x['file']:x for x in transport['parts']}==bindings
 assert set((HERE/'required_blobs.txt').read_text().splitlines())=={v['git_blob'] for v in bindings.values()}
 expected_entries=[{'path':'research/ci/serotine77_length4/'+k,'mode':'100644','type':'blob','sha':v['git_blob']} for k,v in bindings.items()]
 assert json.loads((HERE/'existing_blob_tree_entries.json').read_text())==expected_entries
 c['_manifest_sha256']=expected
 return c,p

def control(expected):
 assert os.environ['GITHUB_REPOSITORY']=='taco-jpg/p196-algorithm'
 assert os.environ['GITHUB_REF_NAME']=='research/serotine77-tailbridge-verify-20261224'
 assert os.environ['GITHUB_EVENT_NAME']=='push' and os.environ['GITHUB_RUN_ATTEMPT']=='1'
 c,p=validate_metadata(expected)
 assert not p['pending_dependencies'],'HELD: genuine original LoadedTables11 acceptance has not been integrated.'
 assert LOADED_ACCEPTANCE_INTAKE_SHA is not None,'HELD: no original LoadedTables11 acceptance intake is pinned.'
 assert p['input_bindings_complete'] is True and len(p['accepted_modules'])==7
 assert c['ready_to_execute'] is True and c['launch_enabled'] is True
 return c,p

def check_inputs(c,p,out,object_sha=None):
 assert sha(HERE/'manifest.json')==c['_manifest_sha256'] and sha(__file__)==c['controller_sha256']
 assert sha(HERE/'bounded.py')==BOUNDED_SHA and sha(HERE/'input_plan.json')==c['input_plan_sha256']
 payload=out/'payload';actual_sources=set();expected_objects=set();observed={}
 for name,v in p['accepted_modules'].items():
  src=relative_file(payload,v['source']);obj=relative_file(payload,v['object'])
  assert sha(src)==v['source_sha256'] and src.stat().st_size==v['source_bytes']
  assert sha(obj)==v['object_sha256'] and obj.stat().st_size==v['object_bytes']
  assert imports(src.read_bytes())==v['imports']
  actual_sources.add(src.relative_to(payload/'sources').as_posix())
  expected_objects.add(obj.relative_to(payload/'lib').as_posix())
  observed[name]={'source_sha256':sha(src),'object_sha256':sha(obj),'source_bytes':src.stat().st_size,'object_bytes':obj.stat().st_size}
 t=p['targets'][TARGET];src=relative_file(payload,t['source']);obj=payload/t['object']
 assert sha(src)==SOURCE_SHA and imports(src.read_bytes())==t['imports']
 assert sha(out/'target/AuditTarget.lean')==AUDIT_SHA
 actual_sources.add(src.relative_to(payload/'sources').as_posix())
 if object_sha is None:assert not obj.exists()
 else:
  assert obj.is_file() and not obj.is_symlink() and sha(obj)==object_sha
  expected_objects.add(obj.relative_to(payload/'lib').as_posix())
 assert {f.relative_to(payload/'lib').as_posix() for f in (payload/'lib').rglob('*.olean')}==expected_objects
 assert {f.relative_to(payload/'sources').as_posix() for f in (payload/'sources').rglob('*.lean')}==actual_sources
 return observed

def prepare(c,p,out,blob_root):
 assert not (out/'prepared.json').exists() and not (out/'payload').exists()
 (out/'payload').mkdir();(out/'payload/lib').mkdir()
 record={'status':'running','source_commit':os.environ['GITHUB_SHA'],'manifest_sha256':c['_manifest_sha256'],
  'accepted_modules':len(p['accepted_modules']),'new_targets':1,'new_endpoints':4,'accepted_dependency_compilations':0,
  'accepted_dependency_replays':0,'transport_parts':[],'started_utc':utc()}
 atomic(out/'prepared.json',record)
 try:
  for filename in ['controller.py','bounded.py','manifest.json','input_plan.json','existing_blob_bindings.json','existing_blob_tree_entries.json','required_blobs.txt']:
   data=(HERE/filename).read_bytes();put(out/'controls'/filename,data,digest(data))
  for filename,b in p['source_audit_metadata_files'].items():
   put(out/'controls'/filename,relative_file(HERE,filename).read_bytes(),b['sha256'],b['bytes'])
  transport=p['transport'];parts=[]
  for binding in transport['parts']:
   filename=binding['file'];assert filename.startswith('inputs/nat12/')
   data=relative_file(blob_root,filename).read_bytes()
   assert gitblob(data)==binding['git_blob'] and digest(data)==binding['sha256'] and len(data)==binding['bytes']
   parts.append(data);record['transport_parts'].append(binding);atomic(out/'prepared.json',record)
  raw=base64.b64decode(b''.join(b''.join(parts).split()),validate=True)
  assert digest(raw)==ARCHIVE_SHA and len(raw)==transport['archive_bytes']
  put(out/'original_inputs/nat12-original.zip',raw,ARCHIVE_SHA,transport['archive_bytes'])
  with zipfile.ZipFile(io.BytesIO(raw)) as archive:
   assert len(archive.namelist())==len(set(archive.namelist()))
   for name,v in p['accepted_modules'].items():
    for field in ['source','object']:
     member=archive.getinfo(v[field+'_archive_member'])
     assert not member.is_dir() and member.file_size==v[field+'_bytes']
     put(out/'payload'/v[field],archive.read(member),v[field+'_sha256'],v[field+'_bytes'])
   evidence=transport['original_receipts']|{'manifest.json':transport['original_gate_manifest']}
   for member,binding in evidence.items():
    data=archive.read(member);put(out/'original_provenance'/member,data,binding['sha256'],binding['bytes'])
  t=p['targets'][TARGET]
  put(out/'payload'/t['source'],relative_file(HERE,t['source_file']).read_bytes(),SOURCE_SHA,t['source_bytes'])
  put(out/'target/AuditTarget.lean',relative_file(HERE,t['audit_file']).read_bytes(),AUDIT_SHA,t['audit_bytes'])
  record['observed_input_pairs']=check_inputs(c,p,out)
  record.update(status='prepared',archive_sha256=ARCHIVE_SHA,archive_bytes=len(raw),
   exact_source_count=len(p['accepted_modules'])+1,exact_object_count=len(p['accepted_modules']),norm_original_warning_as_error=False)
 except BaseException as error:
  record.update(status='failed',error=repr(error),traceback=traceback.format_exc());raise
 finally:record['completed_utc']=utc();atomic(out/'prepared.json',record)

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


def verify(c,p,out):
 assert not (out/'global-verification.json').exists()
 prepared=json.loads((out/'prepared.json').read_text())
 assert prepared['status']=='prepared' and prepared['manifest_sha256']==c['_manifest_sha256']
 assert prepared['source_commit']==os.environ['GITHUB_SHA']
 rt=json.loads((out/'runtime.json').read_text());assert rt['status']=='passed'
 assert rt['source_commit']==os.environ['GITHUB_SHA']
 compiler=Path(rt['compiler']);checker=Path(rt['checker']);toolchain=Path(rt['toolchain'])
 assert sha(compiler)==COMPILER_SHA and sha(checker)==CHECKER_SHA
 payload=out/'payload';t=p['targets'][TARGET];src=payload/t['source'];obj=payload/t['object'];directory=out/'target'
 assert not obj.exists();obj.parent.mkdir(parents=True,exist_ok=True)
 env=runtime_env(toolchain);env['LEAN_PATH']=str(payload/'lib')
 assert not {'GH_TOKEN','GITHUB_TOKEN','ACTIONS_RUNTIME_TOKEN','ACTIONS_ID_TOKEN_REQUEST_TOKEN'}&set(env)
 rec={'status':'running','module':TARGET,'source_commit':os.environ['GITHUB_SHA'],
  'mathematical_source_commit':t['source_checkpoint'],'source_sha256':sha(src),'source_git_blob':t['source_git_blob'],
  'audit_sha256':AUDIT_SHA,'audit_git_blob':t['audit_git_blob'],'contracts_sha256':CONTRACTS_SHA,
  'endpoints':ENDPOINTS,'endpoint_count':4,'manifest_sha256':c['_manifest_sha256'],'controller_sha256':sha(__file__),
  'compiler_sha256':sha(compiler),'checker_sha256':sha(checker),'runtime_receipt_sha256':sha(out/'runtime.json'),
  'accepted_imports':len(p['accepted_modules']),'accepted_dependency_compilations':0,'accepted_dependency_replays':0,
  'norm_original_warning_as_error':False,'started_utc':utc(),'actions':[],
  'import_pairs_before':check_inputs(c,p,out),'p196_resolution_claim':False}
 receipt=directory/'strict-object-verification.json';atomic(receipt,rec)
 global_record={'status':'running','module':TARGET,'source_commit':os.environ['GITHUB_SHA'],'manifest_sha256':c['_manifest_sha256'],
  'new_endpoint_count':4,'accepted_imports':len(p['accepted_modules']),'accepted_dependency_compilations':0,'accepted_dependency_replays':0,
  'started_utc':utc(),'p196_resolution_claim':False}
 atomic(out/'global-verification.json',global_record)
 try:
  a=run('strict-compile',[str(compiler)]+FLAGS+['-o',str(obj),str(src)],directory,payload/'sources',env)
  rec['actions'].append(a);atomic(receipt,rec);assert a['passed'] and obj.is_file(),'Strict LengthTransport compilation failed'
  rec['object_sha256']=sha(obj);rec['object_bytes']=obj.stat().st_size
  rec['compile_axioms']=axioms(directory/'strict-compile.log',ENDPOINTS);obj.chmod(0o444)
  assert check_inputs(c,p,out,rec['object_sha256'])==rec['import_pairs_before'];atomic(receipt,rec)
  a=run('official-same-object-replay',[str(checker),TARGET],directory,payload/'sources',env)
  rec['actions'].append(a);atomic(receipt,rec)
  assert a['passed'] and sha(obj)==rec['object_sha256'],'Official same-object replay failed'
  rec['replayed_object_sha256']=sha(obj)
  assert check_inputs(c,p,out,rec['object_sha256'])==rec['import_pairs_before']
  a=run('imported-types-and-axioms',[str(compiler)]+FLAGS+[str(directory/'AuditTarget.lean')],directory,payload/'sources',env)
  rec['actions'].append(a);atomic(receipt,rec);assert a['passed'],'Imported type/axiom audit failed'
  rec['imported_axioms']=axioms(directory/'imported-types-and-axioms.log',ENDPOINTS)
  assert rec['imported_axioms']==rec['compile_axioms']
  rec['import_pairs_after']=check_inputs(c,p,out,rec['object_sha256'])
  assert rec['import_pairs_after']==rec['import_pairs_before']
  assert sha(compiler)==COMPILER_SHA and sha(checker)==CHECKER_SHA
  rec.update(status='passed',same_object_replayed=True,source_unchanged=True,audit_unchanged=True,accepted_imports_unchanged=True)
  global_record.update(status='passed',verified_endpoint_count=4,source_sha256=SOURCE_SHA,object_sha256=rec['object_sha256'],
   object_bytes=rec['object_bytes'],all_sources_unchanged=True,all_imports_unchanged=True)
 except BaseException as error:
  if obj.exists():rec['failure_observed_object_sha256']=sha(obj);rec['failure_observed_object_bytes']=obj.stat().st_size
  rec.update(status='failed',error=repr(error),traceback=traceback.format_exc())
  global_record.update(status='failed',error=repr(error),failed_stage=rec['actions'][-1]['label'] if rec['actions'] else 'before-first-stage')
  raise
 finally:
  rec['completed_utc']=utc();atomic(receipt,rec)
  global_record.update(completed_utc=utc(),receipt='target/strict-object-verification.json',receipt_sha256=sha(receipt))
  atomic(out/'global-verification.json',global_record)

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
  elif args.mode=='runtime':
   prepared=json.loads((out/'prepared.json').read_text())
   assert prepared['status']=='prepared' and prepared['source_commit']==os.environ['GITHUB_SHA']
   assert prepared['manifest_sha256']==c['_manifest_sha256']
   check_inputs(c,p,out)
   bind_runtime(out,Path(args.toolchain).resolve(),Path(args.checker_root).resolve(),Path(args.archive).resolve())
  else:verify(c,p,out)
 except BaseException as error:
  atomic(out/(args.mode+'-failure.json'),{'mode':args.mode,'time_utc':utc(),'error':repr(error),
   'traceback':traceback.format_exc(),'source_commit':os.environ.get('GITHUB_SHA')});raise
if __name__=='__main__':main()
