#!/usr/bin/env python3
"""Imported audit only of the retained original ba1a object; no proof build or replay."""
from pathlib import Path,PurePosixPath
import argparse,fcntl,hashlib,importlib.util,json,os,re,shutil,subprocess,sys,time,traceback
REPO='taco-jpg/p196-algorithm'
TASK='p196-2fda-local060-ba1a-original-object-audit-recovery002'
MODULE='P196.Actual196C2NongrowingSixColumnObstruction'
NAMES=['Actual196C2NongrowingSixColumnObstruction.excluded_sixth_rows_checked','Actual196C2NongrowingSixColumnObstruction.actual_excluded_c2_sixth_impossible','Actual196C2NongrowingSixColumnObstruction.actual_excluded_c2_sixth_root_impossible']
FIXED={
 'native162_driver.py':('26cba655829a0c4b45ae26cd4f9b99f78fc19b7a','2f9220f983f1939d794334ceb92cad3da5606ed7c759bf344f9ebe535ab56454',17912),
 'runtime_bootstrap.py':('a68b0543c4ab5930fe340af1bb3f8cf0fe85d1cb','9882d095da07f2890bd6909cfd3d9aed1def19fbba409769a45e399ec3eef194',6570),
 'original-source.lean.txt':('ba1a44a5f209022ffc635810edec92f9b6623095','fb993e7e9e1dcc45aed40f9c09a5565875a182d2116aa2971964b3e330f1666f',10744),
 'original-ImportedAudit.lean':('8892dbddb37b9df2a7959a5fa46eec14a81cc5c5','664e17a63b235a9b59c8e4a38b04dc0df63e6ed6c5fc654c671339959601f5f5',582),
 'original-result.json':('3d3b5763eb6f00dfcd6acd188b72c51b3fa9cbed','86a4234d82b7e058efda326a24a5e30f578c3635d55330310a2c5239209cde69',4632),
 'original-plan.json':('0d143c960119f015299a458c5a976094ffbe79d1','4cc6f2b600a7190f8e72f92b91bb7ce3c0f8aa4c68666f7896b9bcd955e88325',63149),
 'original-native162-inputs.json':('6ab72032ab5330f835e6621c63c77020601ec9ed','a6c8ab2e216ea72a3c6adf2d7f910f2366cea09e40fc79860f16012fcd6348f1',1497250),
 'original-audit001-controller.py':('60b680672e5321462c5837bb5478a5e5765cd17e','dcd844edca575c910830cc517b7c40090c2c3f1169fd7bbfe8bab284af326572',7397)}
def as_pin(t):return dict(zip(('blob','sha256','bytes'),t))
SOURCE=as_pin(FIXED['original-source.lean.txt']);AUDIT=as_pin(FIXED['original-ImportedAudit.lean'])
OBJECT=as_pin(('480bcab04dc92a8c310adf45e8b122621bfa8e0a','d3f455674a2b5b91334aa57dcaaaa46166c9a2be9718d3d908a10bbd512dfa45',465216))
LIMITS={'address_space_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1210,'threads':1}
ALLOWED={'propext','Classical.choice','Quot.sound'}
def pin(raw):return {'blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}
def exact(raw,want):
 assert pin(raw)=={k:want[k] for k in ('blob','sha256','bytes')},('identity mismatch',want,pin(raw))
 return raw
def safe_relative(name):
 assert isinstance(name,str) and name and '\\' not in name
 p=PurePosixPath(name);assert not p.is_absolute() and not ({'..','.git'}&set(p.parts))
 return p
def safe_file(root,name):
 p=root.joinpath(*safe_relative(name).parts);assert p.is_file() and not p.is_symlink(),name
 p.resolve(strict=True).relative_to(root.resolve());return p
def save(path,value):
 path.parent.mkdir(parents=True,exist_ok=True);temp=path.with_name(path.name+'.tmp')
 temp.write_text(json.dumps(value,indent=2)+'\n');temp.replace(path)
def paths():
 root=Path(os.environ['P196_AUDIT002_PACKET']).resolve();base=Path(os.environ['RUNNER_TEMP'])/'p196-2fda-native162'
 return root,base,base/'evidence'
def git(*args,check=True):
 p=subprocess.run(['git',*args],capture_output=True,check=False)
 if check:assert p.returncode==0,('git failed',args,p.returncode)
 return p
def collect_wires(parents):
 calls=[]
 def add(p):
  assert re.fullmatch('[0-9a-f]{40}',p['blob']) and re.fullmatch('[0-9a-f]{64}',p['sha256'])
  assert isinstance(p['bytes'],int) and not isinstance(p['bytes'],bool) and p['bytes']>=0
  calls.append({k:p[k] for k in ('blob','sha256','bytes')})
 def locator(loc,expected):
  kind=loc['kind']
  if kind=='public_git_utf8_source_blob':assert loc['pin']==expected;add(expected)
  elif kind=='literal_utf8':exact(loc['text'].encode(),expected)
  elif kind=='existing_archive_descriptor':
   raw=exact(loc['complete_descriptor_text'].encode(),loc['descriptor_pin'])
   for p in json.loads(raw)['compressed_transport']['parts']:add({'blob':p.get('blob',p.get('git_blob_sha1_computed')),'sha256':p['sha256'],'bytes':p['bytes']})
  elif kind=='existing_exporter04_record_segments':
   for p in loc['complete_record_locator']['segments']:add(p['part'])
  elif kind=='existing_original_encoded_record':
   if isinstance(loc['packet'],dict):add(loc['packet'])
   else:
    for p in loc['resolved_packet']['literal_parts']:add(p['pin'])
  elif kind in ('existing_gzip_base64_literal_parts','existing_raw_base64_literal_parts'):
   for p in loc['literal_parts']:add(p['pin'])
  elif kind=='existing_native_zlib_json_packet':add(loc['packet'])
  else:raise AssertionError(('unsupported locator',kind))
 for row in parents:
  for kind in ('source','object'):locator(row['locators'][kind],row[kind])
 unique={}
 for p in calls:
  if p['blob'] in unique:assert unique[p['blob']]==p
  else:unique[p['blob']]=p
 return calls,list(unique.values())
def frozen_inputs(root):
 controls=json.loads(exact(safe_file(root,'controls.json').read_bytes(),json.loads(os.environ['P196_AUDIT002_CONTROLS_PIN'])))
 assert controls['schema']=='p196.ba1a.hosted-audit002.controls.v1'
 required=set(FIXED)|{'hosted060_audit002.py','native162-inputs.json','wire-manifest.json','original-interruption001.json','original-runtime.json','original-runtime-payload-qualification.json','original-strict-build.json','original-strict-build.log','original-official-replay.json','original-official-replay.log','first-object-transport.json','ba1a-original-object.gzip.base64.txt'}
 assert required<=set(controls['files'])
 texts={n:exact(safe_file(root,n).read_bytes(),p) for n,p in controls['files'].items()}
 for n,p in FIXED.items():exact(texts[n],as_pin(p))
 old=json.loads(texts['original-result.json']);plan=json.loads(texts['original-plan.json'])
 original_cfg=json.loads(texts['original-native162-inputs.json']);cfg=json.loads(texts['native162-inputs.json'])
 assert old['status']=='RUNNING' and old['target']['module']==MODULE and old['target']['source']==SOURCE and old['object']==OBJECT
 assert old['target']['endpoints']==NAMES and old['plan']==as_pin(FIXED['original-plan.json']) and old['configuration']==as_pin(FIXED['original-native162-inputs.json']) and old['driver']==as_pin(FIXED['native162_driver.py'])
 assert len(old['stages'])==2 and [s['name'] for s in old['stages']]==['strict-build','official-replay']
 for s in old['stages']:
  assert s['status']=='passed' and s['exit_code']==0 and not s['wall_timeout']
  assert json.loads(texts['original-'+s['name']+'.json'])==s
  exact(texts['original-'+s['name']+'.log'],s['log_pin'])
 assert plan['source']==SOURCE and plan['imports']==old['target']['imports'] and plan['endpoints']==NAMES
 assert plan['limits']==LIMITS and set(plan['allowed_axioms'])==ALLOWED and plan['native_parent_count']==106
 assert cfg['targets']==[] and len(cfg['parents'])==106 and not cfg.get('parent_reuse') and cfg['runtime_artifact']==original_cfg['runtime_artifact']
 original={r['module']:r for r in original_cfg['parents']};selected={r['module']:r for r in cfg['parents']};assert len(selected)==106
 expected_files={};prefix='/tmp/p196-2fda-local060/p196-2fda-native162/parents/'
 for n,r in selected.items():
  assert r==original[n],n
  expected_files[prefix+'sources/'+n.replace('.','/')+'.lean']=r['source'];expected_files[prefix+'lib/'+n.replace('.','/')+'.olean']=r['object']
 assert expected_files==plan['input_files']
 needed=set()
 def visit(n):
  if n in ('Std','Lean') or n.startswith('Init.'):return
  assert n in selected,n
  if n in needed:return
  needed.add(n)
  for x in selected[n]['imports']:visit(x)
 for n in plan['imports']:visit(n)
 assert needed==set(selected)
 assert texts['original-ImportedAudit.lean'].decode()=='import '+MODULE+'\n'+''.join('#check @'+n+'\n#print axioms '+n+'\n' for n in NAMES)
 interruption=json.loads(texts['original-interruption001.json'])
 assert interruption['target_result']==as_pin(FIXED['original-result.json']) and interruption['object']==OBJECT and interruption['original_controller_exit']==-9 and interruption['original_completed_stages']==old['stages'] and interruption['unsealed_stage']['exit_code'] is None
 prior=controls['original_audit001_failure'];assert prior['control']==as_pin(FIXED['original-audit001-controller.py']) and prior['reported_exit_code']==137 and prior['closed_failure'] is True
 transport=json.loads(texts['first-object-transport.json'])
 assert transport['raw']==OBJECT and transport['source']==SOURCE and transport['codec']=='gzip+base64' and transport['encoding']['raw_object_encoding_invocations']==1
 exact(texts['ba1a-original-object.gzip.base64.txt'],transport['opaque'])
 return controls,texts,cfg,old,plan,transport
def preflight():
 root,base,out=paths();out.mkdir(parents=True,exist_ok=True);report=out/'audit002-preflight.json';assert not report.exists()
 state={'schema':'p196.ba1a.audit002.preflight.v1','status':'RUNNING','native_calls':0,'provider_compilations':0,'provider_replays':0,'remaining_target_calls':0};save(report,state)
 try:
  controls,texts,cfg,old,plan,transport=frozen_inputs(root);execution=controls['execution']
  assert os.environ['GITHUB_REPOSITORY']==REPO==execution['repository'] and os.environ['GITHUB_EVENT_NAME']=='push' and os.environ['GITHUB_RUN_ATTEMPT']=='1' and os.environ['GITHUB_REF']==execution['branch_ref']
  event=json.loads(Path(os.environ['GITHUB_EVENT_PATH']).read_bytes())
  assert event['repository']['full_name']==REPO and not event.get('deleted',False) and not event.get('forced',False)
  assert event['after']==os.environ['GITHUB_SHA']
  head=git('rev-parse','HEAD').stdout.decode().strip();assert head==event['after']
  assert git('show','-s','--format=%P','HEAD').stdout.decode().split()==[event['before']]
  assert git('show','-s','--format=%P',event['before']).stdout.decode().split()==[execution['preparation_parent_commit']]
  activation=execution['activation_path'];safe_relative(activation)
  assert git('diff-tree','--no-commit-id','--name-status','-r','HEAD').stdout.decode().splitlines()==['A\t'+activation]
  assert git('cat-file','-e',event['before']+':'+activation,check=False).returncode!=0
  launch=json.loads(git('cat-file','blob',head+':'+activation).stdout)
  assert launch['schema']=='p196.ba1a.audit002.launch.v1' and launch['controls']==pin((root/'controls.json').read_bytes()) and launch['prepared_commit']==event['before'] and launch['operation']=='IMPORTED_AUDIT_RECOVERY002_ONLY' and launch['source']==SOURCE and launch['object']==OBJECT
  auth=launch['native_lease'];assert auth['task']==TASK and auth['agent_id']==controls['authorization']['agent_id'] and auth['fencing_token']==controls['authorization']['fencing_token'] and auth['updated_ms']<=int(time.time()*1000)<auth['expires_ms']
  calls,entries=collect_wires(cfg['parents']);manifest=json.loads(texts['wire-manifest.json'])
  assert manifest['entries']==entries and manifest['count']==len(entries) and manifest['bytes']==sum(x['bytes'] for x in entries) and manifest['original_loader_call_occurrences']==len(calls)
  wire_root=Path(os.environ['GITHUB_WORKSPACE']).joinpath(*safe_relative(controls['existing_wire_directory']).parts)
  cache=base/'wire';assert not cache.exists();cache.mkdir(parents=True)
  for want in entries:
   raw=exact(safe_file(wire_root,want['blob']).read_bytes(),want);dest=cache/want['blob']
   with dest.open('xb') as stream:stream.write(raw)
   dest.chmod(0o444)
  saved=out/'audit002-controls';saved.mkdir()
  for n in list(controls['files'])+['controls.json']:
   dest=saved.joinpath(*safe_relative(n).parts);dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(safe_file(root,n),dest)
  shutil.copyfile(safe_file(Path(os.environ['GITHUB_WORKSPACE']),execution['workflow_path']),saved/'workflow.yml.txt');save(saved/'launch.json',launch)
  state.update(status='PASSED',controls=pin((root/'controls.json').read_bytes()),run_id=int(os.environ['GITHUB_RUN_ID']),run_attempt=1,commit=head,original_source=SOURCE,original_object=OBJECT,exact_original_parent_pairs=106,wire_files=len(entries),wire_bytes=manifest['bytes'],native_lease=auth,first_run_guard='Unique added activation path; exact preparation parent; nonforced push; run_attempt one.',configuration=pin(texts['native162-inputs.json']))
 except BaseException as e:
  state.update(status='FAILED',error={'type':type(e).__name__,'message':str(e),'traceback':traceback.format_exc()});raise
 finally:
  save(report,state);print(json.dumps({k:state.get(k) for k in ('status','exact_original_parent_pairs','wire_files','native_calls','error')}),flush=True)
def sha_file(path):
 h=hashlib.sha256();size=0
 with path.open('rb') as stream:
  for b in iter(lambda:stream.read(1048576),b''):h.update(b);size+=len(b)
 return h.hexdigest(),size
def runtime_snapshot(base,qualification):
 rows=[];tools=base/'tools'
 for item in qualification['checked']:
  row=item['original'];p=tools.joinpath(*safe_relative(row['path']).parts);p.resolve(strict=True).relative_to(tools.resolve())
  digest,n=sha_file(p);assert digest==row['sha256'] and n==row['bytes'],row['path']
  rows.append({'original_path':row['path'],'restored_path':str(p),'sha256':digest,'bytes':n})
 assert len(rows)==qualification['selected_file_count']==1491
 return rows
def parent_snapshot(base,cfg,D):
 rows={}
 for row in cfg['parents']:
  rel=row['module'].replace('.','/')
  for kind,directory,suffix in (('source','sources','.lean'),('object','lib','.olean')):
   p=base/'parents'/directory/(rel+suffix);raw=D.exact(p.read_bytes(),row[kind]);rows[str(p)]=pin(raw)
   if kind=='source':assert D.imports(raw.decode())==row['imports']
 assert len(rows)==212
 return rows
def audit():
 root,base,out=paths();controls,texts,cfg,old,plan,transport=frozen_inputs(root)
 pre=json.loads((out/'audit002-preflight.json').read_bytes());assert pre['status']=='PASSED' and pre['controls']==pin((root/'controls.json').read_bytes())
 run=out/'c2-six-column-obstruction-audit-recovery002';assert not run.exists();run.mkdir()
 record={'schema':'p196.ba1a.audit002.original-object-recovery.v1','status':'PREPARING','source':SOURCE,'object':OBJECT,'original_result':as_pin(FIXED['original-result.json']),'original_plan':as_pin(FIXED['original-plan.json']),'original_completed_stages':old['stages'],'original_unsealed_audit':json.loads(texts['original-interruption001.json'])['unsealed_stage'],'original_controller_exit':-9,'original_audit001_failure':controls['original_audit001_failure'],'current_imported_audit_attempts':0,'repeated_strict_builds':0,'repeated_official_replays':0,'provider_compilations':0,'provider_replays':0,'remaining_target_calls':0,'new_object_encodings':0,'actual196_resolved':False,'helper':pin(Path(__file__).read_bytes()),'controls':pre['controls'],'host_context':'Fresh hosted executor; path changes recorded; original source/object identities unchanged.'}
 save(run/'result.json',record);lock=None;success=False
 try:
  spec=importlib.util.spec_from_file_location('p196_original_driver_audit002',root/'native162_driver.py');D=importlib.util.module_from_spec(spec);spec.loader.exec_module(D)
  assert D.LIMIT==LIMITS and D.ALLOWED==ALLOWED and D.BASE==base
  mat=json.loads((out/'materialization.json').read_bytes());assert mat['status']=='PASSED' and mat['configuration']==pin(texts['native162-inputs.json']) and len(mat['rows'])==106
  assert mat['rows']==[{k:r[k] for k in ('module','source','object','imports')} for r in cfg['parents']]
  runtime=json.loads((out/'runtime.json').read_bytes());old_runtime=json.loads(texts['original-runtime.json'])
  assert runtime['status']=='PASSED' and runtime['original_manifest']==old_runtime['original_manifest'] and runtime['toolchain']==old_runtime['toolchain'] and runtime['checker_revision']==old_runtime['checker_revision']
  for label in ('compiler','checker'):
   r=runtime[label];previous=old_runtime[label];assert r['sha256']==previous['sha256'] and r['bytes']==previous['bytes']
   assert sha_file(Path(r['path']))==(r['sha256'],r['bytes'])
  qualification=json.loads(texts['original-runtime-payload-qualification.json']);runtime_before=runtime_snapshot(base,qualification);before=parent_snapshot(base,cfg,D)
  save(run/'restored-parent-snapshot.json',before);save(run/'restored-runtime-snapshot.json',runtime_before)
  raw=D.inflate(D.encoded(texts['ba1a-original-object.gzip.base64.txt'].decode('ascii')),'gzip',OBJECT['bytes']);D.exact(raw,OBJECT)
  obj=run/'Actual196C2NongrowingSixColumnObstruction.olean';D.write_exact(obj,raw,OBJECT)
  dest=D.LIB/(MODULE.replace('.','/')+'.olean');assert not dest.exists();dest.parent.mkdir(parents=True,exist_ok=True);os.link(obj,dest)
  source=run/'source.lean.txt';D.write_exact(source,texts['original-source.lean.txt'],SOURCE)
  audit_path=run/'ImportedAudit.lean';D.write_exact(audit_path,texts['original-ImportedAudit.lean'],AUDIT)
  work=base/'audit002-work';work.mkdir();compiler=runtime['compiler']['path']
  env=dict(os.environ,LEAN_PATH=str(D.LIB),LEAN_NUM_THREADS='1');env['PATH']=str(Path(compiler).parent)+os.pathsep+env['PATH']
  for k in ('GH_TOKEN','GITHUB_TOKEN','LEAN_SYSROOT','LD_LIBRARY_PATH'):env.pop(k,None)
  lock=open(base.parent/'p196-native-heavy.lock','a+');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB);cpu=min(os.sched_getaffinity(0))
  auth=pre['native_lease'];assert auth['updated_ms']<=int(time.time()*1000)<auth['expires_ms'],'Delegated lease expired before audit start'
  record.update(status='RUNNING_IMPORTED_AUDIT',current_imported_audit_attempts=1,runtime_receipt=pin((out/'runtime.json').read_bytes()),materialization_receipt=pin((out/'materialization.json').read_bytes()),restored_parents=pin((run/'restored-parent-snapshot.json').read_bytes()),restored_runtime=pin((run/'restored-runtime-snapshot.json').read_bytes()),audit_source=AUDIT)
  save(run/'result.json',record)
  row=D.stage(run,'imported-audit',[compiler,'-j1','-DwarningAsError=true',str(audit_path)],env,work,cpu)
  record['recovered_imported_audit']=row;record['status']='FAILED_IMPORTED_AUDIT'
  if row['status']=='passed':
   imported=D.axioms((run/'imported-audit.log').read_text(),NAMES);assert imported==old['build_axioms']
   record.update(imported_axioms=imported,status='PASSED',audited_public_theorems=3)
  assert parent_snapshot(base,cfg,D)==before and runtime_snapshot(base,qualification)==runtime_before
  D.exact(obj.read_bytes(),OBJECT);D.exact(dest.read_bytes(),OBJECT);D.exact(source.read_bytes(),SOURCE);D.exact(audit_path.read_bytes(),AUDIT)
  record.update(input_files_unchanged=True,same_object_unchanged=True,runtime_selected_payloads_unchanged=True,known_started_native_stage_invocations=4,audit001_stage_start='UNBOUND: Root reported exit137, retained separately from the four evidenced stage starts',known_history=['original strict PASS','original same-object replay PASS','original imported audit started; controller -9; stage exit unrecorded','audit recovery001 reported exit137; stage start unbound','this audit recovery002'])
  success=record['status']=='PASSED'
 except BaseException as e:
  record.update(previous_status=record['status'],status='RECOVERY002_FAILED',error={'type':type(e).__name__,'message':str(e),'traceback':traceback.format_exc()})
 finally:
  if lock is not None:fcntl.flock(lock,fcntl.LOCK_UN);lock.close()
  save(run/'result.json',record);print(json.dumps({k:record.get(k) for k in ('status','current_imported_audit_attempts','audited_public_theorems','repeated_strict_builds','repeated_official_replays','remaining_target_calls','error')}),flush=True)
 return 0 if success else 1
def emit(raw):
 value=raw.decode('utf-8');want=pin(raw);size=16000
 print('HOSTED060_AUDIT002_INLINE_BLOB_BEGIN '+json.dumps({'pin':want,'characters':len(value),'chunk_count':(len(value)+size-1)//size}),flush=True)
 for offset in range(0,len(value),size):print('HOSTED060_AUDIT002_INLINE_CHUNK '+json.dumps({'blob':want['blob'],'start':offset,'end_exclusive':min(offset+size,len(value)),'text':value[offset:offset+size]},ensure_ascii=False),flush=True)
 print('HOSTED060_AUDIT002_INLINE_BLOB_END '+json.dumps({'pin':want}),flush=True)
def finalize():
 root,base,out=paths();controls,texts,cfg,old,plan,transport=frozen_inputs(root)
 export=Path(os.environ['RUNNER_TEMP'])/'p196-audit060-recovery002-export';assert not export.exists();export.mkdir()
 known={p['blob']:p for p in list(controls['files'].values())+controls.get('already_public_extra_utf8_pins',[])};known[pin((root/'controls.json').read_bytes())['blob']]=pin((root/'controls.json').read_bytes())
 entries=[];new={}
 for p in sorted(out.rglob('*')):
  if not p.is_file() or p.is_symlink():continue
  raw=p.read_bytes();want=pin(raw);row={'path':str(p.relative_to(out)),'pin':want}
  if p.suffix=='.olean':
   assert want==OBJECT;row.update(kind='ORIGINAL_RAW_OBJECT',existing_first_transport=transport['opaque'])
  else:
   raw.decode('utf-8')
   if want['blob'] in known:assert known[want['blob']]==want;row['kind']='EXISTING_EXACT_UTF8'
   else:row['kind']='INLINE_UTF8';new.setdefault(want['blob'],raw)
  entries.append(row)
 manifest={'schema':'p196.ba1a.audit002.evidence-manifest.v1','files':entries,'source':SOURCE,'object':OBJECT,'object_first_transport':transport['opaque'],'no_raw_object_reencoding':True}
 mr=(json.dumps(manifest,indent=2)+'\n').encode();(export/'evidence-manifest.json').write_bytes(mr)
 rp=out/'c2-six-column-obstruction-audit-recovery002/result.json';native=json.loads(rp.read_bytes()) if rp.exists() else {'status':'NO_AUDIT_RESULT'}
 outcome=os.environ.get('P196_NATIVE_ARTIFACT_OUTCOME','unknown');artifact_id=os.environ.get('P196_NATIVE_ARTIFACT_ID','')
 assert outcome in ('success','failure','cancelled','skipped','unknown')
 if outcome=='success':assert artifact_id.isdigit() and int(artifact_id)>0
 receipt={'schema':'p196.ba1a.audit002.connected-publication-receipt.v1','status':'ORIGINALS_EMITTED_FOR_CONNECTED_PUBLICATION','native_status':native['status'],'manifest':pin(mr),'native_artifact':{'step_outcome':outcome,'artifact_id':artifact_id or None},'new_inline_utf8_objects':len(new),'raw_object_first_transport':transport['opaque'],'source_compilations':0,'official_replays':0,'remaining_target_calls':0,'new_raw_object_encodings':0,'publication_api_calls':0,'actual196_resolved':False}
 rr=(json.dumps(receipt,indent=2)+'\n').encode();(export/'emission-receipt.json').write_bytes(rr)
 for blob,raw in new.items():(export/(blob+'.txt')).write_bytes(raw);emit(raw)
 emit(mr);emit(rr);print(json.dumps({'native_status':receipt['native_status'],'emission_status':receipt['status'],'native_artifact':receipt['native_artifact'],'manifest':pin(mr),'receipt':pin(rr)}),flush=True)
def main():
 parser=argparse.ArgumentParser();parser.add_argument('phase',choices=('preflight','audit','finalize'));phase=parser.parse_args().phase
 if phase=='preflight':preflight()
 elif phase=='audit':raise SystemExit(audit())
 else:finalize()
if __name__=='__main__':main()
