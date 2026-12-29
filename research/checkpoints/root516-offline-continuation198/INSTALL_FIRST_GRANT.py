import pathlib,json,hashlib,time,sys,ast
r=pathlib.Path('/workspace/scratch/root516-library-transport198');p=r/'packet';target=pathlib.Path('/workspace/scratch/cap-three-unrun-after-reflected195')
def pin(path):
 b=pathlib.Path(path).read_bytes()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
prep=json.loads((r/'PREPARATION_PUBLICATION.json').read_text());grant=json.loads((r/'GRANT_PUBLICATION.json').read_text())
tree=ast.parse((p/'verify_serial_stages.py').read_text())
loops=[n for n in tree.body if isinstance(n,ast.For) and isinstance(n.target,ast.Tuple) and all(isinstance(x,ast.Name) for x in n.target.elts) and [x.id for x in n.target.elts]==['field','name'] and isinstance(n.iter,ast.List)]
assert len(loops)==1
pairs=ast.literal_eval(loops[0].iter);bindings=dict(pairs);assert len(bindings)==len(pairs)
assert len(bindings)==34
assert bindings['prior_join_validator']=='PRIOR_JOIN_VALIDATOR.py' and bindings['required_headten_admission']=='REQUIRED_HEADTEN_ADMISSION.json'

assert bindings['reflected_admission_validator']=='REFLECTED_ADMISSION_VALIDATOR.py'
assert bindings['required_reflected_admission']=='REQUIRED_REFLECTED_ADMISSION.json'
assert bindings['closed_recovery_report']=='reference/Closed45161/LEAN_VERIFICATION.json'
assert pin(p/'verify_serial_stages.py')['sha256']=='b7251089e24373cae7e9419814b0ca00ee225a9f5f1327440238e99addce16bf'
assert pin(p/'INPUT_BINDINGS.json')['sha256']=='31628d137a168152e7c9df86b5db166eb259634c00e8b55b07705af49ef44fd6'
assert pin(p/'ROOT_INSTALLATION_NOTE.json')['sha256']=='b79de65746c515fef17a7c5d3e666dc886e9ab5a50a6e41c497fbbee45c1142d'
note=json.loads((p/'ROOT_INSTALLATION_NOTE.json').read_text())
assert note['intended_operative_root']==str(target) and note['root_only_install_grant_and_launch'] is True
assert note['retained_never_launched_prospective_path'] is True and note['expected_native_processes_after_future_grant']==9
assert note['exact_total'] is None and note['known_lower_bound_seconds']=='3177.7673942729926' and note['unknown70705_retained'] is True
assert pin(p/'reference/CurrentPeer198/INDEPENDENT_CONTROL_REVIEW.json')['sha256']=='9af4ac43b4d02a861ff53c34b8435e69febb80fd80bde75c76041bf10b6a95c3'
assert pin(target/'LOCAL_COMPLETE.json')['sha256']=='97741de4885c41394b40d84b91bb3137155826eefe37dacdace60d6463b5b2ee'
assert pin(target/'LOCAL_READBACK.json')['sha256']=='45860d7f9987e8a02af72a87261f8271007ef5d18e5c4deceaaf0882b3dddfbc'
old=json.loads((target/'LOCAL_COMPLETE.json').read_text());old_readback=json.loads((target/'LOCAL_READBACK.json').read_text())
assert old['files']==old_readback['file_count']==len(old_readback['files'])==238
assert len({row['file'] for row in old_readback['files']})==238
for row in old_readback['files']:
 name=row['file'];part=pathlib.PurePosixPath(name)
 assert not part.is_absolute() and '..' not in part.parts and '\\' not in name
 assert not (target/name).is_symlink() and pin(target/name)=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']},name
assert pin(target/'FULL_PACKET.json')=={k:old['full_packet'][k] for k in ['bytes','sha256','git_blob_sha1','mode']}
inputs=json.loads((p/'INPUT_BINDINGS.json').read_text())
assert len(inputs['objects'])==48 and len(inputs['runtime_and_standard'])==1476 and len(inputs['sources'])==6
assert inputs['component_order']==['OneEightLow111ZeroNineFutureEntry','OneEightLow111ZeroPositiveMatchedReturn','OneEightLow111FourReturn']
assert not any((target/'objects'/(name.replace('.','/')+'.olean')).exists() for name in inputs['component_order'])
authority=json.loads((p/'PRELAUNCH_AUTHORITY.json').read_text())
assert authority['native_enabled'] is True and authority['agent']==516 and authority['fence']==8
assert authority['attempt_kind']=='THREE_UNRUN_AFTER_REFLECTED_JOINED_ADMISSION'
assert authority['task']['taskId']=='p196-f86-u26-one-sevenrows49-column50-continuation'
assert authority['task']['agentNumber']==516 and authority['task']['fence']==8 and authority['task']['owner']=='bowen'
assert authority['task']['status']=='active' and authority['task']['expiresAt']>time.time_ns()//1000000
assert json.loads((p/'CURRENT_TASK_SNAPSHOT.json').read_text())['task']==authority['task']
assert authority['limits']=={'memory_bytes':8589934592,'cpu_seconds':600,'wall_seconds':900,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3}
assert authority['root_review_complete'] is True and authority['accepted_parent_stage_repeats']==0
publication={'schema':198,'status':'PASS_COMPLETE_PRELAUNCH_READBACK','transport':'CHATGPT_LIBRARY_PINNED_VERSION','commit':None,'readback':None,'approved_preparation_commit':None,'approved_preparation_readback':None,'git_publication_pending':True,'approved_preparation':prep,'library_publication':grant,'preparation_readback_binding':pin(p/'LIBRARY_PREPARATION_READBACK.json'),'library_readback_binding':pin(p/'LIBRARY_PRELAUNCH_READBACK.json'),'transport_validator_binding':pin(p/'LIBRARY_PUBLICATION_VALIDATOR.py')}
publication.update({field:pin(p/name) for field,name in bindings.items()})
assert not (target/'ACTIVATION_CONSUMED.json').exists() and not (target/'LEAN_VERIFICATION.json').exists()
manifest=json.loads((r/'GRANT_MANIFEST.json').read_text())

assert len(manifest['files'])==425
assert len(json.loads((r/'PREPARATION_MANIFEST.json').read_text())['files'])==423
sys.dont_write_bytecode=True
sys.path.insert(0,str(p));from LIBRARY_PUBLICATION_VALIDATOR import validate_library_publication
staged_verdict=validate_library_publication(p,publication,pin)
assert staged_verdict['preparation_members']==423 and staged_verdict['grant_members']==425
assert not (r/'INSTALLATION_RECEIPT.json').exists()
assert not (r/'installation_history').exists(), 'Existing installation history requires explicit separate recovery'
(r/'installation_history').mkdir()
for name in ['LOCAL_COMPLETE.json','LOCAL_READBACK.json']:
 saved=r/'installation_history'/('ORIGINAL_'+name);assert not saved.exists();saved.write_bytes((target/name).read_bytes())
preimages={}
for name in list(manifest['files'])+['LIBRARY_PRELAUNCH_READBACK.json','PRELAUNCH_PUBLICATION.json']:
 current=target/name
 if current.exists():
  assert current.is_file() and not current.is_symlink(),name
  preimages[name]={'binding':pin(current),'permissions':current.stat().st_mode&0o777}
(r/'INSTALLATION_PREIMAGE_PLAN.json').write_text(json.dumps({'schema':198,'original_body_count':238,'original_full_packet':pin(target/'FULL_PACKET.json'),'preimages':preimages,'native_started':0},indent=2)+'\n')
for name,expected in manifest['files'].items():
 assert pin(p/name)==expected,name
 out=target/name;out.parent.mkdir(parents=True,exist_ok=True);body=(p/name).read_bytes()
 if out.exists() and out.read_bytes()==body:continue
 if out.exists():
  saved=r/'installation_history'/name;saved.parent.mkdir(parents=True,exist_ok=True)
  assert not saved.exists();saved.write_bytes(out.read_bytes())
 temp=out.with_name(out.name+'.root198-installing');assert not temp.exists();temp.write_bytes(body);temp.chmod(0o644);temp.replace(out)
(target/'LIBRARY_PRELAUNCH_READBACK.json').write_bytes((p/'LIBRARY_PRELAUNCH_READBACK.json').read_bytes())
body=json.dumps(publication,indent=2)+'\n'
pointer=target/'PRELAUNCH_PUBLICATION.json'
if pointer.exists() and pointer.read_text()!=body:
 saved=r/'installation_history/PRELAUNCH_PUBLICATION.json';saved.parent.mkdir(parents=True,exist_ok=True)
 if saved.exists():assert saved.read_bytes()==pointer.read_bytes()
 else:saved.write_bytes(pointer.read_bytes())
temp=pointer.with_name(pointer.name+'.root198-installing');assert not temp.exists();temp.write_text(body);temp.chmod(0o644);temp.replace(pointer)
(r/'PRELAUNCH_PUBLICATION.json').write_text(body)
sys.path.insert(0,str(target));from LIBRARY_PUBLICATION_VALIDATOR import validate_library_publication
verdict=validate_library_publication(target,publication,pin);assert verdict['preparation_members']==423 and verdict['grant_members']==425;authority=json.loads((target/'PRELAUNCH_AUTHORITY.json').read_text());assert authority['task']['expiresAt']>time.time_ns()//1000000
result={'schema':198,'status':'PASS_CURRENT_LIBRARY_INSTALLATION','whole_grant_files_installed':len(manifest['files']),'library_validation':verdict,'publication_pointer':pin(target/'PRELAUNCH_PUBLICATION.json'),'remaining_task_ms':authority['task']['expiresAt']-time.time_ns()//1000000,'native_started':0,'runner_publication_bindings':len(bindings),'original_body_count':238,'preimage_plan':pin(r/'INSTALLATION_PREIMAGE_PLAN.json'),'operative':str(target),'command':['python3',str(target/'verify_serial_stages.py')]};(r/'INSTALLATION_RECEIPT.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
