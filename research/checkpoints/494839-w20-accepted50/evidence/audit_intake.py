import hashlib,io,json,pathlib,stat,subprocess,tarfile,zipfile
root=pathlib.Path('/tmp/p196_frontier_accepted50_51635424665')
downloads=json.loads((root/'DOWNLOADS.json').read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
def safe(name):
 p=pathlib.PurePosixPath(name)
 assert name and not p.is_absolute() and '..' not in p.parts and '\\' not in name and p.as_posix()==name
def read_zip(row):
 raw=(root/(row['name']+'.zip')).read_bytes()
 assert len(raw)==row['bytes'] and sha(raw)==row['sha256']
 with zipfile.ZipFile(io.BytesIO(raw)) as z:
  entries=z.infolist();assert len({e.filename.casefold() for e in entries})==len(entries)
  files={}
  for e in entries:
   safe(e.filename);assert not e.is_dir() and not stat.S_ISLNK(e.external_attr>>16)
   files[e.filename]=z.read(e)
 out=root/row['name'];out.mkdir(exist_ok=True)
 for name,data in files.items():
  p=out.joinpath(*pathlib.PurePosixPath(name).parts);p.parent.mkdir(parents=True,exist_ok=True)
  if p.exists():assert p.read_bytes()==data
  else:p.write_bytes(data)
 return files
zips={r['name']:read_zip(r) for r in downloads}
accepted,closure,evidence=zips['accepted'],zips['closure'],zips['evidence']
assert (len(accepted),len(closure),len(evidence))==(8,112,28)
ar=json.loads(accepted['artifact-source.json']);cr=json.loads(closure['artifact-source.json'])
source='a7842ebfc74bd383b390c66d07fd2092c1526cfc'
assert ar['status']=='accepted-canonical-build-artifact' and cr['status']=='UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS'
assert ar['source_commit']==cr['source_commit']==source and not cr['acceptance_inferred']
for name,value in ar['evidence_sha256'].items():assert sha(accepted[name])==value
for name,pin in cr['preserved_files'].items():assert len(closure[name])==pin['bytes'] and sha(closure[name])==pin['sha256']
def inner(files,record):
 raw=files['lake.tar.zst'];assert sha(raw)==record['archive_sha256'] and len(raw)==record['archive_bytes']
 m=json.loads(files['cache-files.json']);dec=subprocess.run(['zstd','-dq','--stdout'],input=raw,capture_output=True,check=True,timeout=60).stdout
 assert len(dec)<80*1024*1024
 with tarfile.open(fileobj=io.BytesIO(dec),mode='r:') as t:
  entries=t.getmembers();assert len(entries)==len(m['files']) and len({e.name for e in entries})==len(entries)
  assert set(e.name for e in entries)==set(m['files']);members={}
  for e in entries:
   safe(e.name);assert e.isfile() and not e.issym() and not e.islnk()
   data=t.extractfile(e).read();p=m['files'][e.name]
   assert len(data)==e.size==p['bytes'] and sha(data)==p['sha256'];members[e.name]=data
 return m,members
am,ao=inner(accepted,ar);cm,co=inner(closure,cr)
assert len(am['modules'])==50 and len(cm['modules'])==87 and len(ao)==351 and len(co)==610
ledger_raw=ao[am['ledger']];assert ledger_raw==co[cm['ledger']]
ledger=json.loads(ledger_raw)

v=json.loads(accepted['verification.json']);resource=json.loads(accepted['resource-monitor.json'])
bound=json.loads(accepted['cache-binding.json']);manifest=json.loads(accepted['source_manifest.json'])
cfg=json.loads(closure['evidence/INPUTS.json'])
assert sha(closure['evidence/INPUTS.json'])=='7e17d5e1c9be9389640068c481c6cd1f8ece58b918193358cf79321a5cf0e0fd'
assert v['source_commit']==source and v['status']=='passed' and v['mode']=='changed' and not v['errors']
assert v['base']==cfg['fresh_main_base']=='f53d96cfc8711d27bf2c3088667bcd0af26a66ed'
for p in ('rules','build','kernel_replay','axioms'):assert v['phases'][p]['status']=='passed'
k=v['phases']['kernel_replay']
assert k['module_count']==50 and k['accepted_unchanged_count']==40 and k['requested_replay_count']==10 and k['incomplete_count']==0
assert len(k['accepted_module_keys'])==50 and v['phases']['axioms']['endpoint_entries_checked']==133 and len(v['endpoint_audits'])==19
assert set(v['allowed_axioms'])=={'propext','Quot.sound','Classical.choice'} and manifest['source_files']==cfg['source_files']
audits=0
for project,data in v['endpoint_audits'].items():
 assert set(data['requested'])==set(cfg['projects'][project]['endpoints'])==set(data['observed_axioms'])
 for axioms in data['observed_axioms'].values():assert set(axioms)<={'propext','Quot.sound','Classical.choice'}
 audits+=len(data['requested'])
assert audits==133
toolchain=v['toolchain']
def obj(members,module):
 p='.lake/build/lib/lean/'+module.replace('.','/')
 o=members[p+'.olean'];trace=members.get(p+'.trace',b'')
 return {'actual_object_key':sha(toolchain.encode()+o+trace),'olean_sha256':sha(o),'trace_sha256':sha(trace)}
objects={m:obj(co,m) for m in cm['modules']}
for m,key in k['accepted_module_keys'].items():
 assert objects[m]['actual_object_key']==key==ledger[m] and obj(ao,m)==objects[m]
old_keys=dict(bound['accepted37_module_keys']);old_keys.update(bound['ports_accepted_module_keys']);old_keys[cfg['generic']['module']]=bound['generic_accepted_key']
assert len(old_keys)==40 and all(k['accepted_module_keys'][m]==key for m,key in old_keys.items())
assert resource['status']=='passed' and resource['canonical_returncode']==0 and resource['violations']==[]
assert resource['source_commit']==source and resource['memory_limit_bytes']==6442450944
assert resource['invocation_limit_seconds']==resource['module_limit_seconds']==1200 and len(bound['current_object_resource_costs'])==50
for m,cost in {**bound['current_object_resource_costs'],**bound['unchanged_partial_dependency_resource_costs']}.items():
 assert objects[m]['actual_object_key']==cost['actual_object_key'] and cost['known_same_object_compile_replay_seconds']<=1200 and cost['no_historical_cost_reset']
 assert cost['known_same_object_compile_replay_seconds']==cost['recognized_current_compile_replay_seconds']+cost['authenticated_prior_compile_replay_seconds']+cost['authenticated_failed_attempt_same_object_seconds']
for m,h in cfg['current_import_closure_sha256'].items():assert sha(closure['sources/lean/'+m.replace('.','/')+'.lean'])==h
for m,p in cfg['source_files'].items():assert v['source_modules_sha256'][m.removeprefix('lean/').removesuffix('.lean').replace('/','.')]==p['sha256']
prefix='p196-algorithm/p196-algorithm/reports/research/W20PredecessorIntegration/'
for name in accepted:
 if name.endswith('.json'):assert accepted[name]==evidence[prefix+name]
assert evidence['_temp/w20-downstream-verification.json']==accepted['verification.json']==closure['evidence/w20-downstream-verification.json']
assert evidence['_temp/w20-resource-monitor.json']==accepted['resource-monitor.json']==closure['evidence/w20-resource-monitor.json']
artifact=json.loads(evidence[prefix+'artifact.json'])
assert artifact['artifact_id']==17788900920 and artifact['archive_sha256']==ar['archive_sha256']
(root/'actual-ledger.json').write_bytes(ledger_raw)
(root/'all87-object-keys.json').write_text(json.dumps(objects,indent=2,sort_keys=True)+'\n')

files={name:{'bytes':len(data),'sha256':sha(data),'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()} for name,data in accepted.items() if name.endswith('.json')}
files['artifact.json']={'bytes':len(evidence[prefix+'artifact.json']),'sha256':sha(evidence[prefix+'artifact.json'])}
record={'schema':'p196-accepted50-independent-intake-v1','status':'CANONICAL_MATHEMATICS_AND_RESOURCE_PASS_LATER_MAINTENANCE_FAILED','source_commit':source,'base_commit':v['base'],'run_id':51635424665,'job_id':159604799375,'counts':{'modules':50,'projects':19,'endpoints':133,'prior_keys_reused':40,'first_official_replays':10,'compact_members':351,'full_closure_modules':87,'full_closure_members':610,'actual_ledger_entries':len(ledger)},'all_40_prior_selected_keys_unchanged':True,'all_50_actual_object_trace_ledger_keys_match':True,'all_87_sources_and_outputs_authenticated':True,'all_133_axiom_audits_allowed':True,'resource_monitor_passed':True,'max_current_module_seconds':max(resource['module_totals_seconds'].values()),'max_known_selected_same_object_seconds':max(c['known_same_object_compile_replay_seconds'] for c in bound['current_object_resource_costs'].values()),'archive_pins':downloads,'raw_files':files,'actual_ledger':{'bytes':len(ledger_raw),'sha256':sha(ledger_raw)},'failure':{'phase':'later-maintenance','step':28,'diagnostic':'research/checkpoints/494839-w20-combined/ports/MANIFEST.json: digest-mismatch: reports/W20ScalarT240OuterThird53Ports.md'},'whole_workflow_success':False,'local_intake_compiler_or_checker_executed':False,'local_active_cache_or_ledger_modified':False}
(root/'INTAKE.json').write_text(json.dumps(record,indent=2,sort_keys=True)+'\n')
print(json.dumps({k:v for k,v in record.items() if k not in ('raw_files','archive_pins')},indent=2))
