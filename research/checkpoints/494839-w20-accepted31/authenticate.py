"""Read-only authentication of original successful fixed31 archives and receipts."""
from pathlib import Path, PurePosixPath
import collections, hashlib, io, json, math, stat, tarfile, zipfile
import zstandard

ROOT=Path('/dev/shm/p196_accepted31_51699871899')
META=json.loads((ROOT/'REMOTE.json').read_bytes())
SOURCE='186a3e7aa576fc345706d59a7d2f8dc7be610c2b'
LEDGER='.lake/kernel-replay-ok.json'
PREFIX='.lake/build/lib/lean/'
def need(x,msg):
 if not x: raise AssertionError(msg)
def pin(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def save(name,b):
 p=ROOT/name;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():need(p.read_bytes()==b,'existing retained bytes differ '+name)
 else:p.write_bytes(b)
 return pin(b)
def out(name,v):return save(name,(json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode())
def safe(name):
 p=PurePosixPath(name)
 need(not p.is_absolute() and '..' not in p.parts and str(p)==name and '\\' not in name,'unsafe member')
def check(b,p,name):
 q=pin(b);need(q['bytes']==p['bytes'] and q['sha256']==p['sha256'],'byte pin '+name)
 if 'git_blob' in p:need(q['git_blob']==p['git_blob'],'Git pin '+name)

need(META['run']['head_sha']==SOURCE and META['run']['status']=='completed' and META['run']['conclusion']=='success','run identity')
need(META['job']['id']==159818441547 and META['job']['status']=='completed' and META['job']['conclusion']=='success','job')
need([x['sha'] for x in META['publication']['parents']]==[SOURCE] and META['publication']['author']['name']=='github-actions[bot]','direct publication')
steps={x['number']:x for x in META['job']['steps']}
for n in [6,8,9,17,18,19,20,21,23,24,25,26,27,28,29]:need(steps[n]['conclusion']=='success','stage '+str(n))
zips={}
zip_records={}
for row in META['artifacts']:
 raw=(ROOT/(row['name']+'.zip')).read_bytes();check(raw,row,row['name'])
 with zipfile.ZipFile(io.BytesIO(raw)) as z:
  names=z.namelist();need(len(names)==len(set(x.casefold() for x in names)),'ZIP duplicate')
  files={}
  for x in z.infolist():
   safe(x.filename);need(not x.is_dir() and (x.external_attr>>16)&0o170000 in (0,stat.S_IFREG),'ZIP nonregular')
   need(0<=x.file_size<=128*1024*1024,'ZIP member bound');b=z.read(x)
   need(len(b)==x.file_size,'ZIP member size');files[x.filename]=b
  zips[row['name']]=files;zip_records[row['name']]={**row,'members':len(files),'member_pins':{k:pin(v) for k,v in files.items()}}
compact,full,evidence=(zips[x] for x in ('accepted','closure','evidence'))
expected_compact={'artifact-source.json','cache-files.json','cache-binding.json','cohorts.json','lake.tar.zst','resource-monitor.json','source_manifest.json','verification.json'}
need(set(compact)==expected_compact,'compact inventory')
raw={}
report_prefix='p196-algorithm/p196-algorithm/reports/research/W20Post23Integration/'
for p in META['published_files']:
 b=evidence[report_prefix+p['name']];need(len(b)==p['bytes'] and pin(b)['git_blob']==p['git_blob'],'published original '+p['name'])
 if p['name'] in compact:need(compact[p['name']]==b,'compact versus publication')
 raw[p['name']]=b;save('receipts/'+p['name'],b)
fullsource=json.loads(full['artifact-source.json'])
need(set(full)==set(fullsource['preserved_files'])|{'artifact-source.json','lake.tar.zst'},'full ZIP inventory')
for name,p in fullsource['preserved_files'].items():check(full[name],p,name)
need(fullsource['status']=='UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS' and fullsource['acceptance_inferred'] is False,'original partial label')
need(fullsource['source_commit']==SOURCE and fullsource['ledger_modified'] is False,'full provenance')
need(fullsource['environment']['CANONICAL_OUTCOME']==fullsource['environment']['CANONICAL_CONCLUSION']=='success','same passed canonical')
for name in ['verification.json','resource-monitor.json']:
 inside={'verification.json':'evidence/w20-downstream-verification.json','resource-monitor.json':'evidence/w20-resource-monitor.json'}[name]
 need(full[inside]==raw[name],'full and compact raw '+name)
cfgraw=full['evidence/INPUTS.json'];check(cfgraw,{**META['active_inputs'],'bytes':len(cfgraw)},'active INPUTS')
cfg=json.loads(cfgraw);need(cfg['ready'] is True,'active flag')
for name,b in full.items():
 if name.startswith('sources/') or name.startswith('evidence/'):
  save('closure/'+name,b)
  ev='_temp/'+name[len('evidence/'):] if name.startswith('evidence/') else None
  if ev in evidence:need(evidence[ev]==b,'duplicate raw evidence '+name)
verification=json.loads(raw['verification.json']);resource=json.loads(raw['resource-monitor.json']);binding=json.loads(raw['cache-binding.json']);prebuild=json.loads(raw['prebuild-verification.json'])
selected={x[5:-5].replace('/','.') for x in cfg['source_files']}
foundations=set(cfg['expected_existing112_sha256'])
need(len(selected)==31 and len(foundations)==112 and not selected&foundations,'source partition')
need(verification['source_commit']==SOURCE and verification['status']=='passed' and verification['errors']==[],'canonical status')
need(set(verification['requested_build_modules'])==selected and set(verification['requested_audit_projects'])==set(cfg['projects']),'canonical selected scope')
for phase in ['rules','build','kernel_replay','axioms']:
 need(verification['phases'][phase]['status']=='passed' and not verification['phases'][phase].get('errors',[]),'canonical phase')
replay=verification['phases']['kernel_replay'];need(replay['module_count']==replay['requested_replay_count']==31 and replay['accepted_unchanged_count']==replay['incomplete_count']==0,'first official31')
keys=replay['accepted_module_keys'];need(set(keys)==selected,'key scope')
allowed={'Classical.choice','Quot.sound','propext'};requested=[]
for name,project in cfg['projects'].items():
 audit=verification['endpoint_audits'][name]
 need(set(audit['requested'])==set(audit['observed_axioms'])==set(project['endpoints']),'endpoint scope')
 need(all(set(v)<=allowed for v in audit['observed_axioms'].values()),'forbidden axiom')
 requested+=audit['requested']
need(len(requested)==len(set(requested))==63,'63 unique endpoints')
need(prebuild['source_commit']==SOURCE and prebuild['status']=='CANONICAL_RETURNED_ZERO' and prebuild['canonical_started'] is True and prebuild['canonical_returncode']==0,'prebuild outcome')
need(prebuild['prebuild_target_count']==1 and prebuild['preserved_foundation_count']==112 and prebuild['preserved_unreplayed_count']==30,'30/1 partition')
need(prebuild['errors']==[] and prebuild['all_preserved_outputs_unchanged'] is True and prebuild['canonical_selected_outputs_unchanged'] is True,'preserved outputs')
need(len(prebuild['rows'])==1 and prebuild['rows'][0]['module']=='P196.W20ScalarT240.Terminal48B14SevenProfile' and prebuild['rows'][0]['status']=='built-unreplayed','sole source build')
need(resource['source_commit']==SOURCE and resource['status']=='passed' and resource['violations']==[],'resource')
need(resource['canonical_returncode']==resource['driver_returncode']==resource['actual_canonical_returncode']==0 and resource['canonical_was_started'] is True,'actual canonical exit')
need(resource['memory_limit_bytes']==6442450944 and resource['invocation_limit_seconds']==resource['module_limit_seconds']==1200,'resource limits')
need(resource['driver_receipt_sha256']==pin(raw['prebuild-verification.json'])['sha256'],'prebuild resource binding')
need(binding['resource_receipt_sha256']==pin(raw['resource-monitor.json'])['sha256'],'resource raw binding')
need(binding['prebuild_receipt_sha256']==pin(raw['prebuild-verification.json'])['sha256'],'prebuild raw binding')
for row in prebuild['rows']+[{'capture':prebuild['canonical_capture']}]:
 capture=row['capture'];need(capture['full_capture'] is True and capture['returncode']==0,'full successful capture')
 for stream in ['stdout','stderr']:
  p=capture[stream];b=full['evidence/w20-prebuild-logs/'+PurePosixPath(p['path']).name];check(b,p,'full '+stream)
for module,fingerprint in cfg['preservation_import_closure_sha256'].items():
 path='lean/'+module.replace('.','/')+'.lean';b=full['sources/'+path]
 need(pin(b)['sha256']==fingerprint==verification['source_modules_sha256'][module],'source hash '+module)
need(len(cfg['preservation_import_closure_sha256'])==143,'full143 source count')
toolchain=verification['toolchain']
def scan(kind,expected_modules):
 pack=zips[kind];manifest=json.loads(pack['cache-files.json']);src=json.loads(pack['artifact-source.json'])
 data=pack['lake.tar.zst'];need(len(data)==src['archive_bytes'] and hashlib.sha256(data).hexdigest()==src['archive_sha256'],'inner archive bytes')
 need(set(manifest['modules'])==expected_modules and manifest['ledger']==LEDGER,'archive module coverage')
 expected={LEDGER}
 for module in expected_modules:
  stem=module.replace('.','/')
  names={'.lake/build/lib/lean/'+stem+x for x in ['.olean','.olean.hash','.ilean','.ilean.hash','.trace']}|{'.lake/build/ir/'+stem+x for x in ['.c','.c.hash']}
  need(manifest['modules'][module]==sorted(names),'seven outputs');expected|=names
 need(set(manifest['files'])==expected and len(expected)==7*len(expected_modules)+1,'archive inventory')
 seen=set();objects={};states={};traces={};ledger=None;expanded=0
 with zstandard.ZstdDecompressor().stream_reader(io.BytesIO(data)) as reader:
  with tarfile.open(fileobj=reader,mode='r|') as tar:
   for entry in tar:
    safe(entry.name);need(entry.isfile() and entry.name in expected and entry.name not in seen,'tar member')
    need(0<=entry.size<=64*1024*1024,'tar bound');b=tar.extractfile(entry).read();check(b,manifest['files'][entry.name],entry.name)
    need(entry.mode==manifest['files'][entry.name]['source_mode'],'tar mode');seen.add(entry.name);expanded+=len(b)
    if entry.name==LEDGER:ledger=b
    if entry.name.startswith(PREFIX):
     for suffix in ['.olean','.ilean','.trace']:
      if entry.name.endswith(suffix):
       module=entry.name[len(PREFIX):-len(suffix)].replace('/','.')
       obj=objects.setdefault(module,{});obj[suffix]={'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
       if suffix=='.olean':states[module]=hashlib.sha256(toolchain.strip().encode()+b)
       if suffix=='.trace':traces[module]=b
  need(not reader.read().strip(b'\0'),'trailing tar data')
 need(seen==expected and ledger is not None,'complete tar inventory')
 for module,obj in objects.items():
  states[module].update(traces[module]);obj['actual_object_key']=states[module].hexdigest()
  obj['source_sha256']=cfg['preservation_import_closure_sha256'][module]
  obj['olean_sha256']=obj['.olean']['sha256'];obj['trace_sha256']=obj['.trace']['sha256']
 return {'files':manifest['files'],'objects':objects,'ledger':ledger,'expanded_bytes':expanded,'archive':pin(data)}
small=scan('accepted',selected);large=scan('closure',selected|foundations)
need(small['ledger']==large['ledger'] and all({k:large['files'][n][k] for k in p}==p and set(large['files'][n])-set(p)=={'resolved_source'} and large['files'][n]['resolved_source']=='/home/runner/work/p196-algorithm/p196-algorithm/lean/'+n for n,p in small['files'].items()),'compact byte-identical subset; full manifest also preserves runner paths')
ledger=json.loads(large['ledger']);before_raw=full['evidence/w20-foundation31-prebuild-ledger.json'];before=json.loads(before_raw)
need(len(before)==6560 and len(ledger)==6591 and set(ledger)-set(before)==selected and all(ledger[n]==v for n,v in before.items()),'exact original ledger extension')
source=json.loads(raw['artifact-source.json']);objects=large['objects'];peers=binding['receipt_authenticated_unselected_keys']
need(len(objects)==143 and len(peers)==7,'objects and peers')
need({m for m in objects if ledger.get(m)!=objects[m]['actual_object_key']}==set(peers),'documented seven absences only')
for m in peers:need(m not in ledger and peers[m]['accepted_key']==objects[m]['actual_object_key'],'genuine absent peer')
for m in selected:
 need(keys[m]==ledger[m]==objects[m]['actual_object_key']==source['objects'][m]['accepted_key'],'selected real key')
 need(objects[m]['olean_sha256']==source['objects'][m]['olean_sha256'] and objects[m]['trace_sha256']==source['objects'][m]['trace_sha256'],'selected object bytes')
for m,obj in binding['authenticated_foundation_objects'].items():
 need(m in foundations and all(obj[k]==objects[m][k] for k in ['actual_object_key','olean_sha256','trace_sha256','source_sha256']),'foundation identity')
 need(not any(x.get('module')==m for x in resource['invocations']),'foundation invocation')
for m,obj in cfg['partial_retry']['objects'].items():
 need(all(obj[k]==objects[m][k] for k in ['actual_object_key','olean_sha256','trace_sha256','source_sha256']),'original thirty identity')
 need(not any(x.get('module')==m and x['kind']=='compile' for x in resource['invocations']),'reused recompile')
costs={**binding['unchanged_foundation_object_resources'],**binding['current_object_resource_costs']}
need(set(costs)==set(objects),'143 costs')
for m,row in costs.items():
 need(row['actual_object_key']==objects[m]['actual_object_key'],'cost key')
 total=row['known_same_object_compile_replay_seconds'];need(type(total) in (int,float) and math.isfinite(total) and 0<=total<=1200,'cost limit')
 if m in selected:
  need(row['recognized_prior_compile_seconds']+row['recognized_current_compile_replay_seconds']==total,'prior plus current cost')
  need(row['recognized_current_compile_replay_seconds']==resource['module_totals_seconds'][m],'current resource cost')
 else:need(row['recognized_current_compile_replay_seconds']==resource['module_totals_seconds'].get(m,0)==0,'zero foundation cost')
need(len(binding['accepted_prior_module_keys'])==75 and all(ledger[m]==k for m,k in binding['accepted_prior_module_keys'].items()),'prior75 keys')
save('actual-ledger.json',large['ledger'])
out('OBJECT_INVENTORY.json',objects);out('OBJECT_RESOURCES.json',costs);out('ZIP_INVENTORIES.json',zip_records)
out('INNER_MANIFESTS.json',{'accepted':small['files'],'closure':large['files']})
summary={'schema':'p196-actual-accepted31-authentication-v1','status':'PASS_AUTHENTICATED_CANONICAL_ARTIFACTS_OBJECTS_AND_LEDGER','source_commit':SOURCE,'receipt_commit':META['publication']['sha'],'receipt_tree':META['publication']['tree']['sha'],'run_id':51699871899,'job_id':159818441547,'run_attempt':1,'whole_workflow_conclusion':'success','selected31_keys':keys,'selected_modules':31,'projects':21,'endpoints':63,'first_official_replays':31,'previously_accepted_selected_reuses':0,'new_compiled_modules':[prebuild['rows'][0]['module']],'retained_unreplayed_objects':30,'unchanged_foundation_objects':112,'full_objects':143,'full_output_files':1001,'full_tar_members':len(large['files']),'compact_tar_members':len(small['files']),'ledger_entries_before':6560,'ledger_entries_after':6591,'ledger':pin(large['ledger']),'documented_peer_absences':sorted(peers),'original_closure_label':fullsource['status'],'current_cost_max_seconds':max(resource['module_totals_seconds'].values()),'known_same_object_cost_max_seconds':max(x['known_same_object_compile_replay_seconds'] for x in costs.values()),'violations':resource['violations'],'canonical_raw_pin':pin(raw['verification.json']),'resource_raw_pin':pin(raw['resource-monitor.json']),'binding_raw_pin':pin(raw['cache-binding.json']),'prebuild_raw_pin':pin(raw['prebuild-verification.json']),'published_raw_pins':{k:pin(v) for k,v in raw.items()},'archives':{'accepted':small['archive'],'closure':large['archive']},'actual_replay_keys_recomputed_from_original_bytes':True,'all_original_saved_entries_preserved':True,'original_archive_modified':False,'cache_installed':False,'live_ledger_modified':False,'compiler_or_checker_executed_by_intake':False}
out('AUTHENTICATION.json',summary)
print(json.dumps(summary,indent=2))
