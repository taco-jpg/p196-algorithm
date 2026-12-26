"""Explicit historical/current path bindings; native entry requires a separate genuine grant."""
import hashlib,json,os,stat,time
from pathlib import Path,PurePosixPath
from datetime import datetime,timezone
from validate_current_execution import need,parse,same,exact_pin,validate_authority_records,validate_grant_header
from current_materialization_contract import validate_recorded_materialization,MAP_PIN,RECEIPT_PIN,SNAPSHOT_PIN,INPUT_ROOT
RUNTIME_ROOT='/workspace/scratch/efe76f9f3d86/manager181/local_runtime_recovery_0412/owned_instance_v2'
def pin(path):
 b=Path(path).read_bytes();return {'path':str(path),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def exact_file(spec):
 need(exact_pin({k:spec[k] for k in ['path','bytes','sha256']}),'EXACT_FILE_DESCRIPTOR')
 p=Path(spec['path']);s=p.lstat();need(stat.S_ISREG(s.st_mode),'CURRENT_REGULAR_FILE_REQUIRED')
 before=(s.st_dev,s.st_ino,s.st_size,s.st_mode,s.st_mtime_ns,s.st_ctime_ns)
 need(s.st_size==spec['bytes'],'CURRENT_FILE_LENGTH')
 h=hashlib.sha256()
 with p.open('rb') as stream:
  for b in iter(lambda:stream.read(1048576),b''):h.update(b)
 a=p.lstat();need(before==(a.st_dev,a.st_ino,a.st_size,a.st_mode,a.st_mtime_ns,a.st_ctime_ns),'CURRENT_FILE_CHANGED_DURING_HASH')
 need(h.hexdigest()==spec['sha256'],'CURRENT_FILE_HASH')
 if 'mode' in spec:need(type(spec['mode']) is int and stat.S_IMODE(s.st_mode)==spec['mode'],'CURRENT_ORIGINAL_MODE')
 return {'path':str(p),'bytes':s.st_size,'sha256':h.hexdigest(),
         'fingerprint':[s.st_dev,s.st_ino,s.st_size,stat.S_IMODE(s.st_mode),s.st_mtime_ns,s.st_ctime_ns,str(p.resolve())],
         'digest_evidence':'freshly_hashed'}
def record(spec):
 need(type(spec['bytes']) is int and 0<spec['bytes']<=16*1024*1024,'BOUNDED_METADATA_RECORD')
 exact_file(spec);b=Path(spec['path']).read_bytes()
 need(len(b)==spec['bytes'] and hashlib.sha256(b).hexdigest()==spec['sha256'],'COMPLETE_METADATA_BODY_PIN')
 return parse(b.decode('utf-8'))
def actual_context():
 return {'boot_id':Path('/proc/sys/kernel/random/boot_id').read_text().strip(),
  'pid_namespace':os.readlink('/proc/self/ns/pid'),'mount_namespace':os.readlink('/proc/self/ns/mnt'),
  'uid':os.getuid(),'gid':os.getgid(),'nodename':os.uname().nodename}
def compile_aliases(rows):
 result={}
 for r in rows:
  need(set(r)=={'original_path','current_path','bytes','sha256','mode'},'EXACT_PATH_BINDING_FIELDS')
  for key in ['original_path','current_path']:
   p=r[key];need(isinstance(p,str) and p.startswith('/') and str(PurePosixPath(p))==p and '..' not in PurePosixPath(p).parts and '\\' not in p,'SAFE_ABSOLUTE_BINDING_PATH')
  need(r['original_path'] not in result and type(r['mode']) is int and r['mode'] in [0o444,0o644],
       'UNIQUE_ORIGINAL_PATH_WITH_EXACT_MODE')
  need(exact_pin({'path':r['current_path'],'bytes':r['bytes'],'sha256':r['sha256']}),'COMPLETE_PATH_IDENTITY')
  result[r['original_path']]=r
 return result
def resolve(ctx,path,spec,packet):
 p=str(path)
 if ctx is None:return Path(p)
 if p in ctx['aliases']:
  r=ctx['aliases'][p]
  if spec is not None:need(all(same(spec[k],r[k]) for k in ['bytes','sha256']),'HISTORICAL_PATH_SPEC_IDENTITY')
  return Path(r['current_path'])
 q=Path(p)
 need(q.is_absolute(),'CURRENT_PATH_ABSOLUTE')
 allowed=[Path(packet),Path(RUNTIME_ROOT)]
 need(any(q.is_relative_to(root) for root in allowed) or p in ctx['direct_paths'],'UNBOUND_HISTORICAL_OR_EXTERNAL_PATH:'+p)
 return q
def mode_for(ctx,path,spec):
 if ctx is not None and str(path) in ctx['aliases']:return ctx['aliases'][str(path)]['mode']
 return spec.get('mode')
def metadata_inputs(packet,manifest):
 p=Path(packet);declaration=manifest['recorded_original181_materialization']
 constants={'mapping':('CURRENT_INPUT_PATH_MAP.json',MAP_PIN),'receipt':('ACTUAL_MATERIALIZATION_RECEIPT.json',RECEIPT_PIN),
            'before_snapshot':('ORIGINAL_BEFORE_SNAPSHOT.json',SNAPSHOT_PIN)}
 need(set(declaration)=={'schema',*constants} and declaration['schema']=='manager231-r88-recorded181-custody-contract-v1',
      'EXACT_RECORDED_MATERIALIZATION_DECLARATION')
 values={};pins=[]
 for key,(name,identity) in constants.items():
  spec={'path':str(p/'metadata'/name),**identity};need(same(spec,declaration[key]),'FIXED_RECORDED_INPUT_PIN:'+key)
  values[key]=record(spec);pins.append(spec)
 for key,spec in manifest['current_metadata_admission']['metadata'].items():values[key]=record(spec);pins.append(spec)
 result=validate_recorded_materialization(values['mapping'],values['receipt'],values['before_snapshot'],values['closure'],manifest)
 return values,result,pins
def prepare_location_context(packet,manifest,location_pin,observe_context=True):
 need(location_pin is not None,'GENUINE_CURRENT_LOCATION_CONTRACT_PENDING')
 location=record(location_pin)
 need(set(location)=={'schema','source_selection_event','recorded_input_map_sha256','recorded_runtime_receipt_sha256',
      'current_inputs_root','current_runtime_root','historical_record_map','restored_failed_snapshots','native_execution_authorized'} and
      location['schema']=='manager257-r88-two-snapshot-current-location-contract-v1' and
      location['source_selection_event']==8636 and location['native_execution_authorized'] is False,
      'EXACT_CURRENT_LOCATION_CONTRACT_NO_GRANT')
 need(location['recorded_input_map_sha256']==MAP_PIN['sha256'] and
      location['recorded_runtime_receipt_sha256']=='27ec9a763de937c2761c48c7b20b14f328397fbffd11ea173d88bfe0e576e6fe' and
      location['current_inputs_root']==INPUT_ROOT and location['current_runtime_root']==RUNTIME_ROOT,
      'EXACT_RECORDED_LOCATIONS_REQUIRE_FRESH_RECHECK')
 values,result,pins=metadata_inputs(packet,manifest);aliases=list(result['path_bindings'])
 snapshots={}
 for row in values['before_snapshot']['inputs']:snapshots.setdefault(row['path'],[]).append(row)
 def original_mode(spec):
  modes={row['fingerprint'][3] for row in snapshots.get(spec['path'],[]) if same({k:row[k] for k in ['bytes','sha256']},{k:spec[k] for k in ['bytes','sha256']})}
  need(len(modes)==1,'COMPLETE_ORIGINAL_RECORD_MODE:'+spec['path']);return next(iter(modes))
 for old,current in [(manifest['runtime_provider'],manifest['current_metadata_admission']['metadata']['runtime']),
  (manifest['accepted_input_manifest'],manifest['current_metadata_admission']['metadata']['closure']),
  (values['closure']['compatibility']['original007_vs90_source_object_trace_comparison'],manifest['current_metadata_admission']['metadata']['comparison'])]:
  need(same({k:old[k] for k in ['bytes','sha256']},{k:current[k] for k in ['bytes','sha256']}),'ORIGINAL_METADATA_ALIAS_HASH')
  aliases.append({'original_path':old['path'],'current_path':current['path'],
                  'bytes':old['bytes'],'sha256':old['sha256'],'mode':original_mode(old)})
 donor_pin=location['historical_record_map'];need(exact_pin(donor_pin),'ORIGINAL_TEXT_RECORD_MAP_PENDING')
 donor=record(donor_pin)
 need(set(donor)=={'schema','status','original_before_snapshot_sha256','files','original_payloads_rebuilt','native_calls'} and
      donor['schema']=='manager231-r88-original-text-record-location-map-v1' and
      donor['status']=='EXACT_LITERAL_ORIGINAL_RECORDS_AT_EXPLICIT_CURRENT_PATHS' and
      donor['original_before_snapshot_sha256']==SNAPSHOT_PIN['sha256'] and
      donor['original_payloads_rebuilt'] is False and donor['native_calls']==0,
      'ORIGINAL_RECORD_CUSTODY_NO_RECREATION')
 for row in donor['files']:
  need(set(row)=={'original','current','original_mode'},'EXACT_RECORD_DONOR_FIELDS')
  old,current=row['original'],row['current']
  need(exact_pin(old) and exact_pin(current) and same({k:old[k] for k in ['bytes','sha256']},{k:current[k] for k in ['bytes','sha256']}),
       'ORIGINAL_RECORD_BYTES_UNCHANGED')
  need(not old['path'].endswith(('.olean','.trace')) and not current['path'].endswith(('.olean','.trace')),
       'RECORD_MAP_CANNOT_ADD_OBJECT_OR_TRACE_INPUTS')
  need(type(row['original_mode']) is int and row['original_mode']==original_mode(old),'ORIGINAL_RECORD_MODE_UNCHANGED')
  aliases.append({'original_path':old['path'],'current_path':current['path'],
                  'bytes':old['bytes'],'sha256':old['sha256'],'mode':row['original_mode']})
 snapshot_aliases,snapshot_provenance,snapshot_pins=_failed_snapshot_current_aliases(packet,location['restored_failed_snapshots'],snapshots)
 aliases += snapshot_aliases
 index=compile_aliases(aliases);pins += [location_pin,donor_pin]+snapshot_pins
 return {'kind':'DATA_ONLY_HOST_ADMISSION','aliases':index,'path_bindings':sorted(aliases,key=lambda x:x['original_path']),
  'pins':pins,'direct_paths':{s['path'] for s in pins},'location_contract':location_pin,
  'actual_local_context':actual_context() if observe_context else None,'values':values,'recorded_materialization':result,
  'runtime_root':RUNTIME_ROOT,'source_selection_event':8636,'native_calls':0,
  'restored_failed_snapshot_routes':snapshot_provenance}
# The original 178-object closure plus the already accepted Transport object is
# the complete known roster immediately before the failed consumer compile.
# These are historical raw-record identities, not current-path observations.
_FAILED_ATTEMPT='/workspace/scratch/075963184f49/manager88_actual_first_hit_marker/local_verification_2_2/attempts/marker22_20261225T011910Z'
_FAILED_CWD=_FAILED_ATTEMPT+'/work'
_FAILED_MODULE='P196.Direct196Nongrowth.ActualFirstHitMarkerNeighbours'
_FAILED_RELATIVE_OBJECT='P196/Direct196Nongrowth/ActualFirstHitMarkerNeighbours.olean'
_FAILED_RECEIPT={'path':_FAILED_ATTEMPT+'/evidence/04-consumer-compile.json','bytes':3216,
 'sha256':'b1d09354d249549524d4bd66d92aab5d5464e1dc20f5f98864099c2f5360c581'}
_FAILED_BEFORE={'path':_FAILED_ATTEMPT+'/evidence/04-consumer-compile-before.json','bytes':1627069,
 'sha256':'95007b9eab84b8962bf26c70ca0b63c8511c27e237e7530af1e26007b7930259'}
_FAILED_AFTER={'path':_FAILED_ATTEMPT+'/evidence/04-consumer-compile-after.json','bytes':1627069,
 'sha256':'e3a4f66bc443764dd9c08d94d23d1e267a8497904b291ef29e485589e9a1aeb2'}
_FAILED_CLOSURE={'bytes':718136,'sha256':'0612308b2948dbf4ae7b20b8c081098c4dd3264a8d61e8513715192b24a81ab3'}
_FAILED_TRANSPORT={'bytes':193672,'sha256':'e8657286bde31efa928f9f826fc4e17eb12a73b55366d393ebff574e9c11c35e'}
_FAILED_EXPECTED_ROSTER_SHA256='edabe75fbbf9284eef1d644c56bacf15bc4cd09afdcaf2077d8960d37dfd7c2f'
_FAILED_ARGV=['/workspace/scratch/075963184f49/manager88_k1_loaded11_gate/runtime/toolchain/bin/lean',
 '-j1','-s65536','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true','-o',
 _FAILED_RELATIVE_OBJECT,_FAILED_MODULE.replace('.','/')+'.lean']
# These exact two metadata bodies were recovered from the original capture.
# Their historical modes are not present in the pinned B3 mode snapshot.
# The mode below describes only the fresh owned read-only copies.
_FAILED_RECOVERY_PIN={'bytes':17601,'sha256':'5b5d50772483bd6acf46049c119ac901845be6570114b006fd3d406e34cf1ac8'}
def _failed_snapshot_current_aliases(packet,routing_pin,original_mode_rows):
 need(exact_pin(routing_pin),'EXACT_TWO_SNAPSHOT_ROUTE_PIN')
 route=record(routing_pin)
 need(isinstance(route,dict) and set(route)=={'schema','original_archive_custody','files','historical_modes_established','native_calls'} and
      route['schema']=='manager257-r88-exact-two-restored-snapshot-copies-v1' and
      route['historical_modes_established'] is False and type(route['native_calls']) is int and route['native_calls']==0,
      'EXACT_TWO_SNAPSHOT_ROUTE_NO_HISTORICAL_MODE_CLAIM')
 custody=route['original_archive_custody']
 need(exact_pin(custody) and custody['path']==str(Path(packet)/'evidence'/'ORIGINAL_FAILED_SNAPSHOT_RECOVERY.json') and
      same({k:custody[k] for k in ['bytes','sha256']},_FAILED_RECOVERY_PIN),'EXACT_ORIGINAL_SNAPSHOT_RECOVERY_CUSTODY')
 recovered=record(custody)
 need(recovered['status']=='EXACT_ORIGINAL_RECEIPT_BEFORE_AFTER_RECOVERED_NO_NATIVE' and
      recovered['snapshots_reserialized'] is False and recovered['native_calls']==0,
      'ACTUAL_ARCHIVE_RECOVERY_WITH_UNCHANGED_LITERAL_BYTES')
 need(isinstance(route['files'],list) and len(route['files'])==2,'EXACT_TWO_RESTORED_FAILURE_SNAPSHOTS')
 aliases=[];provenance=[];pins=[routing_pin,custody]
 for row,expected in zip(route['files'],[_FAILED_BEFORE,_FAILED_AFTER]):
  need(isinstance(row,dict) and set(row)=={'original','current','historical_mode','current_mode'} and
       same(row['original'],expected),'ONLY_FIXED_BEFORE_AND_AFTER_METADATA_RECORDS')
  need(row['historical_mode'] is None and type(row['current_mode']) is int and row['current_mode']==0o444,
       'HISTORICAL_MODE_UNKNOWN_CURRENT_COPY_READ_ONLY')
  need(not any(same({k:r[k] for k in ['bytes','sha256']},{k:expected[k] for k in ['bytes','sha256']})
               for r in original_mode_rows.get(expected['path'],[])),
       'HISTORICAL_MODE_ABSENT_FROM_PINNED_ORIGINAL_SNAPSHOT')
  current={'path':str(Path(packet)/'evidence'/'original_failed_snapshots'/PurePosixPath(expected['path']).name),
           'bytes':expected['bytes'],'sha256':expected['sha256']}
  need(exact_pin(row['current']) and same(row['current'],current),'EXACT_OWNED_SNAPSHOT_COPY_PATH_AND_IDENTITY')
  observation=exact_file({**current,'mode':0o444})
  aliases.append({'original_path':expected['path'],'current_path':current['path'],
                  'bytes':expected['bytes'],'sha256':expected['sha256'],'mode':0o444})
  provenance.append({'original':expected,'historical_mode':None,'historical_mode_established':False,
                     'original_archive_custody':custody,'current_copy':observation,'current_mode':0o444,
                     'mode_basis':'OBSERVED_CURRENT_OWNED_READ_ONLY_COPY_ONLY'})
  pins.append(current)
 return aliases,provenance,pins
def _failed_record(ctx,spec,packet,pins):
 need(exact_pin(spec) and spec['bytes']<=16*1024*1024,'COMPLETE_BOUNDED_ORIGINAL_FAILURE_RECORD_PIN')
 pins.one(spec,fresh=True)
 raw=resolve(ctx,spec['path'],spec,packet).read_bytes()
 need(len(raw)==spec['bytes'] and hashlib.sha256(raw).hexdigest()==spec['sha256'],
      'COMPLETE_ORIGINAL_FAILURE_RECORD_BYTES')
 return parse(raw.decode('utf-8'))
def _failed_time(value):
 need(isinstance(value,str),'ORIGINAL_FAILURE_UTC_TIMESTAMP_STRING')
 try:stamp=datetime.fromisoformat(value)
 except (TypeError,ValueError) as exc:raise RuntimeError('ORIGINAL_FAILURE_UTC_TIMESTAMP') from exc
 need(stamp.tzinfo is not None and stamp.utcoffset()==timezone.utc.utcoffset(stamp) and
      stamp.isoformat(timespec='microseconds')==value,'ORIGINAL_FAILURE_EXACT_UTC_TIMESTAMP')
 return stamp
def _failed_receipt_fields(failed,module):
 need(isinstance(failed,dict) and module==_FAILED_MODULE and failed.get('module')==module and
      failed.get('cwd')==_FAILED_CWD and failed.get('stage')=='04-consumer-compile' and
      failed.get('kind')=='compile' and same(failed.get('argv'),_FAILED_ARGV),
      'ORIGINAL_FAILED_STAGE_CWD_MODULE_AND_TARGET_JOIN')
 need(type(failed.get('exit_code')) is int and failed['exit_code']==1 and not failed.get('emitted_object') and
      'emitted_object' not in failed and failed.get('status')=='FAILED_OR_INCOMPLETE' and
      failed.get('timed_out') is False,'ORIGINAL_FAILED_STAGE_WITH_NO_EMITTED_OBJECT')
 need(same(failed.get('before_input_binding'),_FAILED_BEFORE) and
      same(failed.get('after_input_binding'),_FAILED_AFTER),'ORIGINAL_FAILED_STAGE_OWN_BEFORE_AND_AFTER_PINS')
def _failed_expected_roster(ctx,packet,pins):
 specs=[s for s in ctx['pins'] if isinstance(s,dict) and
        same({k:s.get(k) for k in ['bytes','sha256']},_FAILED_CLOSURE)]
 need(len(specs)==1,'UNIQUE_PINNED_ORIGINAL178_CLOSURE_REQUIRED')
 closure=_failed_record(ctx,specs[0],packet,pins)
 need(isinstance(closure,dict) and type(closure.get('module_count')) is int and closure['module_count']==178 and
      isinstance(closure.get('modules'),list) and len(closure['modules'])==178,
      'EXACT_ORIGINAL178_CLOSURE_COUNT')
 expected={}
 for row in closure['modules']:
  need(isinstance(row,dict) and isinstance(row.get('module'),str) and row['module'],
       'ORIGINAL178_MODULE_IDENTITY')
  name=row['module'].replace('.','/')+'.olean';rel=PurePosixPath(name);obj=row.get('object')
  need(not rel.is_absolute() and '..' not in rel.parts and str(rel)==name and '\\' not in name and
       name not in expected and name!=_FAILED_RELATIVE_OBJECT and isinstance(obj,dict),
       'UNIQUE_SAFE_ORIGINAL178_OBJECT')
  spec={'path':_FAILED_CWD+'/'+name,'bytes':obj.get('bytes'),'sha256':obj.get('sha256')}
  need(exact_pin(spec),'COMPLETE_ORIGINAL178_OBJECT_IDENTITY');expected[name]=spec
 transport='P196/Direct196Nongrowth/ActualFirstHitMarkerTransport.olean'
 need(transport not in expected,'TRANSPORT_IS_SEPARATE_ACCEPTED_PREFIX_OBJECT')
 expected[transport]={'path':_FAILED_CWD+'/'+transport,**_FAILED_TRANSPORT}
 raw=(json.dumps(expected,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode('utf-8')
 need(len(expected)==179 and hashlib.sha256(raw).hexdigest()==_FAILED_EXPECTED_ROSTER_SHA256,
      'EXACT_NONEMPTY_ORIGINAL179_EXPECTED_ROSTER')
 return expected,specs[0]
def _failed_snapshot_content(failed,before,after,expected):
 for label,snapshot in [('before',before),('after',after)]:
  need(isinstance(snapshot,dict) and
       set(snapshot)=={'captured_at','inputs','runtime_links','project_objects'},
       'COMPLETE_ORIGINAL_FAILURE_SNAPSHOT_SHAPE:'+label)
  objects=snapshot['project_objects']
  need(isinstance(objects,dict) and len(objects)==179 and set(objects)==set(expected) and
       _FAILED_RELATIVE_OBJECT not in objects,'COMPLETE_ORIGINAL179_OBJECT_ROSTER:'+label)
  need(isinstance(snapshot['inputs'],list) and len(snapshot['inputs'])==2383 and
       isinstance(snapshot['runtime_links'],list) and len(snapshot['runtime_links'])==12,
       'COMPLETE_ORIGINAL_FAILURE_INPUT_AND_LINK_COUNTS:'+label)
  for name,obj in objects.items():
   rel=PurePosixPath(name)
   need(not rel.is_absolute() and '..' not in rel.parts and str(rel)==name and '\\' not in name and
        name.endswith('.olean'),'SAFE_ORIGINAL_OBJECT_INVENTORY_PATH')
   need(isinstance(obj,dict) and all(k in obj for k in ['path','bytes','sha256']) and
        exact_pin({k:obj[k] for k in ['path','bytes','sha256']}) and
        same({k:obj[k] for k in ['path','bytes','sha256']},expected[name]),
        'COMPLETE_ORIGINAL_OBJECT_INVENTORY_IDENTITY:'+name)
  for row in snapshot['inputs']:
   need(isinstance(row,dict) and all(k in row for k in ['path','bytes','sha256']) and
        isinstance(row['path'],str) and row['path'].startswith('/') and
        type(row['bytes']) is int and row['bytes']>=0 and isinstance(row['sha256'],str) and
        len(row['sha256'])==64 and all(c in '0123456789abcdef' for c in row['sha256']),
        'COMPLETE_ORIGINAL_FAILURE_INPUT_ROW:'+label)
  for row in snapshot['runtime_links']:
   need(isinstance(row,dict) and set(row)=={'path','target','resolved'} and
        all(isinstance(row[k],str) and row[k] for k in row) and
        row['path'].startswith('/') and row['resolved'].startswith('/'),
        'COMPLETE_ORIGINAL_FAILURE_RUNTIME_LINK_ROW:'+label)
 for key in ['inputs','runtime_links','project_objects']:
  need(same(before[key],after[key]),'ORIGINAL_BEFORE_AFTER_COMPLETE_COLLECTION_UNCHANGED:'+key)
 times=[_failed_time(before['captured_at']),_failed_time(failed['started_at_utc']),
        _failed_time(failed['native_started_at_utc']),_failed_time(failed['finished_at_utc']),
        _failed_time(after['captured_at'])]
 need(times[0]<times[1]<=times[2]<times[3]<times[4],'ORIGINAL_BEFORE_START_NATIVE_FINISH_AFTER_CHRONOLOGY')
 return {'before_captured_at':before['captured_at'],'stage_started_at':failed['started_at_utc'],
         'native_started_at':failed['native_started_at_utc'],'stage_finished_at':failed['finished_at_utc'],
         'after_captured_at':after['captured_at']}
def validate_failed_snapshot(ctx,failure_pin,failed,module,packet,pins):
 need(ctx is not None,'CURRENT_LOCATION_BINDING_REQUIRED_FOR_HISTORICAL_ABSENCE')
 need(exact_pin(failure_pin) and same(failure_pin,_FAILED_RECEIPT),'EXACT_ORIGINAL_FAILED_RECEIPT_DESCRIPTOR')
 original=_failed_record(ctx,failure_pin,packet,pins)
 need(same(original,failed),'ORIGINAL_FAILED_RECEIPT_ARGUMENT_EQUALS_PINNED_BYTES')
 _failed_receipt_fields(original,module)
 expected,closure_pin=_failed_expected_roster(ctx,packet,pins)
 before=_failed_record(ctx,_FAILED_BEFORE,packet,pins)
 after=_failed_record(ctx,_FAILED_AFTER,packet,pins)
 chronology=_failed_snapshot_content(original,before,after,expected)
 item={'schema':'manager231-r88-original-failed-object-snapshot-observation-v2',
       'original_failed_receipt':failure_pin,'original_before_snapshot':_FAILED_BEFORE,
       'original_after_snapshot':_FAILED_AFTER,'original178_closure':closure_pin,
       'original_failed_stage':original['stage'],'original_failed_cwd':_FAILED_CWD,
       'original_failed_module':_FAILED_MODULE,'original_failed_relative_object':_FAILED_RELATIVE_OBJECT,
       'expected_project_object_count':179,'expected_project_objects_sha256':_FAILED_EXPECTED_ROSTER_SHA256,
       'original_input_count':2383,'original_runtime_link_count':12,'original_chronology':chronology,
       'before_and_after_complete_rosters_equal':True,'missing_from_original_complete_snapshot':True,
       'current_old_path_absence_used_as_evidence':False}
 if ctx['kind']=='GENUINE_CURRENT_EXECUTION':
  need(any(same(item,x) for x in ctx['expected_failed_object_absence']),
       'CURRENT_GRANT_HOST_BINDS_THIS_ORIGINAL_FAILURE_SNAPSHOT')
 if not any(same(item,x) for x in ctx.setdefault('observed_failed_object_absence',[])):
  ctx['observed_failed_object_absence'].append(item)
 return [_FAILED_BEFORE,_FAILED_AFTER]
def check_record_files(pins):
 for spec in pins:exact_file(spec)
def load_bound_authority(packet,manifest,grant_path,grant_sha,manifest_sha,label):
 need(isinstance(grant_path,str) and isinstance(grant_sha,str),'GENUINE_CURRENT_GRANT_ARGUMENTS_REQUIRED')
 g=Path(grant_path);need(g.is_absolute() and g.is_file(),'GENUINE_CURRENT_GRANT_FILE_REQUIRED')
 grant_pin={'path':str(g),'bytes':g.stat().st_size,'sha256':grant_sha};wrapper=record(grant_pin)
 expected={'manifest_sha256':manifest_sha,'controller_sha256':manifest['controls']['gate.py']['sha256'],
           'controls':manifest['controls'],'attempt_label':label}
 binding=validate_grant_header(wrapper,expected,time.time())
 check_record_files(list(manifest['controls'].values()))
 roles=['independent_control_review','fresh_claim_snapshot','current_host_admission','runtime_admission',
        'operational_predecessor','fresh_census','coordination']
 records={role:record(binding[role]) for role in roles}
 claim_pin=records['fresh_claim_snapshot']['original_provider_record'];need(exact_pin(claim_pin),'ORIGINAL_CLAIM_PROVIDER_PIN')
 records['claim_provider']=record(claim_pin)
 host=records['current_host_admission']
 need(same(host['runtime_admission'],binding['runtime_admission']),'GRANT_AND_HOST_SAME_RUNTIME_RECEIPT')
 ctx=prepare_location_context(packet,manifest,host['location_contract'])
 expected.update({'current_runtime_root':RUNTIME_ROOT,'accepted_input_identities':ctx['recorded_materialization']['accepted_input_identities'],
  'runtime_rows':ctx['values']['runtime']['runtime_files'],'current_path_bindings':ctx['path_bindings'],
  'required_original_absence_evidence':host['original_failed_object_absence']})
 need(len(host['original_failed_object_absence'])==1 and host['current_payloads_rehashed'] is True and
      host['runtime_payloads_rehashed'] is True and host['original_materialization_map_sha256']==MAP_PIN['sha256'],
      'ACTUAL_CURRENT_RECHECK_AND_ORIGINAL_FAILURE_BOUNDARY')
 validation=validate_authority_records(wrapper,records,expected,time.time(),ctx['actual_local_context'])
 ctx.update({'kind':'GENUINE_CURRENT_EXECUTION','validation':validation,
  'expected_failed_object_absence':host['original_failed_object_absence'],'observed_failed_object_absence':[],
  'grant_pin':grant_pin,'actual_grant_event':wrapper['actual_event']})
 ctx['pins'] += [grant_pin,claim_pin]+[binding[k] for k in roles]
 ctx['direct_paths'].update(s['path'] for s in ctx['pins'])
 out=dict(binding);out['coordination']={'evidence':binding['coordination']}
 return out,records['fresh_claim_snapshot'],ctx
