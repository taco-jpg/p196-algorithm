import pathlib,json,hashlib,base64,gzip,zlib,re,sys
def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def verify(packet):
 p=pathlib.Path(packet);checks=[]
 def ck(name,value):checks.append({'name':name,'pass':bool(value)})
 def data(name):return (p/name).read_bytes()
 def js(name):return json.loads(data(name))
 n=js('LEAN_VERIFICATION.json');a=js('NATIVE_SLOT_AUTHORITY.json');review=js('ROOT_NATIVE_REVIEW.json');plan=js('PLANNED_OBJECT_OVERLAY.json');physical=js('PHYSICAL_OVERLAY_READBACK.json');api=js('PUBLIC_INTERFACES.json');component=js('COMPONENT_REPORT.json');descriptor=js('PREPARATION_DESCRIPTOR.json')
 source=data('NormalSixteenSixRowsLowCarryPersistence.lean');audit=data('NormalSixteenSixRowsLowCarryPersistenceAudit.lean');s=source.decode();t=audit.decode()
 ck('native status',n['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT')
 ck('source immutable',pin(source)==a['source']==n['source']==api['source'])
 ck('expanded audit immutable',pin(audit)==a['audit']==n['audit']==api['audit'])
 ck('whole parent source conclusion retained',api['parent_source_result_verbatim'] in s)
 ck('whole expanded literal parent retained',api['parent_expanded_literal_result_verbatim'] in t)
 names=['same_u26_nine_one_nine_six_rows_low_carry']
 ck('one exact public declaration',re.findall(r'^theorem (\w+)',s,re.M)==names)
 ck('actual51 preserved',len(api['actual51_arguments'])==51 and api['additional_actual_premises']==0)
 ck('actual51 source header',api['actual51_binders'] in s)
 ck('literal51 header',api['literal_binders'] in t)
 ck('no proof placeholders',re.search(r'\b(sorry|admit|axiom)\b',s) is None)
 ck('no new unconditional reflected C','carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) -' not in api['appended_conclusion'] and api['complete_six_state_closure'] is False)
 ck('historical interface status retained',api['status']=='SOURCE_ONLY_PARENT_AND_CURRENT_UNCOMPILED' and api['native_executions']==0 and api['object'] is None)
 ck('historical metadata qualified',component['historical_metadata_qualification']['source_interface_status_is_publication_time_only'] is True)
 ck('source candidate',n['current_source_commit']==a['source_commit']=='97de031c8b424bef90a390bf05a15bd6f44154b7')
 ck('source readback',n['current_source_readback']==a['source_readback']=='83fae403a58259302b479e17201cad1bded53cb6')
 ck('checked parent',n['parent_checked_commit']=='e0b285fc2154d086b278afa291147b2d3a4fc4b3')
 ck('one native attempt',n['prior_native_processes']==0 and n['prior_combined_seconds']==0 and component['current_attempts']==1)
 ck('three process stages',n['launch_attempts']==3 and n['native_processes_started']==3)
 ck('stage names',[x['stage'] for x in n['stages']]==['compile','official_replay','imported_audit'])
 ck('CPU2',n['affinity_selection']['selected']==2 and n['affinity_selection']['cpus']==1)
 limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864}
 ck('strict limits',n['limits']==limits==component['native_limits'])
 ck('no canonical admission or original consumer',n['accepted_pool_change']==0 and n['full_original196_endpoint_compiled'] is False)
 ck('no historical stage or provider rerun',n['old_stage_reruns']==0 and n['accepted_parent_stages_rerun']==0 and n['provider_calls']==0)
 ck('runtime scope honest',n['whole_standard_runtime_equivalence_established'] is False and physical['whole5145_runtime_equivalence'] is False)
 ck('Root authority exact',pin(data('NATIVE_SLOT_AUTHORITY.json'))==n['slot_authority'])
 ck('Root review exact',pin(data('ROOT_NATIVE_REVIEW.json'))==a['root_review_binding'])
 ck('Root task match',a['task']==review['task'] and a['task']['agentNumber']==468 and a['task']['fence']==1)
 ck('Root task identity',a['task']['taskId']=='p196-f86-normal-sixteen-sixrows-low-carry-native-first')
 ck('Root authorized',a['authorized'] is True and a['one_attempt_only'] is True and a['restoration_verified'] is True and a['root_review_complete'] is True)
 ck('disabled authority retained',js('history/FROZEN_DISABLED_AUTHORITY.json')['authorized'] is False)
 ck('wrapper exact',pin(data('verify_three_stages.py'))=={k:descriptor['wrapper'][k] for k in ['bytes','sha256','git_blob_sha1','mode']})
 ck('plan exact',pin(data('PLANNED_OBJECT_OVERLAY.json'))==a['overlay']==n['overlay_receipt'])
 ck('physical receipt exact',pin(data('PHYSICAL_OVERLAY_READBACK.json'))==a['physical_restoration_receipt'])
 rows=plan['module_path_and_whole_byte_bindings']
 ck('56 complete input rows',len(rows)==56 and len(physical['rows'])==56)
 ck('55 plus Foundation',n['dependency_count']==55 and n['pinned_project_input_count']==55 and n['separate_foundation_count']==1 and n['total_input_object_count']==56)
 for row in rows:
  key=row['overlay_path'];expected=row['expected_binding'];ph=[x for x in physical['rows'] if x['overlay_path']==key]
  ck('physical row '+row['module'],len(ph)==1 and ph[0]['binding']==expected and ph[0]['relative_path']==row['relative_path'])
  ck('native row '+row['module'],n['dependency_objects_before'].get(key)==expected if row['role']=='pinned_input' else n['foundation']==expected)
 lease=a['task']
 for index,stage in enumerate(n['stages']):
  name=stage['stage'];ph=stage['phase_timestamps']
  ck(name+' command',[name,stage['command']]==descriptor['actual_command_vectors'][index])
  ck(name+' success',stage['returncode']==0 and stage['timed_out'] is False)
  ck(name+' log',pin(data(stage['log']))==stage['log_binding'])
  ck(name+' resource',pin(data(stage['resource_receipt_file']))==stage['resource_receipt'])
  resource=js(stage['resource_receipt_file'])
  ck(name+' measured limits',resource['memory']==[8589934592]*2 and resource['cpu']==[60]*2 and resource['stack']==[67108864]*2 and resource['affinity']==[2])
  ck(name+' same object',stage['object']==n['object'])
  ck(name+' postchecks',stage['dependency_objects_unchanged'] and stage['foundation_unchanged'] and stage['runtime_unchanged'])
  ck(name+' CPU deltas',all(abs(stage['child_cpu_after'][k]-stage['child_cpu_before'][k]-stage['child_cpu_delta'][k])<1e-12 for k in ['user_seconds','system_seconds']))
  ck(name+' stage time',stage['seconds']==(ph['stage_end']['monotonic_ns']-ph['stage_start']['monotonic_ns'])/1e9)
  ck(name+' live task throughout',lease['updatedAt']<=ph['stage_start']['unix_ns']//1000000 and ph['stage_end']['unix_ns']//1000000<lease['expiresAt'])
  ck(name+' no timeout cleanup',ph['timeout_detected'] is None and ph['timeout_cleanup_start'] is None and ph['timeout_cleanup_end'] is None)
 ck('official replay empty',data('official_replay.log')==b'')
 all_axioms=set()
 for file,prefix in [('compile.log','P196.Research.NormalSixteenSixRowsLowCarryPersistence.'),('imported_audit.log','P196.Research.NormalSixteenSixRowsLowCarryPersistenceAudit.literal_')]:
  txt=data(file).decode();pos=0
  for name in names:
   pattern="'"+re.escape(prefix+name)+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*"
   m=re.compile(pattern).match(txt,pos);ck(file+' endpoint '+name,m is not None)
   if m:
    axioms={x.strip() for x in (m.group(1) or '').split(',') if x.strip()}
    ck(file+' axioms '+name,axioms<={'propext','Classical.choice','Quot.sound'});all_axioms|=axioms;pos=m.end()
  ck(file+' whole log',pos==len(txt) and 'sorryAx' not in txt)
 ck('axiom union',set(n['axioms'])==all_axioms)
 enc=js('OBJECT_ENCODING.json');compressed=bytearray();offset=0
 for index,part in enumerate(enc['parts']):
  encoded=data(part['path']);decoded=base64.b64decode(encoded.strip(),validate=True)
  ck('object part '+str(index)+' order',part['index']==index and part['offset']==offset)
  ck('object part '+str(index)+' encoded',pin(encoded)==part['encoded'])
  ck('object part '+str(index)+' decoded',pin(decoded)==part['decoded'])
  compressed.extend(decoded);offset+=len(decoded)
 ck('gzip bytes',pin(bytes(compressed))==enc['gzip'])
 ck('gzip checksum',format(zlib.crc32(compressed)&0xffffffff,'08x')==enc['gzip_crc32'])
 raw=gzip.decompress(compressed)
 ck('whole object reconstructed',pin(raw)==enc['object']==n['object']==component['object'])
 ck('raw checksum',format(zlib.crc32(raw)&0xffffffff,'08x')==enc['raw_crc32'])
 ck('native session closed',component['session']==5779 and component['session_exit_code']==0 and component['native_slot_released'] is True)
 ck('only current source verified',component['current97de_compiled'] is True and component['later_source_work_included'] is False)
 ck('cost sum',abs(component['current_component_seconds']-sum(x['seconds'] for x in n['stages']))<1e-12)
 ck('parent cost separate',component['parent_component_seconds_separate']==20.487218088)
 return {'schema':1,'status':'PASS_CURRENT_SAVED_DATA' if all(x['pass'] for x in checks) else 'FAIL_CURRENT_SAVED_DATA','checks':len(checks),'failed':sum(not x['pass'] for x in checks),'records':checks,'native_stage_reruns':0,'provider_calls':0,'historical_suites_rerun':0,'object_reconstruction':'DATA_ONLY'}
if __name__=='__main__':
 report=verify(sys.argv[1]);pathlib.Path(sys.argv[2]).write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps({k:report[k] for k in ['status','checks','failed']}))
 if report['failed']:raise SystemExit(1)
