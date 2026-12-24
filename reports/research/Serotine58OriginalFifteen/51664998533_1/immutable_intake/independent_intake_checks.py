import hashlib,json,pathlib,re,stat,zipfile
root=pathlib.Path('/tmp/r58-original15-intake')
archive=root/'run51664998533.zip'
prefix='serotine58-original15/'
digest=lambda b:hashlib.sha256(b).hexdigest()
gitblob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
allowed={'propext','Classical.choice','Quot.sound'}
def parse_axioms(text):
 pattern=re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)")
 assert not pattern.sub('',text).strip(),repr(text)
 out={}
 for match in pattern.finditer(text):
  assert match[1] not in out
  out[match[1]]=[s.strip() for s in (match[2] or '').split(',') if s.strip()]
 return out
with zipfile.ZipFile(archive) as z:
 infos=z.infolist();names=[r.filename for r in infos]
 assert len(names)==len(set(names))==334
 for row in infos:
  p=pathlib.PurePosixPath(row.filename)
  assert not p.is_absolute() and '..' not in p.parts and '\\' not in row.filename
  assert not stat.S_ISLNK(row.external_attr>>16)
 payload={n:z.read(n) for n in names}
 manifest=[{'path':n,'bytes':len(payload[n]),'sha256':digest(payload[n])} for n in names]
 read=lambda n:json.loads(payload[prefix+n])
 pins=read('source_pins.json');master=read('execution.json');runtime=read('runtime.json');intake=read('intake.json')
 assert digest(payload[prefix+'source_pins.json'])=='aadd393379c66347b11d89fd0eae764742fe3e9cc4b98a0fbe0fd8bf28c983ce'
 assert digest(payload[prefix+'controller.py'])==pins['controller_sha256']=='b88bf320872fd82ceea0c16d04fc4de7041602a633e6d1c135c9283d6b998140'
 assert digest(payload[prefix+'gate_utility.py'])==pins['utility_sha256']=='3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9'
 assert master['status']=='passed' and master['workflow_run']=='51664998533' and master['workflow_attempt']==1
 assert master['source_commit']=='e3e2d26a614222bb510bf600036c6e1b9884af94'
 assert master['source_pins_sha256']==digest(payload[prefix+'source_pins.json'])
 assert master['completed_targets']==pins['target_order'] and master['queued_targets']==[]
 assert len(pins['accepted_modules'])==master['accepted_input_pairs']==intake['accepted_pairs']==142
 assert intake['status']=='passed' and intake['compilers_invoked']==intake['checkers_invoked']==intake['graph_queries_invoked']==0
 assert intake['accepted_modules']==pins['accepted_modules']
 assert master['existing_pairs_compilation'] is master['existing_pairs_replay'] is master['graph_generation'] is False
 assert master['canonical_main_acceptance'] is False and master['p196_status']=='UNDECIDED'
 assert runtime['status']=='passed'
 assert runtime['compiler_sha256']==pins['runtime']['compiler_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
 assert runtime['checker_sha256']==pins['runtime']['checker_sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
 assert pins['runtime']['checker_commit']=='e11f65c651edd58d68ba260015d2bfde5102cd7f'
 assert not any(old.startswith(new) for old in pins['accepted_modules'] for new in pins['targets'])
 expected_payload=set()
 for name,b in pins['accepted_modules'].items():
  source_path=prefix+'payload/'+b['source'];object_path=prefix+'payload/'+b['object']
  expected_payload.update([source_path,object_path])
  assert digest(payload[source_path])==b['source_sha256'] and len(payload[source_path])==b['source_bytes']
  assert digest(payload[object_path])==b['object_sha256'] and len(payload[object_path])==b['object_bytes']
 accepted=[];all_stages=[];endpoint_count=0
 for index,name in enumerate(pins['target_order']):
  b=pins['targets'][name];global_row=master['targets'][name]
  node='targets/'+str(index).zfill(3)+'_'+name.replace('.','_')+'/'
  receipt_bytes=payload[prefix+node+'execution.json'];local=json.loads(receipt_bytes)
  target_bytes=payload[prefix+node+'target-0.json'];record=json.loads(target_bytes)
  assert digest(receipt_bytes)==global_row['receipt_sha256']
  assert local['status']=='passed' and local['completed_targets']==[name] and local['targets']=={name:record}
  assert local['source_commit']==master['source_commit'] and local['global_index']==index
  assert record['status']=='passed' and record['stage']=='complete' and record['module']==name
  assert global_row['status']=='passed'
  assert record['source_unchanged'] and record['object_unchanged'] and record['object_unchanged_after_replay'] and record['strict_object_and_replayed_object_identical']
  source_path=prefix+'payload/'+b['source'];object_path=prefix+'payload/'+b['object']
  expected_payload.update([source_path,object_path])
  source,obj=payload[source_path],payload[object_path]
  assert digest(source)==b['source_sha256']==global_row['source_sha256']==record['source_sha256']
  assert len(source)==b['source_bytes'] and gitblob(source)==b['source_git_blob']
  assert digest(obj)==global_row['object_sha256']==record['object_sha256'] and len(obj)==global_row['object_bytes']
  assert record['endpoints']==b['endpoints']
  audit_path=prefix+node+'AuditTarget0.lean';audit=payload[audit_path]
  assert digest(audit)==record['audit_source_sha256']
  expected_audit='import '+name+'\n'+''.join('#print axioms '+x+'\n' for x in b['endpoints'])
  assert audit.decode()==expected_audit
  stage_rows=[]
  for field,stem in [('build','strict-build-0'),('replay','official-same-object-replay-0'),('endpoint_audit','audit-imported-endpoints-0')]:
   stage=record[field]
   assert stage==json.loads(payload[prefix+node+stem+'.json'])
   assert stage['status']=='passed' and stage['exit_code']==0 and stage['wall_timeout'] is False
   assert stage['LEAN_NUM_THREADS']=='1' and stage['cpu_limit_seconds']==1200 and stage['wall_limit_seconds']==1210
   assert stage['address_space_limit_bytes']==8589934592 and len(stage['cpu_affinity'])==1
   assert stage['LEAN_PATH']==record['object'].split('/payload/')[0]+'/payload/lib'
   log_path=prefix+node+stem+'.log';log=payload[log_path]
   assert digest(log)==stage['log_sha256']
   if field=='build':
    assert stage['command']==[runtime['compiler'],'-j1','-DwarningAsError=true','-o',record['object'],record['source']]
    assert parse_axioms(log.decode())==record['build_axioms']==record['axioms']
   elif field=='replay':
    assert stage['command']==[runtime['checker'],name]
   else:
    assert stage['command']==[runtime['compiler'],'-j1','-DwarningAsError=true',stage['log'].rsplit('/',1)[0]+'/AuditTarget0.lean']
    assert parse_axioms(log.decode())==record['axioms']
   stage_rows.append({'stage':field,**stage,'artifact_log':log_path,'artifact_log_bytes':len(log)})
  assert local['actions']==[record['build'],record['replay'],record['endpoint_audit']]
  assert set(record['axioms'])==set(b['endpoints']) and all(set(v)<=allowed for v in record['axioms'].values())
  endpoint_count+=len(b['endpoints']);all_stages.extend(stage_rows)
  accepted.append({'module':name,'source':{'path':source_path,'bytes':len(source),'sha256':digest(source),'git_blob':gitblob(source)},'object':{'path':object_path,'bytes':len(obj),'sha256':digest(obj),'git_blob':gitblob(obj)},'module_receipt':{'path':prefix+node+'execution.json','bytes':len(receipt_bytes),'sha256':digest(receipt_bytes),'git_blob':gitblob(receipt_bytes)},'target_receipt':{'path':prefix+node+'target-0.json','bytes':len(target_bytes),'sha256':digest(target_bytes),'git_blob':gitblob(target_bytes)},'audit_source':{'path':audit_path,'bytes':len(audit),'sha256':digest(audit),'git_blob':gitblob(audit)},'endpoints':b['endpoints'],'axioms':record['axioms'],'stages':stage_rows,'source_unchanged':True,'same_object_compiled_replayed_and_audited':True})
 assert endpoint_count==18 and len(all_stages)==9
 assert {n for n in names if n.startswith(prefix+'payload/')}==expected_payload
 ready=read('accepted_modules.json')
 assert set(ready)==set(pins['accepted_modules'])|set(pins['targets'])
 for name,b in pins['accepted_modules'].items():assert ready[name]==b
 for row in accepted:assert ready[row['module']]['object_sha256']==row['object']['sha256']
 checkpoint=read('remote-checkpoint-000001.json')
 assert checkpoint['status']=='passed' and checkpoint['commit']=='d1a05acb4047ffb552e9e6d6cc71cd4ea1916647' and checkpoint['parent']==master['source_commit']
 assert checkpoint['new_modules']==pins['target_order'] and checkpoint['phase']=='final-completion'
 declared=read('artifact_files.json');declared_mismatches=[]
 for name,b in declared.items():
  actual=payload[prefix+name]
  if len(actual)!=b['bytes'] or digest(actual)!=b['sha256']:declared_mismatches.append({'path':prefix+name,'declared':b,'actual':{'bytes':len(actual),'sha256':digest(actual)}})
 result={'schema':'p196-original15-independent-actual-intake-v1','status':'ALL_THREE_TARGETS_EIGHTEEN_ENDPOINTS_VERIFIED','run_id':51664998533,'source_commit':master['source_commit'],'run_attempt':1,'terminal_conclusion':'success','automatic_complete_checkpoint':checkpoint['commit'],'artifact':{'id':17800032711,'bytes':archive.stat().st_size,'sha256':digest(archive.read_bytes()),'members':len(names),'cloud_file_id':'file_000000007d9c92a7800342d82bf1ce13'},'frozen_controls':{'source_pins_sha256':digest(payload[prefix+'source_pins.json']),'controller_sha256':digest(payload[prefix+'controller.py']),'gate_utility_sha256':digest(payload[prefix+'gate_utility.py'])},'master_receipt':{'path':prefix+'execution.json','bytes':len(payload[prefix+'execution.json']),'sha256':digest(payload[prefix+'execution.json'])},'accepted_new':accepted,'accepted_context':{'pairs':142,'source_and_object_bytes_match_pins':True,'compiled_again':False,'replayed_again':False,'final_payload_pairs':145},'proof_stage_count':9,'endpoint_count':18,'runtime':runtime,'artifact_manifest':manifest,'producer_manifest_mismatches':declared_mismatches,'independent_checks':{'actual_target_source_bytes':True,'actual_target_object_bytes':True,'every_raw_native_stage_record_and_log':True,'standalone_and_nested_receipts_agree':True,'exact_import_only_audit_sources':True,'compile_and_imported_axiom_maps_agree':True,'only_standard_axioms':True,'accepted_import_bytes_unchanged':True,'exact_final_object_inventory':True,'exact_frozen_inputs':True},'reviewer_lean_checker_invocations':0,'claims':{'p196_proved':False,'p196_disproved':False,'physical_cap_proved':False,'ordinary_reverse_add_return_proved':False,'canonical_main_acceptance':False}}
 result['mathematical_scope']={'original_predicate':'UniformSixRelaxationProbe.CoherentFourthStream.CoherentFourthUpTo','hypothesis':'All five observed streams are 12-periodic.','equivalence':'CoherentFourthUpTo 15 iff a single 12-periodic complete Port stream satisfies every projected state, edge and original odd guard.','consequence':'The existing check at horizon15 iff original fourth coherence holds at every finite horizon.','physical_adapter':'Conditional Fields.Laws at horizon16 and fixed observed data matched only at times0 through15 yield an abstract periodic Port witness; physical margins are not extended.','least_horizon_claimed':False,'new_authorship_claimed':False}
 (root/'independent_intake_checks.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
 print(json.dumps({'status':result['status'],'new_modules':len(accepted),'endpoints':endpoint_count,'proof_stages':len(all_stages),'accepted_inputs':142,'manifest_mismatches':declared_mismatches,'intake_file':str(root/'independent_intake_checks.json'),'intake_sha256':digest((root/'independent_intake_checks.json').read_bytes()),'intake_bytes':(root/'independent_intake_checks.json').stat().st_size,'reviewer_native_invocations':0}))
