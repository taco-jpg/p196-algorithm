from pathlib import Path
import datetime,hashlib,io,json,re,zipfile
BASE=Path('/workspace/scratch/6c01021eb5e1')
ACT=BASE/'work/physical_retry1_actual_51692481329'
HELD=BASE/'physical_visible_return_retry1_held'
def ident(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def need(test,why):
 if not test:raise AssertionError(why)
def read(z,n):return z.read(n)
def jread(z,n):return json.loads(read(z,n))
def fulltype(s):return re.sub(r'\s+','',s)
zipbytes=(ACT/'original_artifact.zip').read_bytes()
need(ident(zipbytes)['bytes']==5799478 and ident(zipbytes)['sha256']=='652b1768e5d63648e4cb042c74a47d1229e3ecc4e8cc6c2b57b96de8a03c5172','actual outer artifact identity')
report={'schema':'p196-r62-selective-physical-two-independent-actual-review-v1',
 'status':'INDEPENDENT_ORIGINAL_ARTIFACT_TWO_NEW_ENDPOINTS_VERIFIED_WITH_TWO_ORIGINAL_INPUTS',
 'reviewed_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'reviewer':'root/periodic_extension','actual_run':51692481329,'actual_job':159794027092,
 'actual_source_commit':'c698a1da28b6d58e723d705c772a2a3b8080bb6a',
 'original_artifact':{'local_file':str(ACT/'original_artifact.zip'),'artifact_id':17811752476,**ident(zipbytes)},
 'review_method':'Independent direct read of unchanged original ZIP, source/object/type/log bytes and nested original failure. No controller, parent inspector or native tool was invoked.'}
with zipfile.ZipFile(io.BytesIO(zipbytes)) as z:
 infos=z.infolist();names=[x.filename for x in infos]
 need(len(names)==len(set(names))==181,'181 unique members')
 need(all(not x.is_dir() and not x.filename.startswith('/') and '..' not in Path(x.filename).parts and
          ((x.external_attr>>16)&0o170000) in {0,0o100000} for x in infos),'only regular safe members')
 masterb=read(z,'receipt.json');master=json.loads(masterb);pinsb=read(z,'pins.json');pins=json.loads(pinsb)
 need(ident(masterb)=={'bytes':33756,'sha256':'2051faf6494d85296a3a9305a849d5c437a6b67c437ec6a6039465e96bc7c170','git_blob':ident(masterb)['git_blob']},'master identity')
 need(master['pins_sha256']==ident(pinsb)['sha256']=='530ec49d063b416ff3015ccef4425744cb8771d444922e4573bb9f5c5b3fe937','actual release pins')
 held=json.loads((HELD/'pins.json').read_bytes())
 changed={k for k in set(held)|set(pins) if held.get(k)!=pins.get(k)}
 need(changed=={'preparation_hold','release_reference','source_checkpoint_commit'} and
      pins['preparation_hold'] is False and
      pins['release_reference']=='https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8044594708' and
      pins['source_checkpoint_commit']=='2b541dac7101b2c58127f49e50b3269cde618c9c','exact release-only pin changes')
 need(pins['prepared_files']==held['prepared_files'] and len(pins['prepared_files'])==162,'162 operative files unchanged')
 for name,h in pins['prepared_files'].items():
  b=read(z,'frozen_packet/'+name)
  need(ident(b)['sha256']==h and b==(HELD/name).read_bytes(),'exact frozen and held bytes '+name)
 need(master['runner_sha256']=='8df85d00443a7b34f1b4ee721657370c0096cd4573dc00bbc94b904376f4ad7d' and
      master['reviewed_native_controller_sha256']=='d97e51a84a2e9cb800ee76281fe7e3ffd109fb9b7bc9e75b935f9c67f7aea38b','actual reviewed controls')
 need(master['workflow_run']=='51692481329' and master['workflow_attempt']=='1' and
      master['workflow_commit']==report['actual_source_commit'],'actual workflow identity')
 need(master['status']=='PHYSICAL_REMAINING_TWO_ENDPOINTS_PASSED_WITH_TWO_REUSED_TARGETS' and
      master['all_target_endpoints_verified'] and master['accepted_endpoint_count']==2 and
      master['imported_full_type_assertions_verified']==2 and master['dependency_bytes_unchanged'],'successful new target aggregate')
 need(master['native_processes_started']==7 and master['target_compilations']==2 and
      master['target_replays']==2 and master['imported_audits']==2 and
      master['dependency_compilations']==master['dependency_replays']==0,'exact new native counts; zero old proof actions')
 need(master['verified_dependency_pairs']==371 and master['recorded_accepted_context_pairs']==398 and
      master['complete_source_closure_count']==373 and master['pending_accepted_input_receipts']==[],'exact actual closure')
 modules=[x['module'] for x in pins['modules']]
 need(modules==['P196.UniformSixRelaxationProbe.PhysicalFourVisibleReturnCore','P196.UniformSixRelaxationProbe.StationaryThreeReturnControl'] and
      master['completed_modules']==modules and [x['module'] for x in master['modules']]==modules,'two ordered exact new targets')
 need(master['prior_run_guard_passed']=={'all_other_prior_runs_rejected':True,'current_run':51692481329,
      'reviewed_failed_run':51689239710,'same_branch':'research/serotine62-periodic-core-verify-20261224',
      'same_workflow':'serotine62-physical-visible-return.yml'},'actual exact prior-run guard')
 need(len(master['prior_workflow_runs'])==1 and master['prior_workflow_runs'][0]=={
      'id':51689239710,'run_attempt':1,'head_sha':'b0276b14769035f254ccaa1211caadb32c28a1e0',
      'head_branch':'research/serotine62-periodic-core-verify-20261224','status':'completed','conclusion':'failure'},
      'actual prior history contains only reviewed failure')
 expected_limits={'address_space_bytes':8589934592,'cpu_seconds':1200,'kernel_processes':1,'wall_seconds':1200}
 need(pins['resource_limits']==expected_limits and pins['whole_gate_wall_budget_seconds']==20400 and
      pins['workflow_timeout_minutes']==360,'unchanged actual limits')
 runtime=master['runtime_reuse']
 need(runtime['compiler_sha256']==pins['runtime']['compiler_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023' and
      runtime['checker_sha256']==pins['runtime']['checker_sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9' and
      runtime['checker_source_commit']==pins['runtime']['checker_source_commit']=='e11f65c651edd58d68ba260015d2bfde5102cd7f' and
      not runtime['runtime_rebuilt'] and not runtime['checker_rebuilt'],'exact official runtime recorded by reviewed controller')
 need(read(z,'logs/runtime_identity.log').decode().strip()==pins['compiler_version'],'actual compiler version')
 steps=master['steps'];need(len(steps)==7,'exact seven stage records')
 labels=['runtime_identity']
 for i,m in enumerate(modules,1):
  labels += [str(i).zfill(2)+'_'+m.split('.')[-1]+'_'+s for s in ['strict_compile','official_same_object_replay','imported_endpoint_audit']]
 need([s['label'] for s in steps]==labels,'stage order')
 stage_records=[]
 for i,s in enumerate(steps):
  raw=read(z,'logs/'+s['label']+'.log')
  need(s['status']=='PASSED' and s['exit_code']==0 and not s['wall_timeout'] and
       s['limits']==expected_limits and s['child_wait_attempted'] and s['child_reaped'] and
       s['process_group_cleanup_attempted'] and not s['cleanup_errors'] and not s['control_errors'],'stage success/cleanup')
  need(s['requested_at_utc']<=s['started_at_utc']<=s['finished_at_utc'],'actual timestamps')
  if i:need(steps[i-1]['finished_at_utc']<=s['requested_at_utc'],'serial nonoverlap')
  need(ident(raw)['sha256']==s['log_sha256'],'actual stage raw log')
  env=s['environment']
  need(env['LEAN_NUM_THREADS']==env['KERNEL_REPLAY_JOBS']==env['KERNEL_REPLAY_BATCH_SIZE']=='1','one worker')
  stage_records.append({'label':s['label'],'requested_at_utc':s['requested_at_utc'],
       'started_at_utc':s['started_at_utc'],'finished_at_utc':s['finished_at_utc'],
       'exit_code':s['exit_code'],'wall_timeout':s['wall_timeout'],
       'log':ident(raw),'seconds':s['seconds'],'cpu_user_seconds':s['cpu_user_seconds'],
       'cpu_system_seconds':s['cpu_system_seconds'],'sampled_peak_rss_kib':s['sampled_peak_rss_kib'],
       'child_reaped':s['child_reaped'],'process_group_cleanup_attempted':s['process_group_cleanup_attempted']})
 intended=jread(z,'frozen_packet/intended_types.json')
 target_rows=[];target_objects=set();target_sources=set();module_receipts=set()
 expected_objects=[(92088,'5d37b350cd3313586d678f809623888a8dceae094ac60c3fef8d16b65a315469'),
                   (71712,'e27150a5beff9931bad5a15d7afd9f44db40ad4f4f3c87c53c05b4c06a847d13')]
 expected_sources=[(3252,'b98493d6adb350c21397402680963a1a83d8c74eed39c9fe6b2c5bdf183acd6f'),
                   (1539,'bb7aab106b7c5b15ad665cfe7f403a1a060af928378548d1ad3faa5ecdfa169a')]
 for i,pin in enumerate(pins['modules']):
  m=pin['module'];short=m.split('.')[-1];src='target_sources/'+m.replace('.','/')+'.lean'
  obj='target_objects/'+m.replace('.','/')+'.olean';mr='module_receipts/'+short+'.json'
  sb=read(z,src);ob=read(z,obj);mb=read(z,mr);record=json.loads(mb)
  target_sources.add(src);target_objects.add(obj);module_receipts.add(mr)
  need((len(sb),ident(sb)['sha256'])==expected_sources[i] and
       sb==read(z,'frozen_packet/'+pin['source_file']),'original target source')
  need((len(ob),ident(ob)['sha256'])==expected_objects[i],'actual emitted target object')
  need(record==master['modules'][i] and record['status']=='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASSED' and
       record['verified'] and record['same_object'] and record['source_unchanged'] and record['dependency_bytes_unchanged'] and
       record['prior_completed_modules']==modules[:i],'original module receipt and prior order')
  need(record['object_sha256_before_replay']==record['object_sha256_after_replay']==record['object_sha256_after_audit']==ident(ob)['sha256'] and
       record['object_bytes']==len(ob) and record['source_sha256']==ident(sb)['sha256'],'same emitted object across three stages')
  need(record['source_present_at_exit'] and record['object_present_at_exit'] and
       record['source_at_exit']=={'artifact':src,'bytes':len(sb),'sha256':ident(sb)['sha256']} and
       record['object_at_exit']=={'artifact':obj,'bytes':len(ob),'sha256':ident(ob)['sha256']},'actual preserved source/object')
  ab=read(z,'frozen_packet/'+pin['audit_file']);sp=intended['modules'][m]
  need(record['imported_full_type_assertions'] and record['imported_type_assertion_count']==1 and
       record['imported_audit_source_sha256']==pin['audit_sha256']==ident(ab)['sha256']==sp['audit_sha256'] and
       sp['source_sha256']==ident(sb)['sha256'],'full type audit binding')
  need(len(sp['assertions'])==1 and sp['assertions'][0]['endpoint']==pin['endpoints'][0] and
       fulltype(ab.decode()).count(fulltype(sp['assertions'][0]['declaration']))==1,'expanded intended declaration exactly present')
  endpoint=pin['endpoints'][0];expected_axioms=['propext','Quot.sound'] if i==0 else []
  need(record['expected_endpoints']==[endpoint] and record['imported_axioms']=={endpoint:expected_axioms},'exact endpoint axiom sets')
  build,replay,audit=steps[1+3*i:4+3*i]
  env=build['environment'];objectroot=env['LEAN_PATH'];sysroot=env['LEAN_SYSROOT'];lean=sysroot+'/bin/lean'
  source_path=objectroot+'/'+m.replace('.','/')+'.lean';object_path=source_path[:-5]+'.olean'
  need(replay['environment']==audit['environment']==env and
       build['cwd']==replay['cwd']==objectroot and
       build['command']==[lean,'-j1','-DwarningAsError=true','--root='+objectroot,'-o',object_path,source_path] and
       len(replay['command'])==2 and Path(replay['command'][0]).name=='lean4checker' and replay['command'][1]==m and
       audit['command']==[lean,'-j1','-DwarningAsError=true','--root='+audit['cwd'],audit['cwd']+'/ImportedAudit.lean'],
       'strict build, exact official same-object module replay and independent imported audit commands')
  logs={}
  for stage,s in zip(['strict_compile','official_same_object_replay','imported_endpoint_audit'],[build,replay,audit]):
   summary=record['stages'][stage];raw=read(z,'logs/'+s['label']+'.log')
   need(summary['native_label']==s['label'] and summary['status']==summary['native_status']=='PASSED' and
        summary['process_started'] and summary['exit_code']==0 and not summary['wall_timeout'] and
        summary['log_sha256']==ident(raw)['sha256'],'module stage/raw log binding')
   logs[stage]={'identity':ident(raw),'text':raw.decode()}
  need(logs['strict_compile']['text']==logs['imported_endpoint_audit']['text'] and
       logs['official_same_object_replay']['text']=='','actual replay and audit raw logs')
  wanted="'"+endpoint+"' "+("depends on axioms: [propext,\n Quot.sound]\n" if i==0 else "does not depend on any axioms\n")
  need(logs['strict_compile']['text']==wanted and 'sorryAx' not in wanted,'raw named axiom inventory')
  target_rows.append({'module':m,'endpoint':endpoint,'source':ident(sb),'object':ident(ob),
        'module_receipt':ident(mb),'full_type_audit':ident(ab),'full_type_declaration':sp['assertions'][0]['declaration'],
        'same_object_before_after_replay_and_audit':True,'imported_axioms':expected_axioms,
        'per_module_dependency_postcheck':True,'raw_logs':logs})
 need({n for n in names if n.startswith('target_objects/')}==target_objects and
      {n for n in names if n.startswith('target_sources/')}==target_sources and
      {n for n in names if n.startswith('module_receipts/')}==module_receipts,'only exact two new emitted targets')
 transport=jread(z,'frozen_packet/physical_prefix_transport.json')
 oldzip=read(z,'frozen_packet/physical_prefix_evidence/original_failed_artifact.zip')
 need(ident(oldzip)['sha256']=='a2d0ec742bd05091bb2f6b72b6e9cd5f7cbd7277b9d90764c039a8650a26b24d' and len(oldzip)==2822890,'unchanged genuine failed original ZIP')
 reuse_rows=[]
 with zipfile.ZipFile(io.BytesIO(oldzip)) as old:
  need(len(old.namelist())==144,'original member count retained')
  om=jread(old,'receipt.json');op=jread(old,'pins.json')
  prefix=[x['dependency']['module'] for x in transport['module_transports']]
  need(prefix==['P196.UniformSixRelaxationProbe.PhysicalThreeTailStep','P196.UniformSixRelaxationProbe.PhysicalThreeVisibleReturnCore'] and
       om['status']=='FAILED' and om['accepted_endpoint_count']==0 and not om['all_target_endpoints_verified'] and
       om['completed_modules']==prefix and 'dependency_bytes_unchanged' not in om and
       om['workflow_run']=='51689239710' and om['workflow_commit']=='b0276b14769035f254ccaa1211caadb32c28a1e0',
       'original failed aggregate and absent final global postfailure checksum retained')
  for item in transport['module_transports']:
   row=item['dependency'];m=row['module'];short=m.split('.')[-1];orow=jread(old,'module_receipts/'+short+'.json')
   role_map={'source':'target_sources/'+m.replace('.','/')+'.lean','object':'target_objects/'+m.replace('.','/')+'.olean',
        'master':'receipt.json','module_receipt':'module_receipts/'+short+'.json','pins':'pins.json',
        'audit_source':'frozen_packet/audits/'+short+'ImportedAudit.lean.txt'}
   for stage,role in [('strict_compile','compile_log'),('official_same_object_replay','replay_log'),('imported_endpoint_audit','audit_log')]:
    role_map[role]='logs/'+orow['stages'][stage]['native_label']+'.log'
   need(set(role_map)==set(item['files']),'all nine original prefix roles')
   roles={}
   for role,name in role_map.items():
    b=read(z,'frozen_packet/'+item['files'][role]['file']);expected=item['files'][role]
    need(b==read(old,name) and all(ident(b)[k]==expected[k] for k in ['bytes','sha256','git_blob']),
         'same original prefix raw role '+m+'/'+role)
    roles[role]=ident(b)
   need(orow['verified'] and orow['same_object'] and orow['dependency_bytes_unchanged'] and
        orow['object_sha256_before_replay']==orow['object_sha256_after_replay']==orow['object_sha256_after_audit']==row['olean']['sha256'] and
        row['acceptance']['final_global_postfailure_checksum_claimed'] is False and
        row['acceptance']['canonical_replay_key'] is None,'genuine prefix per-module acceptance without fabricated global key')
   need(master['additional_accepted_input_reuse'][m]['original_run']==51689239710 and
        master['additional_accepted_input_reuse'][m]['original_master_status']=='FAILED' and
        master['additional_accepted_input_reuse'][m]['object_sha256']==row['olean']['sha256'],
        'current actual reuse report agrees with original prefix bytes')
   reuse_rows.append({'module':m,'roles':roles,'original_module_status':orow['status'],
      'original_imported_axioms':orow['imported_axioms'],'per_module_postcheck':True,
      'global_postfailure_checksum_claimed':False,'fresh_proof_stages':0})
  failed=jread(old,'module_receipts/PhysicalFourVisibleReturnCore.json')
  need(failed['status']=='FAILED' and not failed['verified'] and not failed['object_present_at_exit'] and
       failed['stages']['strict_compile']['exit_code']==1 and
       not failed['stages']['official_same_object_replay']['process_started'] and
       not failed['stages']['imported_endpoint_audit']['process_started'],'original third failure preserved')
  need(not any(n=='module_receipts/StationaryThreeReturnControl.json' for n in old.namelist()),'original fourth unattempted')
  oldsource=read(old,'target_sources/P196/UniformSixRelaxationProbe/PhysicalFourVisibleReturnCore.lean')
  repaired=read(z,'target_sources/P196/UniformSixRelaxationProbe/PhysicalFourVisibleReturnCore.lean')
  need(repaired.count(b'Nat.mod_self,Nat.add_zero,Nat.zero_add,')==1 and
       repaired.replace(b'Nat.mod_self,Nat.add_zero,Nat.zero_add,',b'Nat.mod_self,Nat.add_zero,')==oldsource,
       'sole original error repair preserved')
  oldstatus={'master_status':om['status'],'aggregate_accepted_count':om['accepted_endpoint_count'],
       'completed_prefix':prefix,'original_native_processes':om['native_processes_started'],
       'third_failed_source':ident(oldsource),'third_failed_module_receipt':ident(read(old,'module_receipts/PhysicalFourVisibleReturnCore.json')),
       'third_failed_compile_log':ident(read(old,'logs/03_PhysicalFourVisibleReturnCore_strict_compile.log')),
       'third_object_present':False,'third_replay_or_audit':False,'fourth_attempted':False,
       'final_global_postfailure_checksum_present':False}
 provider=load_provider=json.loads((ACT/'provider_artifacts.json').read_bytes())
 artifacts=provider['artifacts'];need(len(artifacts)==1,'one actual provider artifact')
 artifact=artifacts[0]
 need(artifact['id']==17811752476 and artifact['size_in_bytes']==len(zipbytes) and
      artifact['digest']=='sha256:'+ident(zipbytes)['sha256'] and not artifact['expired'] and
      artifact['workflow_run']['id']==51692481329 and
      artifact['workflow_run']['head_sha']==report['actual_source_commit'],'provider artifact binding')
 report.update(original_master=ident(masterb),original_released_pins=ident(pinsb),
   released_pin_changes={k:{'held':held.get(k),'released':pins.get(k)} for k in sorted(changed)},
   frozen_file_count=162,all_frozen_files_byte_equal_to_reviewed_held_packet=True,original_member_count=181,
   no_symlinks_or_path_aliases=True,actual_native_processes=7,actual_counts={'strict_compiles':2,'same_object_replays':2,'full_type_audits':2,'old_builds':0,'old_replays':0},
   closure={'accepted_inputs':371,'context_names':398,'source_nodes':373,'pending_inputs':[]},
   actual_prior_run_guard=master['prior_run_guard_passed'],runtime=runtime,
   runtime_binaries_not_recovered_or_reexecuted_by_reviewer=True,limits=expected_limits,
   actual_stages=stage_records,new_accepted_endpoints=target_rows,original_prefix_reuse=reuse_rows,
   preserved_original_failure=oldstatus,current_global_dependency_postcheck=True,
   original_global_postfailure_postcheck_claimed=False,provider_artifact_record=artifact,
   inherited_accepted_input_qualification=master['accepted_proof_reuse']['inherited_qualification'],
   no_canonical_replay_key_invented=True,scope={'two_new_endpoints':True,'two_old_prefix_inputs_reused':True,
       'old_cohort_relabelled_success':False,'canonical_whole_project_pass':False,'P196_resolved':False,
       'source_only_mirrored_drafts_accepted_here':False},
   reviewer_actions={'native_calls':0,'controller_invocations':0,'parent_inspector_invocations':0,
       'network_downloads':0,'ref_updates':0,'workflow_activations':0,'source_edits':0},
   concrete_blockers=[])
print(json.dumps(report,indent=2))
