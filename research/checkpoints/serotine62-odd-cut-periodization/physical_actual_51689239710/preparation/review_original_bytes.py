from pathlib import Path,PurePosixPath
from datetime import datetime
import hashlib,json,re,zipfile,gzip
ROOT=Path('/workspace/scratch/6c01021eb5e1')
R=ROOT/'work/physical_actual_51689239710';A=R/'artifact';P=ROOT/'physical_visible_return_bound_v3'
h=lambda b:hashlib.sha256(b).hexdigest()
g=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def meta(p):
 b=p.read_bytes();return {'file':str(p),'bytes':len(b),'sha256':h(b),'git_blob':g(b)}
def read(p):return json.loads(p.read_bytes())
def write(n,j):
 b=(json.dumps(j,indent=2,ensure_ascii=False)+'\n').encode();(R/n).write_bytes(b);return meta(R/n)
zraw=(R/'original.zip').read_bytes()
assert len(zraw)==2822890 and h(zraw)=='a2d0ec742bd05091bb2f6b72b6e9cd5f7cbd7277b9d90764c039a8650a26b24d'
members=[]
with zipfile.ZipFile(R/'original.zip') as z:
 names=z.namelist();assert len(names)==len(set(names))==144
 for n in names:
  pp=PurePosixPath(n);mode=z.getinfo(n).external_attr>>16
  assert not pp.is_absolute() and '..' not in pp.parts and '\\' not in n and (mode&0o170000)!=0o120000
  b=z.read(n);assert (A/n).read_bytes()==b,n
  members.append({'member':n,'bytes':len(b),'sha256':h(b),'git_blob':g(b)})
assert set(names)=={p.relative_to(A).as_posix() for p in A.rglob('*') if p.is_file()}
mr=write('independent_member_manifest.json',{'schema':'p196-r62-physical-first-original-members-v1','original_zip':meta(R/'original.zip'),'member_count':144,'all_safe_original_members_exact':True,'no_extra_extracted_members':True,'members':members})
master=read(A/'receipt.json');pins=read(A/'pins.json');held=read(P/'pins.json');root_review=read(R/'root_actual_inspection.json')
run=read(R/'run.json');jobs=read(R/'jobs.json');artifacts=read(R/'artifacts.json')
assert run['id']==51689239710 and run['head_sha']=='b0276b14769035f254ccaa1211caadb32c28a1e0'
assert run['status']=='completed' and run['conclusion']=='failure' and run['run_attempt']==1 and run['workflow_id']==467448764
assert len(jobs['jobs'])==1 and jobs['jobs'][0]['id']==159783316770 and jobs['jobs'][0]['conclusion']=='failure'
assert artifacts['total_count']==1 and len(artifacts['artifacts'])==1
artifact=artifacts['artifacts'][0]
assert artifact['id']==17809524373 and artifact['size_in_bytes']==len(zraw) and artifact['digest']=='sha256:'+h(zraw)
assert artifact['workflow_run']['id']==run['id'] and artifact['workflow_run']['head_sha']==run['head_sha']
assert master['workflow_commit']==run['head_sha'] and int(master['workflow_run'])==run['id'] and int(master['workflow_attempt'])==1
assert master['status']=='FAILED' and master['phase']=='03_PhysicalFourVisibleReturnCore_strict_compile'
assert master['accepted_endpoint_count']==0 and not master['all_target_endpoints_verified']
assert master['pins_sha256']==h((A/'pins.json').read_bytes())=='ca2a526cb50b08480de0c9c1b38600dc94dbb3990415fb3bc3d11900b857f9ff'
assert pins['source_checkpoint_commit']=='a51420b975958e27785984fdf0d599c37aaf9bb1'
assert pins['preparation_hold'] is False and pins['release_reference'].startswith('https://github.com/taco-jpg/p196-algorithm/issues/')
normalized=dict(pins)
for k in ['preparation_hold','release_reference','source_checkpoint_commit']:normalized[k]=held[k]
assert normalized==held and h((P/'pins.json').read_bytes())=='c01818eccd4ceaa92c14d4c961b5211a1c095e9fa4da066d7da0491e86a9deeb'
assert len(pins['prepared_files'])==122
for n,digest in pins['prepared_files'].items():assert h((A/'frozen_packet'/n).read_bytes())==digest,n
assert h((A/'frozen_packet/controller.py').read_bytes())==master['runner_sha256']=='27e4e40c06c987deb9e38a989e03871bc461d61f6c39b5482b4c2b3b044b955b'
assert h((A/'frozen_packet/reviewed_runner.py').read_bytes())==master['reviewed_native_controller_sha256']=='d97e51a84a2e9cb800ee76281fe7e3ffd109fb9b7bc9e75b935f9c67f7aea38b'
assert h((A/'frozen_packet/serotine62-physical-visible-return.yml.txt').read_bytes())=='4f52a94d55c9875ecd015b8bd6c24ba900ff1a878d1086f13771cff744bf60e7'
assert master['dependency_compilations']==master['dependency_replays']==0
assert (master['target_compilations'],master['target_replays'],master['imported_audits'],master['native_processes_started'])==(3,2,2,8)
assert 'dependency_bytes_unchanged' not in master
assert master['verified_dependency_pairs']==master['restored_dependency_pairs']==369 and master['complete_source_closure_count']==373
assert master['accepted_dependency_tree_materialized'] and master['source_preflight_passed']
mods=[r['module'] for r in pins['modules']]
assert mods==['P196.UniformSixRelaxationProbe.'+n for n in ['PhysicalThreeTailStep','PhysicalThreeVisibleReturnCore','PhysicalFourVisibleReturnCore','StationaryThreeReturnControl']]
assert master['target_modules']==mods and master['completed_modules']==mods[:2]
assert [x['module'] for x in master['modules']]==mods[:3]
steps=master['steps'];assert len(steps)==8
labels=['runtime_identity']+[str(i+1).zfill(2)+'_'+m.split('.')[-1]+'_'+s for i,m in enumerate(mods) for s in ['strict_compile','official_same_object_replay','imported_endpoint_audit']]
assert [s['label'] for s in steps]==labels[:8]
limits={'address_space_bytes':8589934592,'cpu_seconds':1200,'kernel_processes':1,'wall_seconds':1200}
assert pins['resource_limits']==limits and pins['whole_gate_wall_budget_seconds']==20400 and pins['workflow_timeout_minutes']==360
logs={};last=None
for i,s in enumerate(steps):
 raw=(A/'logs'/(s['label']+'.log')).read_bytes()
 assert h(raw)==s['log_sha256']
 assert s['limits']==limits and s['child_reaped'] and s['child_wait_attempted'] and s['process_group_cleanup_attempted']
 assert not s['wall_timeout'] and not s['control_errors'] and not s['cleanup_errors']
 assert s['exit_code']==(1 if i==7 else 0) and s['status']==('FAILED' if i==7 else 'PASSED')
 st=datetime.fromisoformat(s['started_at_utc']);en=datetime.fromisoformat(s['finished_at_utc'])
 assert st<=en and (last is None or last<=st);last=en
 env=s['environment'];assert env['LEAN_NUM_THREADS']==env['KERNEL_REPLAY_JOBS']==env['KERNEL_REPLAY_BATCH_SIZE']=='1'
 assert s['parent_signal_mask_before_popen']==[]
 logs[s['label']]={'raw':meta(A/'logs'/(s['label']+'.log')),'text':raw.decode(),'original_record':s}
assert (A/'logs/runtime_identity.log').read_text().strip()==pins['compiler_version']
assert steps[0]['command']==[steps[0]['environment']['LEAN_SYSROOT']+'/bin/lean','--version']

def axiom_output(text):
 pat=re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)")
 assert not pat.sub('',text).strip()
 out={}
 for hit in pat.finditer(text):
  assert hit[1] not in out
  out[hit[1]]=[v.strip() for v in (hit[2] or '').split(',') if v.strip()]
 return out
intended=read(A/'frozen_packet/intended_types.json')
accepted=[]
for i,row in enumerate(pins['modules'][:2]):
 m=row['module'];short=m.rsplit('.',1)[-1];rec=master['modules'][i]
 receipt=A/'module_receipts'/(short+'.json')
 assert read(receipt)==rec and rec['module']==m and rec['prior_completed_modules']==mods[:i]
 assert rec['status']=='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASSED' and rec['stage']=='complete'
 for flag in ['verified','same_object','source_unchanged','dependency_bytes_unchanged','source_present_at_exit','object_present_at_exit','imported_full_type_assertions']:assert rec[flag]
 assert rec['imported_type_assertion_count']==1 and rec['expected_endpoints']==row['endpoints']
 src=A/rec['source_at_exit']['artifact'];obj=A/rec['object_at_exit']['artifact']
 sb=src.read_bytes();ob=obj.read_bytes()
 assert sb==(A/'frozen_packet'/row['source_file']).read_bytes()
 assert len(sb)==row['source_bytes']==rec['source_at_exit']['bytes']
 assert h(sb)==row['source_sha256']==rec['source_sha256']==rec['source_at_exit']['sha256']
 assert len(ob)==rec['object_bytes']==rec['object_at_exit']['bytes']
 assert h(ob)==rec['object_sha256_before_replay']==rec['object_sha256_after_replay']==rec['object_sha256_after_audit']==rec['object_at_exit']['sha256']
 assert rec['source_at_exit']['artifact']=='target_sources/'+m.replace('.','/')+'.lean'
 assert rec['object_at_exit']['artifact']=='target_objects/'+m.replace('.','/')+'.olean'
 audit=A/'frozen_packet'/row['audit_file'];ab=audit.read_bytes();at=ab.decode();st=sb.decode();ep=row['endpoints'][0]
 assert len(ab)==row['audit_bytes'] and h(ab)==row['audit_sha256']==rec['imported_audit_source_sha256']
 assert re.findall(r'^import (\S+)$',at,re.M)==[m]
 assert re.findall(r'^#print axioms (\S+)$',at,re.M)==[ep]
 assert re.findall(r'^#print axioms (\S+)$',st,re.M)==[ep.rsplit('.',1)[-1]]
 public=re.search(r'^theorem '+re.escape(ep.rsplit('.',1)[-1])+r'\b(.*?)\s*:=\s*by\b',st,re.M|re.S)
 types=re.findall(r'^example\b(.*?)\s*:=',at,re.M|re.S)
 assert public and len(types)==1 and ' '.join(public[1].split())==' '.join(types[0].split())
 spec=intended['modules'][m]
 decls=[v.strip() for v in re.findall(r'^example\b.*?(?=^example\b|^#print\b|^end\b|\Z)',at,re.M|re.S)]
 assert spec['independently_reviewed'] and spec['source_sha256']==h(sb) and spec['audit_sha256']==h(ab)
 assert [v['endpoint'] for v in spec['assertions']]==[ep] and decls==[v['declaration'].strip() for v in spec['assertions']]
 expected_axioms={ep:['propext','Quot.sound']};original_stages={}
 for j,name in enumerate(['strict_compile','official_same_object_replay','imported_endpoint_audit']):
  step=steps[1+i*3+j];summ=rec['stages'][name];label=str(i+1).zfill(2)+'_'+short+'_'+name
  assert step['label']==summ['native_label']==label
  assert summ['status']==summ['native_status']==step['status']=='PASSED' and summ['process_started']
  assert summ['exit_code']==0 and not summ['wall_timeout'] and summ['log_sha256']==step['log_sha256']
  cmd=step['command'];env=step['environment'];cwd=step['cwd'];lean=env['LEAN_SYSROOT']+'/bin/lean'
  if name=='strict_compile':
   assert cmd==[lean,'-j1','-DwarningAsError=true','--root='+cwd,'-o',cwd+'/'+m.replace('.','/')+'.olean',cwd+'/'+m.replace('.','/')+'.lean']
   assert env['LEAN_PATH']==cwd
  elif name=='official_same_object_replay':
   assert len(cmd)==2 and cmd[1]==m and cmd[0].endswith('/runtime/lean4checker') and env['LEAN_PATH']==cwd
   assert logs[label]['text']==''
  else:
   assert cmd==[lean,'-j1','-DwarningAsError=true','--root='+cwd,cwd+'/ImportedAudit.lean']
   assert env['LEAN_PATH']==steps[1]['cwd']
  if name!='official_same_object_replay':assert axiom_output(logs[label]['text'])==expected_axioms
  original_stages[name]={'original_stage':step,'original_module_summary':summ,'raw_log':logs[label]['raw']}
 assert rec['imported_axioms']==expected_axioms
 accepted.append({'module':m,'source':meta(src),'object':meta(obj),'module_receipt':meta(receipt),
  'endpoint':ep,'imported_axioms':expected_axioms,'full_audit':meta(audit),'full_intended_type_assertions':spec['assertions'],
  'source_type_equals_imported_explicit_type':True,'per_module_dependency_postcheck_at_acceptance':True,
  'verified':True,'source_status':'ACCEPTED_ORIGINAL_SOURCE_IN_FAILED_COHORT','original_stages':original_stages})
failed=master['modules'][2];fm=mods[2];fr=A/'module_receipts/PhysicalFourVisibleReturnCore.json'
assert read(fr)==failed and failed['status']=='FAILED' and not failed['verified'] and failed['stage']=='strict_compile'
assert failed['prior_completed_modules']==mods[:2] and failed['source_present_at_exit'] and not failed['object_present_at_exit']
assert not failed['partial_object_preserved'] and 'object_at_exit' not in failed
fs=A/failed['source_at_exit']['artifact'];assert h(fs.read_bytes())==pins['modules'][2]['source_sha256']==failed['source_sha256']==failed['source_at_exit']['sha256']
assert len(fs.read_bytes())==failed['source_at_exit']['bytes']==3239
assert fs.read_bytes()==(A/'frozen_packet'/pins['modules'][2]['source_file']).read_bytes()
for n in ['official_same_object_replay','imported_endpoint_audit']:
 assert failed['stages'][n]=={'process_started':False,'status':'NOT_REQUESTED'}
bad=steps[7];badtext=logs[bad['label']]['text'];assert 'error: type mismatch' in badtext and 'Eq.symm hp' in badtext and '0 + clockOffset rotation' in badtext and 'sorryAx' in badtext
assert failed['stages']['strict_compile']['exit_code']==1 and failed['stages']['strict_compile']['native_status']=='FAILED'
assert bad['command']==[bad['environment']['LEAN_SYSROOT']+'/bin/lean','-j1','-DwarningAsError=true','--root='+bad['cwd'],'-o',bad['cwd']+'/'+fm.replace('.','/')+'.olean',bad['cwd']+'/'+fm.replace('.','/')+'.lean']
assert {p.relative_to(A).as_posix() for p in (A/'target_objects').rglob('*') if p.is_file()}=={'target_objects/'+m.replace('.','/')+'.olean' for m in mods[:2]}
assert {p.relative_to(A).as_posix() for p in (A/'target_sources').rglob('*') if p.is_file()}=={'target_sources/'+m.replace('.','/')+'.lean' for m in mods[:3]}
assert not (A/'module_receipts/StationaryThreeReturnControl.json').exists()
assert all('StationaryThreeReturnControl' not in step['label'] for step in steps)
assert master['runtime_reuse']['compiler_sha256']==pins['runtime']['compiler_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert master['runtime_reuse']['checker_sha256']==pins['runtime']['checker_sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
assert not master['runtime_reuse']['runtime_rebuilt'] and not master['runtime_reuse']['checker_rebuilt']
for member,key in [('MANIFEST.json','manifest_sha256'),('runtime-files.json','runtime_files_sha256'),('lean4checker-source.bundle','checker_bundle_sha256')]:
 assert h((A/'runtime_provenance'/member).read_bytes())==pins['runtime'][key]

ctxraw=(A/'frozen_packet/accepted_context_manifest.json.gz').read_bytes()
assert h(ctxraw)=='43b397f070e77701a5fdfaaf63c17df37c9baca31ddf2dcf1a5a3f222a856ae2'
original_context=json.loads(gzip.decompress(ctxraw));context=dict(original_context['dependencies']);assert len(context)==391
words=read(A/'frozen_packet/words_transport.json')
assert not set(words['dependencies'])&set(context);context.update(words['dependencies'])
transport={}
for n in ['periodic','clock','absolute']:
 t=read(A/'frozen_packet'/(n+'_transport.json'));row=t['dependency']
 assert row['module'] not in context and row['olean'] is not None
 context[row['module']]=row;transport[n]=t
assert len(context)==396
seen=set();active=set();order=[]
def visit(m):
 if not m.startswith('P196.') or m in mods or m in seen:return
 assert m in context and m not in active,m
 active.add(m)
 for child in context[m]['imports']:visit(child)
 active.remove(m);seen.add(m);order.append(m)
for row in pins['modules']:
 for child in row['imports']:visit(child)
sel=read(A/'frozen_packet/dependency_selection.json')
assert len(order)==369 and order==sel['dependency_order'] and sel['dependency_count']==369
groups={k:sum(context[m]['group']==k for m in order) for k in sorted({context[m]['group'] for m in order})}
assert groups=={'CLOCK_ABSOLUTE_INPUT1':1,'CLOCK_COMPLEMENT_INPUT1':1,'COHERENT128':109,'PERIODIC_SEGMENT_ACCEPTED1':1,'RANK_NEW199':199,'RANK_OLD55':55,'TAILBRIDGE1':1,'WORDS_ACCEPTED2':2}
assert 'P196.UniformSixRelaxationProbe.StationaryClockCore' not in seen
reuse=master['accepted_proof_reuse']
assert reuse['original_context_pairs']==391 and reuse['selected_pairs']==364 and reuse['original_run']==51668830869
assert reuse['dependency_compilations']==reuse['dependency_replays']==0 and not reuse['original_receipts_rewritten'] and not reuse['prior_imported_full_type_checks_claimed']
assert reuse['inherited_qualification']==original_context['qualification']
additional=master['additional_accepted_input_reuse']
assert set(additional)=={v['dependency']['module'] for v in transport.values()}
for name,t in transport.items():
 e=additional[t['dependency']['module']];origin=t['expected_original']
 assert e['original_run']==origin['run_id'] and e['original_source_commit']==origin['source_commit'] and e['original_master_status']==origin['master_status']
 assert e['source_sha256']==t['dependency']['lean']['sha256'] and e['object_sha256']==t['dependency']['olean']['sha256']
 assert e['original_master_sha256']==t['files']['master']['sha256'] and e['original_module_receipt_sha256']==t['files']['module_receipt']['sha256']
 assert e['original_imported_full_type_assertions']==(name!='periodic')
 assert e['dependency_compilations']==e['dependency_replays']==0 and not e['original_receipts_rewritten']
wr=master['words_input_reuse'];assert wr['new_pairs']==2 and wr['historical_key_reuse_only'] and wr['recovery_master_status']=='failed'
assert wr['dependency_compilations']==wr['dependency_replays']==0 and wr['historical_report_sha256']=='8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d'
assert root_review['status']=='ACTUAL_VERIFIED_PREFIX_PRESERVED_WITH_NON_SUCCESS_ENCLOSING_OUTCOME'
assert root_review['actual_overall_status']=='FAILED' and root_review['accepted_endpoints_by_inspection']==2
assert [x['module'] for x in root_review['accepted_modules']]==mods[:2]
for own,other in zip(accepted,root_review['accepted_modules']):
 assert own['source']['sha256']==other['source_sha256'] and own['object']['sha256']==other['object_sha256'] and own['imported_axioms']==other['imported_axioms']
assert not master['canonical_whole_project_pass'] and not master['p196_proved_or_disproved']
review={
 'schema':'p196-r62-physical-first-independent-prefix-acceptance-review-v1',
 'status':'ACTUAL_TWO_MODULE_TWO_ENDPOINT_PREFIX_ACCEPTED_WITH_FAILED_ENCLOSING_COHORT',
 'review_method':'Independent direct original ZIP/member, frozen byte, raw receipt/command/log and explicit public-type comparisons. No inspector import or invocation; no native proof rerun.',
 'producer':{'run_id':51689239710,'job_id':159783316770,'artifact_id':17809524373,'run_attempt':1,'release_commit':run['head_sha'],'held_checkpoint':pins['source_checkpoint_commit'],'workflow_id':467448764,'run_status':'completed','run_conclusion':'failure'},
 'original_artifact':meta(R/'original.zip'),'member_manifest':mr,'original_member_count':144,
 'all_original_members_exact':True,'all_122_frozen_files_exact':True,
 'original_master':meta(A/'receipt.json'),'original_released_pins':meta(A/'pins.json'),
 'original_provider_metadata':{n:meta(R/n) for n in ['run.json','jobs.json','artifacts.json','original_job.log']},
 'source_control':{'controller_sha256':master['runner_sha256'],'native_engine_sha256':master['reviewed_native_controller_sha256'],'held_pins_sha256':h((P/'pins.json').read_bytes()),'only_three_release_fields_changed':True,'original_pending_review_metadata_preserved':True,'resource_limits':limits,'whole_gate_wall_seconds':20400,'workflow_timeout_minutes':360},
 'accepted_prefix':accepted,'accepted_module_count':2,'accepted_endpoint_count_by_independent_review':2,
 'original_enclosing_master':{'status':master['status'],'accepted_endpoint_count':master['accepted_endpoint_count'],'all_target_endpoints_verified':master['all_target_endpoints_verified'],'error':master['error'],'phase':master['phase'],'dependency_bytes_unchanged_field_present':False,'final_global_postcheck_claimed':False},
 'failed_third_module':{'module':fm,'source':meta(fs),'module_receipt':meta(fr),'original_record':failed,'compile_log':logs[bad['label']],'diagnosis':'Lean type mismatch after simplification leaves 0 + clockOffset rotation. The failed source print reports sorryAx; that failed diagnostic is not an accepted endpoint.','emitted_object_present':False,'partial_object_present':False,'official_replay_requested':False,'imported_audit_requested':False,'accepted':False},
 'unattempted_fourth_module':{'module':mods[3],'source_present_only_in_frozen_packet':True,'candidate_source_or_object_emitted':False,'module_receipt_present':False,'native_stages_requested':False,'accepted':False},
 'native_counters':{'runtime_identity':1,'target_compilations':3,'target_replays':2,'imported_audits':2,'native_processes_started':8,'passed_target_stages':6,'failed_target_stages':1,'old_dependency_compilations':0,'old_dependency_replays':0,'all_recorded_children_reaped':True,'all_control_and_cleanup_error_lists_empty':True},
 'original_stage_records':steps,'original_stage_logs':logs,
 'runtime':{'original_record':master['runtime_reuse'],'identity_log':meta(A/'logs/runtime_identity.log'),'raw_runtime_provenance_hashes_match_pins':True},
 'dependency_reuse':{'selected_pairs':369,'total_source_nodes':373,'context_pairs':396,'groups':groups,'exact_metadata_dfs_matches':True,'original_reuse_record':reuse,'words_reuse_record':wr,'additional_reuse_record':additional,'per_module_postchecks_for_the_two_accepted_modules':True,'no_final_global_after_failure_postcheck_claim':True,'old_dependency_payloads_rehashed_locally':False,'no_raw_receipt_gap_or_old_audit_scope_relabeling':True},
 'root_actual_inspection':meta(R/'root_actual_inspection.json'),'root_prefix_findings_agree':True,
 'scope':{'only_first_two_exact_named_endpoints_accepted':True,'third_and_fourth_unaccepted':True,'whole_four_module_success':False,'canonical_whole_project_pass':False,'p196_proved_or_disproved':False,'actual196_application_proved':False,'canonical_replay_key_invented':False},
 'actions':{'inspector_reruns':0,'native_calls':0,'proof_reruns':0,'downloads':0,'polling':0,'remote_calls':0,'packet_or_original_artifact_edits':0},
 'concrete_conflicts':[]}
identity=write('independent_acceptance_review.json',review)
print(json.dumps({'review':identity,'member_manifest':mr,'accepted':[{'module':v['module'],'source':v['source'],'object':v['object'],'receipt':v['module_receipt']} for v in accepted],'master':meta(A/'receipt.json'),'outcome_preserved':'FAILED_WITH_ACCEPTED_PREFIX2','native_calls':0},indent=2))

