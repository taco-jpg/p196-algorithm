from pathlib import Path,PurePosixPath
import json,hashlib,zipfile,stat,datetime
ROOT=Path('/tmp/f86_row129_shared_artifact_51722965857')
ZIP=ROOT/'P196_Row129_Shared_Data_51722965857_Original_Artifact.zip'
EXPECTED='036ef9e36c7a40a255e2ac50da39b9ea1b1472585bdb373cf69c8f1c5f4da49f'
BOOT='6dee4b59f2cf66efd308d477c2a375c604ebe362'
BASE='63e9815ef3cc94f05d5914d9aa89c67533398ad1'
PREPARED='dfecb00e4e4aeeb7f168222f3bf53563568d9c79'
def emit(name,value):
 p=ROOT/name;p.parent.mkdir(parents=True,exist_ok=True)
 b=(json.dumps(value,indent=2,sort_keys=True)+'\n').encode()
 if p.exists():assert p.read_bytes()==b
 else:p.write_bytes(b)
 return {'path':name,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def main():
 assert ZIP.stat().st_size==176326647
 assert hashlib.file_digest(ZIP.open('rb'),'sha256').hexdigest()==EXPECTED
 cfg=json.loads((ROOT/'review_inputs/ACTIVATION.json').read_bytes())
 profile=json.loads((ROOT/'review_inputs/PROFILE.json').read_bytes())
 assert cfg['profile']['sha256']==hashlib.sha256((ROOT/'review_inputs/PROFILE.json').read_bytes()).hexdigest()
 with zipfile.ZipFile(ZIP) as z:
  records={}
  for info in z.infolist():
   name=info.filename;p=PurePosixPath(name)
   assert name and not p.is_absolute() and '..' not in p.parts and '\\' not in name and name not in records
   assert not stat.S_ISLNK(info.external_attr>>16) and not info.is_dir()
   h=hashlib.sha256();size=0
   with z.open(info) as f:
    for b in iter(lambda:f.read(1<<20),b''):h.update(b);size+=len(b)
   assert size==info.file_size
   records[name]={'path':name,'bytes':size,'sha256':h.hexdigest(),'zip_mode':stat.S_IMODE(info.external_attr>>16),'crc32':f'{info.CRC:08x}'}
  assert len(records)==8359
  inventory=emit('ZIP_INVENTORY.json',{'archive_sha256':EXPECTED,'all_member_crc_and_bytes_verified':True,'mode_observation':'ZIP Unix modes recorded; actual import preservation modes separately bound by runner receipts','files':records})
  def obj(n):return json.loads(z.read(n))
  def match(n,p):
   assert records[n]['bytes']==p['bytes'] and records[n]['sha256']==p['sha256'],n
  report=obj('round_0001/verification.json');ex=obj('round_0001/verification_exit.json');src=obj('round_0001/source_receipt.json')
  boot=obj('BOOTSTRAP.json');failed=obj('FAILURE.json');restore=obj('IMPORT_RESTORE.json')
  before=obj('ORIGINAL_ARTIFACT_BEFORE.json');after=obj('ORIGINAL_ARTIFACT_AFTER.json')
  assert src['bootstrap']==boot['bootstrap']==BOOT and src['base']==boot['base']==BASE
  assert src['commit']==report['source_commit']==ex['source_commit']==PREPARED
  assert src['tree']=='6e47d0bd8856bfbacea84dd84e66439bc3e3fad9'
  assert report['status']=='failed' and report['base']==BASE and report['mode']=='changed'
  assert report['errors']==['lake build failed']
  assert report['phases']['rules']['status']=='passed' and report['phases']['build']['status']=='failed'
  assert set(report['phases'])=={'rules','build'}
  assert ex['exit_code']==1 and ex['error'] is None and ex['timed_out'] is False and ex['termination_reason'] is None
  assert ex['retry_permitted'] is False and ex['lean_limits']=={'rss_bytes':8589934592,'wall_seconds':1200}
  assert ex['command']==['python3','tools/verify.py','--changed',BASE,'--report-json','/home/runner/work/_temp/f86-sparse-incremental/round_0001/verification.json']
  assert z.read('round_0001/verification_exit.json')==z.read('processes/official_verify/exit_receipt.json')
  match('processes/official_verify/output.log',{'bytes':ex['log_bytes'],'sha256':ex['log_sha256']})
  output=z.read('processes/official_verify/output.log').decode()
  assert 'simp made no progress' in output and 'Lean exited with code 1' in output
  tail=report['phases']['build']['diagnostic_tail']
  import re
  errors=re.findall(r'Pilot129\.lean:(\d+):2: simp made no progress',tail)
  assert list(map(int,errors))==list(range(45,322,6))
  assert 'Stack overflow detected' not in output+tail
  assert 'sorryAx' in tail
  assert 'ReadBindings.period_size : periodEntries.size = 1405' in tail
  assert 'ReadBindings.sourceLabel_eq' in tail and 'ReadBindings.targetLabel_eq' in tail and 'ReadBindings.periodValue_eq' in tail
  emit('DIAGNOSTIC_FACTS.json',{'actual_lean_exit':1,'official_exit':1,'module':'P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Pilot129','error':'simp made no progress','error_lines':list(map(int,errors)),'error_count':47,'failed_endpoint_output_contains_sorryAx':True,'stack_overflow_reported':False,'timed_out':ex['timed_out'],'termination_reason':ex['termination_reason'],'full_internal_Lake_output_available':ex['full_internal_Lake_output_available']})
  assert not any(n.startswith('accepted_objects/') for n in records)
  assert 'acceptance_receipt.json' not in records and 'COMPLETE.json' not in records
  assert set(report['requested_build_modules'])==set(profile['source_modules']) and len(report['requested_build_modules'])==7
  assert report['requested_audit_projects']==['Full684QuadCut2Pilot129'] and profile['module_count']==7 and profile['endpoint_count']==1
  assert report['verification_script_sha256']==cfg['policy']['tools/verify.py']['sha256']
  assert report['verification_support_sha256']=={'lean_source.py':cfg['policy']['tools/lean_source.py']['sha256']}
  assert report['toolchain']=='leanprover/lean4:v4.19.0'
  own_sources={}
  for module,row in profile['source_modules'].items():
   body=(ROOT/'review_inputs'/(row['path']+'.txt')).read_bytes()
   assert len(body)==row['bytes'] and hashlib.sha256(body).hexdigest()==row['sha256']==report['source_modules_sha256'][module]
   own_sources[module]={'path':row['path'],'bytes':len(body),'sha256':row['sha256']}
  assert after['unchanged'] is True and before['files']==after['files']
  assert len(before['files'])==8311
  for row in before['files']:match('original/'+row['path'],row)
  old=obj('original/accepted_objects/FILE_MANIFEST.json')
  match('original/accepted_objects/FILE_MANIFEST.json',cfg['upstream']['manifest'])
  assert restore['original_manifest_sha256']==records['original/accepted_objects/FILE_MANIFEST.json']['sha256']
  oldfiles={r['path']:r for r in old['files']}
  assert len(oldfiles)==old['file_count']==2772
  for rel,row in oldfiles.items():match('original/accepted_objects/'+rel,row)
  oldrows={r['module']:r for r in old['P196_import_closure']}
  assert len(oldrows)==345 and set(oldrows)==set(restore['preserved_modules'])==set(restore['keys'])
  ledger=obj('original/accepted_objects/lean/.lake/kernel-replay-ok.json')
  assert restore['ledger']==ledger and len(ledger)==237
  assert restore['ledger_sha256']==records['original/accepted_objects/lean/.lake/kernel-replay-ok.json']['sha256']
  assert restore['ledger_entries_created_or_modified'] is False and restore['new_build'] is False and restore['new_replay'] is False
  assert restore['original_export_modified'] is False and len(restore['required_modules'])==110
  keys={}
  for module,row in oldrows.items():
   rel='lean/.lake/build/lib/lean/'+module.replace('.','/')
   h=hashlib.sha256(report['toolchain'].encode())
   for suffix in ['.olean','.trace']:
    assert rel+suffix in oldfiles
    with z.open('original/accepted_objects/'+rel+suffix) as f:
     for b in iter(lambda:f.read(1<<20),b''):h.update(b)
   keys[module]=h.hexdigest()
   assert keys[module]==row['official_replay_key']==restore['keys'][module]
   assert row['source_sha256']==oldfiles[row['source']]['sha256']==report['source_modules_sha256'][module]
  for row in restore['files']:
   original=oldfiles[row['path']]
   assert all(row[k]==original[k] for k in ['bytes','sha256','mode'])
  compared=obj('IMPORT_COMPARE_AFTER.json')
  assert compared=={'after_official_verification':True,'new_ledger_modules':[],'old_import_modules':345,'old_ledger_entries':237,'status':'OLD_IMPORT_BYTES_MODES_AND_KEYS_UNCHANGED'}
  assert failed['identical_retry_authorized'] is False
  binding=[p for p in ex['lean_processes'] if any(str(a).endswith('/ReadBindings.lean') for a in p['command'])]
  assert len(binding)==1
  pilot=[p for p in ex['lean_processes'] if any(str(a).endswith('/Pilot129.lean') for a in p['command'])]
  assert len(pilot)==1
  observed_modules=[next(a.rsplit('/',1)[-1] for a in p['command'] if str(a).endswith('.lean')) for p in ex['lean_processes']]
  selected=[n for n in records if not n.startswith('original/')]
  selected+=['original/accepted_objects/FILE_MANIFEST.json','original/accepted_objects/lean/.lake/kernel-replay-ok.json']
  extraction={}
  for name in selected:
   body=z.read(name);p=ROOT/'exact_members'/name;p.parent.mkdir(parents=True,exist_ok=True)
   if p.exists():assert p.read_bytes()==body
   else:p.write_bytes(body)
   extraction[name]=records[name]
  extracted=emit('EXTRACTED_METADATA.json',{'status':'EXACT_SELECTED_ORIGINAL_MEMBERS','archive_sha256':EXPECTED,'files':extraction})
  summary={'status':'PASS_ORIGINAL_FAILURE_EVIDENCE_AUTHENTICATION','run_id':51722965857,'job_id':159893784486,'artifact_id':17823732732,'bootstrap':BOOT,'prepared_source':PREPARED,'prepared_tree':src['tree'],'base':BASE,'archive_sha256':EXPECTED,'archive_bytes':176326647,'inventory':inventory,'selected_extraction':extracted,'own_sources':own_sources,'original_report_status':'failed','actual_Lean_exit':1,'actual_diagnostic':'simp made no progress','exact_error_lines':list(map(int,errors)),'exact_error_count':47,'official_exit':ex['exit_code'],'official_elapsed_seconds':ex['elapsed_seconds'],'official_command':ex['command'],'failing_module':'P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Pilot129','readbindings_observed_wall_seconds':binding[0]['observed_wall_seconds'],'readbindings_peak_rss_bytes':binding[0]['peak_rss_bytes'],'pilot_observed_wall_seconds':pilot[0]['observed_wall_seconds'],'pilot_peak_rss_bytes':pilot[0]['peak_rss_bytes'],'observed_group_peak_rss_bytes':ex['observed_group_peak_rss_bytes'],'timed_out':False,'termination_reason':None,'old_import_modules':345,'required_old_import_modules':110,'old_ledger_entries':237,'old_ledger_new_entries':[],'original_8311_upstream_members_unchanged':True,'observed_lean_process_modules_not_a_complete_compile_census':observed_modules,'ReadBindings_later_check_markers_and_axiom_prints_present':True,'Pilot129_compile_reached':True,'failed_endpoint_output_contains_sorryAx_unaccepted':True,'kernel_replay_phase_reached':False,'axiom_audit_phase_reached':False,'new_selected_acceptance':False,'new_export_created':False,'full_internal_Lake_output_available':ex['full_internal_Lake_output_available'],'original_stack_limit_not_attested':True,'script_executed_retained_sources':False,'audit_role':'collector authentication, not independent review','new_Lean_or_native_execution':False,'artifact_acquisition_count':1,'identical_retry_authorized':False,'P196_resolved':False,'receipt_pins':{n:records[n] for n in ['FAILURE.json','BOOTSTRAP.json','round_0001/verification.json','round_0001/verification_exit.json','round_0001/source_receipt.json','round_0001/checked_source.bundle','processes/official_verify/output.log','IMPORT_RESTORE.json','IMPORT_COMPARE_AFTER.json','ORIGINAL_ARTIFACT_AFTER.json']}}
  summary['seven_selected_targets']=list(profile['source_modules'])
  summary['original_345_object_keys_recomputed']=True
  summary['old_mode_evidence']='original before/after and restore-file mode records compare exactly; ZIP modes are separately recorded'
  summary['prepared_source_receipt_status']=src['status']
  print(json.dumps(emit('ACTUAL_FAILURE_AUDIT.json',summary)))
  print(json.dumps({k:summary[k] for k in ['status','actual_Lean_exit','official_exit','official_elapsed_seconds','old_import_modules','old_ledger_entries','new_selected_acceptance']}))
if __name__=='__main__':main()

