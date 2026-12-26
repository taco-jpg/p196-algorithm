#!/usr/bin/env python3
"""Authenticate the original failed run without executing any Lean/controller code."""
import base64, hashlib, json, os, re, shutil, stat, zipfile, zlib
from pathlib import Path
P=Path('/home/agent/root_five_nine38_original_51875475520')
FINAL=Path('/home/agent/root_five_nine38_activation/packet')
O=Path('/home/agent/root_five_nine38_failure_custody/packet')
N='r64-five-nine-eighth-first-native';B='r64-five-nine-eighth-first-bootstrap'
H='554e5fdd6ab0c5088d0e585ab866c14963d51b3c'
CHECKS=[]
def ck(n,v):
 CHECKS.append({'check':n,'pass':bool(v)})
 if not v:raise AssertionError(n)
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def jb(v):return (json.dumps(v,indent=2)+'\n').encode()
def rd(n):return (P/'original'/n).read_bytes()
def jo(n):return json.loads(rd(n))
def spec(b):return {'bytes':len(b),'sha256':sha(b),'git_blob_sha1':git(b)}
def runtime(v,label):
 ck(label+' full5151 original status',v['status']=='passed' and v['declared_records']==5145 and v['actual_entries']==5151 and len(v['hydrator_parent_directories'])==6)
 ck(label+' exact runtime records',v['manifest_sha256']=='7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9' and v['expected_records_sha256']==v['actual_records_sha256']=='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229' and not v['missing'] and not v['extra'] and not v['changed'])
def guards(v,label):
 ck(label+' accepted38 and no object/link failures',v['status']=='passed' and v['accepted_import_count']==38 and v['actual_link_count']==38 and v['new_object_hashes']=={} and not v['failures'] and not v['mode_failures'])
 for k,c in [('restored_objects',38),('original35_objects',35),('original36_objects',36),('original37_objects',37)]:ck(label+' '+k,v[k]=={'status':'passed','count':c})
 runtime(v['runtime'],label)
def run():
 meta=json.loads((P/'ORIGINAL_METADATA.json').read_text());lib=json.loads((P/'LIBRARY_RECEIPT.json').read_text());mr=json.loads((P/'MATERIALIZED_METADATA.json').read_text())
 outer=P/lib['file_name'];ob=outer.read_bytes();inner=P/(N+'-evidence.zip');ib=inner.read_bytes()
 ck('outer exact provider original',spec(ob)['bytes']==18940265 and sha(ob)=='b012b5ee165972c7c6a86d20a82c05ea58972d9be6312a4d3d77604cb24b8c86')
 ck('inner exact original',len(ib)==19261376 and sha(ib)=='477105d7cf98851244e7493805ef8382121cce6a931bc25f49e75acc1d527780')
 ck('Library exact saved0',lib['library_file_id']=='libfile_66f014fcbfb48191be77367d5dd37d88' and lib['current_version_number']==0 and lib['file_size_bytes']==len(ob) and os.getxattr(outer,'user.library-file-version')==b'0' and os.getxattr(outer,'user.library-file-id').decode()==lib['library_file_id'])
 ck('exact terminal source identity',meta['run']['id']==51875475520 and meta['run']['head_sha']==H and meta['run']['run_attempt']==1 and meta['run']['status']=='completed' and meta['run']['conclusion']=='failure' and meta['original_job_id']==160382302071)
 ck('original acquisition exactly once',meta['original_log_requests']==meta['original_artifact_requests']==1)
 log=(P/'ORIGINAL_JOB.log').read_bytes();pieces=sorted((P/'log_parts').glob('*.json'));joined=''.join(json.loads(x.read_text()) for x in pieces).encode()
 ck('complete original ten log parts',len(pieces)==10 and joined==log and len(log)==489317 and sha(log)=='8fb8b3ad5973a2dc038318bbaa81a47981ef5a267ecd76919c068e627df6afda')
 with zipfile.ZipFile(outer) as z:ck('outer single exact inner CRC',len(z.infolist())==1 and z.testzip() is None and z.read(z.namelist()[0])==ib)
 manifest_name=N+'-export-manifest.json';m=jo(manifest_name);members={}
 with zipfile.ZipFile(inner) as z:
  ck('all1043 ZIP members unique and CRC-valid',len(z.infolist())==len(set(z.namelist()))==1043 and z.testzip() is None)
  for info in z.infolist():
   raw=z.read(info);ck('original member '+info.filename,rd(info.filename)==raw and not info.is_dir() and stat.S_IFMT(info.external_attr>>16) in (0,stat.S_IFREG) and zlib.crc32(raw)&0xffffffff==info.CRC)
   members[info.filename]={**spec(raw),'original_mode':stat.S_IMODE(info.external_attr>>16),'crc32':format(info.CRC,'08x')}
 ck('complete1042 export payloads and no omissions',len(m['members'])==1042 and set(members)==set(m['members'])|{manifest_name} and m['omitted_regular_files']==[] and m['job_status']=='failure')
 for n,v in m['members'].items():ck('manifest whole original '+n,{k:members[n][k] for k in ['bytes','sha256']}==v)
 pins=jo(B+'/gate_pins.json');fp=json.loads((FINAL/'gate_pins.json').read_text())
 ck('exact final active pins',pins==fp and pins['enabled'] is True and pins['activation_blockers']==[])
 fl={str(x.relative_to(FINAL)):x for x in FINAL.rglob('*') if x.is_file()};archived={n[len(B)+1:] for n in members if n.startswith(B+'/')}
 ck('all855 actual bootstrap bodies present',len(fl)==len(archived)==855 and set(fl)==archived)
 for n,p in fl.items():ck('exact original bootstrap '+n,p.read_bytes()==rd(B+'/'+n) and (n=='gate_pins.json' or sha(rd(B+'/'+n))==pins['files'][n]))
 review=jo(B+'/INDEPENDENT_CONTROL_REVIEW.json');ck('genuine full control review',review['status']=='PASS_FIVE_NINE_EIGHTH_FIRST38_SOURCE_CONTROL_REVIEW_INACTIVE' and review['static_verification']['check_count']==4480 and review['approved_immutable_input_sha256']=={k:v for k,v in pins['files'].items() if k!='INDEPENDENT_CONTROL_REVIEW.json'})
 r=jo(N+'/evidence/run.json');ck('failed one new compilation only',r['status']=='failed' and r['source_commit']==H and r['native_processes_started']==r['native_launch_attempts']==1 and len(r['stages'])==1 and r['targets']==[] and r['pins_sha256']==sha(rd(B+'/gate_pins.json')))
 ck('exact38/1/1/3 planned scope',r['scope']=={'accepted_inputs':38,'new_modules':1,'new_endpoints':1,'native_stages':3})
 ck('no old executions or canonical changes',all(r[k]==0 for k in ['old_source_compilations','old_replays','canonical_key_updates','old_seventh_source_compilations','old_seventh_replays','old_middle_source_compilations','old_middle_replays','old_five_nine_source_compilations','old_five_nine_replays']) and r['canonical_activation'] is False)
 row=r['stages'][0];t=pins['targets'][0];short=t['module'].split('.')[-1];cl=rd(N+'/evidence/'+row['log'])
 ck('exact original compile failure',row['module']==t['module'] and row['stage']=='compile' and row['status']=='failed' and row['returncode']==-6 and row['seconds']==5.682607883999999 and cl==b'\nStack overflow detected. Aborting.\n' and len(cl)==36 and row['log_sha256']==sha(cl)=='1d585ca2457f796085080a27322dcd6d72331a0c7c93241d4a9ac6067ede21bd')
 flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false'];expected=['/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean',*flags,'-o','/home/runner/work/_temp/'+N+'/objects/'+t['module'].replace('.','/')+'.olean',t['module'].replace('.','/')+'.lean']
 ck('actual original unchanged command and cwd',row['command']==expected and row['cwd']=='/home/runner/work/_temp/'+N+'/lean')
 source_name=N+'/lean/'+t['module'].replace('.','/')+'.lean';audit_name=N+'/lean/Audits/'+short+'.lean'
 ck('new original source/audit exact',rd(source_name)==rd(B+'/'+t['source_file']) and sha(rd(source_name))==t['source_sha256'] and len(rd(source_name))==20270 and rd(audit_name)==rd(B+'/'+t['audit_file']) and sha(rd(audit_name))==t['audit_sha256'] and len(rd(audit_name))==2197)
 guards(row['postcheck'],'stage');guards(r['latest_postcheck'],'latest');runtime(r['runtime_inventory_before_native'],'before');runtime(r['failure_runtime_postcheck'],'failure')
 ck('failure all object roots still unchanged',r['failure_postcheck']['status']=='passed' and r['failure_postcheck']['new_object_hashes']=={} and not r['failure_postcheck']['failures'] and all(r[k]['status']=='passed' for k in ['failure_import_modes','failure_original35_modes','failure_original36_modes','failure_original37_modes']))
 newobj=N+'/objects/'+t['module'].replace('.','/')+'.olean';ck('no new partial object or replay/audit log',newobj not in members and not (P/'original'/newobj).exists() and not any(n.endswith('/'+short+'.official_replay.log') or n.endswith('/'+short+'.imported_audit.log') for n in members))
 manifest=jo(B+'/accepted_imports.json');intake=jo(N+'/evidence/imports/intake.json');by={x['module']:x for x in manifest['imports']};ir={x['module']:x for x in intake['modules']}
 ck('exact38 successful current physical intake',intake['status']=='passed' and len(ir)==38 and set(ir)==set(by) and intake['native_commands_run']==intake['old_source_compilations']==intake['old_replays']==intake['seventh_compilations']==intake['seventh_replays']==0 and intake['object_snapshot']==r['accepted_import_snapshot'] and r['intake_sha256']==sha(rd(N+'/evidence/imports/intake.json')))
 for name,v in by.items():
  rel=name.replace('.','/');ck('exact current accepted input '+name,ir[name]['source_sha256']==v['source']['sha256'] and ir[name]['object_sha256']==v['object']['sha256'] and sha(rd(N+'/evidence/imports/'+rel+'.lean'))==v['source']['sha256'] and r['accepted_import_snapshot'][rel+'.olean']==v['object']['sha256'])
 ck('original35/36/37 physical snapshots retained',all(len(r['original'+str(c)+'_import_snapshot'])==c and intake['original'+str(c)+'_object_snapshot']==r['original'+str(c)+'_import_snapshot'] for c in [35,36,37]))
 ck('historical runtime unknowns preserved',r['original_compiler_binary_sha256'] is None and r['original_full_std_inventory'] is None and r['original_unknown_runtime_fields_preserved'] is True)
 frames=[]
 for line in log.decode().splitlines():
  match=re.search(r'P196_EVIDENCE_JSON (\{.*\})$',line)
  if match:frames.append(json.loads(match.group(1)))
 files={x['path']:x for x in frames if x['kind']=='file'};chunks={n:[] for n in files};completes=[x for x in frames if x['kind']=='complete']
 for x in frames:
  if x['kind']=='chunk':chunks[x['path']].append(x)
 ck('one complete byte projection',len(completes)==1 and completes[0]['transport_complete'] is True and completes[0]['native_acceptance_claimed'] is False and completes[0]['native_proof_processes']==0)
 for n,f in files.items():
  cs=sorted(chunks[n],key=lambda x:x['index']);ck('all projection chunks '+n,len(cs)==f['chunks'] and [x['index'] for x in cs]==list(range(f['chunks'])))
  bs=[]
  for x in cs:
   b=base64.b64decode(x['base64'],validate=True);ck('projection chunk '+n+'/'+str(x['index']),len(b)==x['bytes'] and sha(b)==x['sha256']);bs.append(b)
  b=b''.join(bs);ck('projection equals original '+n,b==rd(n) and len(b)==f['bytes'] and sha(b)==f['sha256'] and f['original_zip_mode']==members[n]['original_mode'])
 comp=completes[0];ck('exact original inner binding in projection',comp['original_inner_archive']=={'bytes':len(ib),'sha256':sha(ib)})
 ck('projection omissions actual only',len(comp['expected_paths'])==9 and {x['path'] for x in comp['missing_files']}==set(comp['expected_paths'])-set(files) and all(n not in members for n in set(comp['expected_paths'])-set(files)))
 O.mkdir(parents=True,exist_ok=True)
 selected=['ORIGINAL_METADATA.json','ORIGINAL_JOB.log','LIBRARY_RECEIPT.json','MATERIALIZED_METADATA.json']
 for n in selected:shutil.copy2(P/n,O/n)
 originals=[B+'.log',N+'-controller.log',manifest_name,source_name,audit_name,N+'/evidence/run.json',N+'/evidence/'+row['log'],N+'/evidence/imports/intake.json',N+'/evidence/imports/original37/intake.json',N+'/evidence/imports/original37/original36/intake.json',N+'/evidence/imports/original37/original36/original35/intake.json','runtime-evidence/runtime_manifest.json','runtime-evidence/export_receipt.json','runtime-evidence/job_outcomes.json']
 originals += [x.name for x in (P/'original').glob('r64-five-nine-eighth-first-runtime*') if x.is_file()]
 for n in originals:
  src=P/'original'/n
  ck('selected actual original '+n,src.is_file())
  dst=O/'original'/n;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(src,dst)
 outcome={'schema':1,'status':'FAILED_NEW_SOURCE_STACK_OVERFLOW_NO_ACCEPTANCE','P196':'UNDECIDED','original':{'run':51875475520,'job':160382302071,'attempt':1,'head':H,'artifact':17883372296},'scope':r['scope'],'stage':row,'compile_log':{'text':cl.decode(),**spec(cl)},'source':spec(rd(source_name)),'audit':spec(rd(audit_name)),'faulting_theorem':'UNKNOWN','new_object':None,'official_replay_started':False,'imported_audit_started':False,'all_original_input_and_runtime_guards_pass':True,'original_input_counts':[38,37,36,35],'runtime_entries':5151,'old_native_stages':0,'new_keys':0,'library_file_id':lib['library_file_id'],'library_version':0,'outer':spec(ob),'inner':spec(ib),'job_log':spec(log),'zip_members':1043,'manifest_payloads':1042,'bootstrap_bodies':855,'omitted_regular_files':[],'original_log_requests':1,'original_artifact_requests':1,'projection':{'frames':len(frames),'files':len(files),'chunks':sum(len(x) for x in chunks.values()),'actual_missing':comp['missing_files']},'verification':{'checks':len(CHECKS),'all_pass':True},'qualification':'This failed compilation establishes no new theorem. The stack-overflow message does not identify the declaration. Full retained source/audit are intended contracts, not executed audit results.'}
 (O/'OUTCOME.json').write_bytes(jb(outcome));(O/'INDEPENDENT_FAILURE_REVIEW.json').write_bytes(jb({'schema':1,'status':'PASS_COMPLETE_ORIGINAL_FAILURE_CUSTODY','reviewer':'root64','independence':'Root collected this original and previously reviewed the source and current controls, but did not author the original source or current controls. This is data-only failure authentication.','original':outcome['original'],'verified_scope':outcome['scope'],'findings':{'all_original_checks_pass':True,'precise_hotspot':'UNKNOWN','new_theorem_acceptance':False,'original_provider_acquisitions_by_collector':{'log':1,'artifact':1},'additional_acquisitions_or_native_execution':0,'no_partial_object':True,'full_original_four_roots_and5151_runtime_pass':True,'historical_nulls_and_original_modes_preserved':True,'source_type':{'original_binders':19,'original_premises':16,'audit_executed':False}},'checks':len(CHECKS),'limitations':[outcome['qualification'],'Runtime and object guards authenticate original-run records; no new runtime replay was performed.','The sealed ZIP in Library0 is the complete original. Published selected evidence bodies retain exact original bytes; all855 bootstrap bodies already belong to the immutable native head.']}))
 (O/'INDEPENDENT_BINDINGS.json').write_bytes(jb({'schema':1,'checks':CHECKS,'archive_members':members,'projection_files':files,'projection_complete':comp,'selected_originals':originals,'no_native_or_archived_script_execution':True}))
 shutil.copy2(__file__,O/'verify_original.py')
 rows={str(x.relative_to(O)):spec(x.read_bytes()) for x in O.rglob('*') if x.is_file()};(O/'PUBLICATION_BINDINGS.json').write_bytes(jb({'schema':1,'files':rows,'excluded_self':'PUBLICATION_BINDINGS.json','source_head':H,'new_Lean_acceptance':False}))
 print(json.dumps({'status':'PASS','checks':len(CHECKS),'files':len(rows)+1,'bytes':sum(x.stat().st_size for x in O.rglob('*') if x.is_file()),'outcome':outcome,'output':str(O)},indent=2))
if __name__=='__main__':
 try:run()
 except Exception as e:
  O.parent.mkdir(parents=True,exist_ok=True);(O.parent/'REVIEW_ATTEMPT_FAILURE.json').write_bytes(jb({'error_type':type(e).__name__,'error':str(e),'checks':CHECKS,'original_unchanged':True,'native_processes':0}));raise
