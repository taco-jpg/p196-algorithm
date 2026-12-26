#!/usr/bin/env python3
"""Independent original prefix5 review, reusing the exact approved controller."""
import argparse,hashlib,json,re
from pathlib import Path,PurePosixPath
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def core(d):return {k:d[k] for k in ('bytes','sha256','git_blob')}
def short(d):return {k:d[k] for k in ('bytes','sha256')}
def dumps(x):return (json.dumps(x,ensure_ascii=False,indent=2)+'\n').encode()
def textpin(s):return pin(s.encode())
def tree_hash(files):
 root={}
 for path,v in files.items():
  node=root
  for name in path.split('/')[:-1]:node=node.setdefault(name,{})
  node[path.split('/')[-1]]=v['git_blob']
 def rec(node):
  raw=b''.join((('40000' if isinstance(v,dict) else '100644')+' '+n+'\0').encode()+bytes.fromhex(rec(v) if isinstance(v,dict) else v) for n,v in sorted(node.items(),key=lambda kv:kv[0]+('/' if isinstance(kv[1],dict) else '')))
  return hashlib.sha1(b'tree '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
 return rec(root)
def review(raw):
 x=json.loads(raw);files=x['files'];blobs=x['text_blobs'];checks=[]
 def ok(name,test,evidence=None):
  row={'name':name,'passed':bool(test)}
  if evidence is not None:row['evidence']=evidence
  checks.append(row)
  if not test:raise AssertionError(name)
 def text(path):return blobs[files[path]['text_blob']]
 def js(path):return json.loads(text(path))
 def authority(name):return json.loads(x['authorities'][name]['content'])
 original=x['original_archive'];ok('Exact already-held original ZIP',original['pin']['bytes']==26130249 and original['pin']['sha256']=='98afee39e8b9b0f3b85b05f13b8988b2687ac537793b0ab778781229f20f1100' and original['original_provider_acquisitions_this_review']==0)
 ok('Whole360 original files CRC checked',original['members']==len(files)==360 and original['all_crc_read'] is True)
 for sha,body in blobs.items():ok('Full distinct original text '+sha,textpin(body)['git_blob']==sha)
 for name,v in files.items():
  ok('Safe complete original member '+name,not PurePosixPath(name).is_absolute() and '..' not in PurePosixPath(name).parts and '\\' not in name and v['whole_crc_read'] is True)
  ok('Archive versus actual extracted whole bytes '+name,v['pin']==v['actual_extracted_pin'],v['pin'])
  if 'text_blob' in v:ok('Original text binding '+name,textpin(text(name))==v['pin'])
 for name,v in x['authorities'].items():ok('Raw existing authority '+name,textpin(v['content'])==core(v),core(v))
 rv=authority('independent_controller_review');act=authority('root_activation');extract=authority('root_original_extraction');library=authority('original_library_receipt')
 ok('Prior independent complete controller authority',x['authorities']['independent_controller_review']['git_blob']=='67e18923157053c942ef9265cc3b2ee844bb90e5' and rv['check_count']==len(rv['checks'])==1547 and all(v['result']=='PASS' for v in rv['checks']))
 ok('Exact original Root extraction receipt',extract['archive_bytes']==original['pin']['bytes'] and extract['archive_sha256']==original['pin']['sha256'] and extract['entries']==extract['files']==360 and extract['zip_crc_all_read'] is True)
 em={v['path']:v for v in extract['files_manifest']};ok('Root complete original path set',set(em)==set(files))
 for name,v in em.items():ok('Root versus independent extracted pin '+name,core(v)==files[name]['pin'] and v['crc32']==files[name]['crc32'])
 ok('Original Library archive preserved',library['library_file_id']=='libfile_1733c14ddb888191baa369ebd0cdf7a3' and library['current_version_number']==0 and library['file_size_bytes']==26130249)
 frozen='r91-mirrored-boundary-six-r1-prepare/frozen-payload/';packet='r91-mirrored-boundary-six-r1-prepare/packet/';run='r91-mirrored-boundary-six-r1-run/';preflight='r91-mirrored-boundary-six-r1-preflight/'
 payload={n[len(frozen):]:v['pin'] for n,v in files.items() if n.startswith(frozen)}
 ok('Actual139 payload tree equals independently reviewed tree',len(payload)==139 and tree_hash(payload)==rv['payload']['tree']=='3dadc0c307b310c762979c48784b877e744aaeb2',{'tree':tree_hash(payload),'leaves':len(payload)})
 cr=text(packet+'control.json');control=json.loads(cr);run_control=js(run+'control.json');pre_control=js(preflight+'control.json');cp=textpin(cr)
 ok('Exact raw approved prepared control',cp==rv['prepared_control'] and cp['bytes']==93318 and cp['sha256']=='3d6a248ced1584cb0fb47a5dc5d987eec624b2d321b4c601ddb2366267cbd863')
 ok('Exported controls have identical JSON values',control==run_control==pre_control)
 ok('UTF-8 versus ASCII-escaped byte distinction preserved',files[run+'control.json']['pin']['sha256']=='35b9c4a719c8bc49629ca7721eff6a6ba3e008907f7c9d234cf1e4364383604d' and files[run+'control.json']['pin']==files[preflight+'control.json']['pin'] and files[run+'control.json']['pin']!=cp)
 ok('Exact approved prepared member map',control['files']==rv['prepared_file_pins'])
 ok('Exact actual prepared member set',{n[len(packet):] for n in files if n.startswith(packet)}==set(control['files'])|{'control.json'})
 for name,v in control['files'].items():ok('Actual original prepared member '+name,short(files[packet+name]['pin'])==v)
 manifest=js(frozen+'payload_manifest.json');ok('Actual frozen manifest raw pin',files[frozen+'payload_manifest.json']['pin']==rv['manifest'])
 ok('No old native declared by control',control['dependency_compilations']==control['dependency_replays']==0 and len(control['dependencies'])==5 and len(control['modules'])==6)
 outcomes=js('r91-mirrored-boundary-six-r1-job-outcomes.json');aggregate=js(run+'result.json');pre_result=js(preflight+'result.json');hydrate=js('r91-mirrored-boundary-six-r1-runtime-receipt.json')
 ok('Root activated exact original candidate',act['candidate']==aggregate['source_commit']==outcomes['source_commit']=='3d64c5d2ce6a72b7414b5fc19d073171d0910d22')
 ok('Exact original workflow run and attempt',aggregate['workflow_run']==outcomes['workflow_run']=='52008309224' and outcomes['workflow_attempt']=='1' and outcomes['branch']==act['branch']=='research/serotine91-mirrored-boundary-six-r1-verify-20261224')
 ok('Actual job outcomes preserve native failure',outcomes['outcomes']=={'PREPARE_OUTCOME':'success','RUNTIME_OUTCOME':'success','NATIVE_OUTCOME':'failure'} and outcomes['canonical_acceptance_claimed'] is False and outcomes['publisher_executed'] is False)
 ok('Preflight no native or acceptance',pre_result['status']=='PREPARED_ONLY' and pre_result['native_processes']==0)
 ok('Original runtime hydration exact accepted pins',hydrate['status']=='EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH' and hydrate['artifact_id']==17786433755 and hydrate['manifest_sha256']==control['runtime']['manifest_sha256'] and hydrate['export_receipt_sha256']==control['runtime']['export_receipt_sha256'])
 for k in ['native_processes_launched','runtime_builds','p196_compilations','p196_replays','proof_acceptance_credit']:ok('Runtime no proof credit '+k,hydrate[k]==0)
 ok('Same accepted runtime toolchain',control['toolchain']=='leanprover/lean4:v4.19.0' and control['checker_commit']=='e11f65c651edd58d68ba260015d2bfde5102cd7f' and control['runtime']['lean_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023' and control['runtime']['checker_sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9')
 source_validation=js(packet+'provenance/SOURCE_VALIDATION.json');contexts=js(packet+'provenance/ACCEPTED_CONTEXT_VALIDATION.json');copies=js(packet+'provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json')
 ok('Actual source authority validation equals approved validation',source_validation==rv['source_validation'])
 ok('Actual complete old original contexts equal approved validation',contexts==rv['accepted_context_validation'])
 ok('Actual original copy receipt equals approved descriptor',copies==rv['expected_copy_receipt']['value'])
 ok('Semantic versus validation-only imports unchanged',copies['semantic_old_modules']==contexts['semantic_old_modules']==rv['semantic_old_modules']==list(control['dependencies']) and contexts['validation_only_modules']==rv['validation_only_modules'])
 ok('Copy-only old5 and complete11 file receipt',copies['copied_file_count']==len(copies['files'])==11 and len(copies['semantic_old_modules'])==5 and copies['native_processes']==copies['dependency_compilations']==copies['dependency_replays']==copies['provider_original_requests']==0)
 for row in copies['files']:
  name=row['module'];suffix=row['suffix'];rel='work/'+name.replace('.','/')+suffix
  for loc in [packet,preflight,run]:ok('Actual original old copy '+loc+rel,files[loc+rel]['pin']==core(row),core(row))
  key={'.lean':'source_sha256','.olean':'object_sha256','.trace':'trace_sha256'}[suffix]
  ok('Accepted old descriptor binding '+name+suffix,control['dependencies'][name][key]==row['sha256'])
 for k in ['native_processes','dependency_compilations','dependency_replays','provider_original_requests']:ok('Original context no new old work '+k,contexts[k]==0)
 for name in ['paired_terminal_gate.py','successor_gate.py','lean_source.py','consumer_runtime_hydrate.py']:
  ok('Actual executed reviewed engine/helper '+name,files[packet+name]['pin']==files[frozen+name]['pin'])
 compiler='/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean';checker='/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker';work='/home/runner/work/_temp/r91-mirrored-boundary-six-r1-run/work';out=work[:-5]
 driver_pin=files[packet+'paired_terminal_gate.py']['pin'];allowed={'propext','Classical.choice','Quot.sound'}
 modules=[];endpoints=[];stages=[];prior=[];fulltable=rv['full_endpoint_table'];tables_by_module={m['module']:[v for v in fulltable if v['module']==m['module']] for m in control['modules']}
 names=[m['module'] for m in control['modules']]
 ok('Six exact original targets in fixed order',names==pre_result['modules'] and [len(m['endpoints']) for m in control['modules']]==[2,3,2,3,2,3])
 ok('Five complete accepted entries only in failed aggregate',len(aggregate['accepted_modules'])==5 and [v['module'] for v in aggregate['accepted_modules']]==names[:5])
 for i,row in enumerate(control['modules']):
  name=row['module'];rel=name.replace('.','/');sourcepath=run+'work/'+rel+'.lean';source=text(sourcepath);auditpath=packet+row['audit_path'];audit=text(auditpath);sp=files[sourcepath]['pin'];ap=files[auditpath]['pin'];sv=source_validation['modules'][i]
  ok('Original source at prepared/preflight/run '+name,sp==files[packet+'work/'+rel+'.lean']['pin']==files[preflight+'work/'+rel+'.lean']['pin']==sv['source'] and short(sp)=={'bytes':row['source_bytes'],'sha256':row['source_sha256']})
  ok('Original audit current source authority '+name,ap==sv['audit'] and short(ap)=={'bytes':row['audit_bytes'],'sha256':row['audit_sha256']})
  origin=row['source_origin'];ok('Source authority packet/source/audit/review binding '+name,sp['git_blob']==origin['source_blob'] and ap['git_blob']==origin['audit_blob'] and sv['packet']=={'bytes':origin['packet_bytes'],'sha256':origin['packet_sha256'],'git_blob':origin['packet_blob']} and sv['review_blobs']==origin['review_blobs'])
  ok('Actual literal imports unchanged '+name,re.findall(r'^import\s+(\S+)\s*$',source,re.M)==row['imports'])
  ok('Source-local strict options retained '+name,all(v in source for v in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']))
  ok('New objects absent in prepared and preflight trees '+name,packet+'work/'+rel+'.olean' not in files and preflight+'work/'+rel+'.olean' not in files)
  ok('Exact batched full audit layout '+name,row['audit_layout']=='batched' and row['audit_query_order']=='examples_then_queries' and audit==row['audit_header']+'\n'.join(row['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in row['endpoints']))
  oldtable=tables_by_module[name];ok('Every full intended type retained '+name,[v['endpoint'] for v in oldtable]==row['endpoints'] and [v['type_example'] for v in oldtable]==row['type_examples'] and len(oldtable)==sv['full_endpoint_count'])
  for et in oldtable:ok('Literal full-type raw pin '+et['endpoint'],textpin(et['type_example'])==et['type_pin'])
  mp=run+'modules/'+('%02d-'%i)+name.split('.')[-1]+'/';result=js(mp+'result.json');reuse=js(mp+'evidence/dependency-reuse.json')
  ok('Original per-module control value '+name,js(mp+'evidence/control.json')==row)
  ok('Full audit actually submitted unchanged '+name,files[mp+'ImportedAudit.lean']['pin']==ap)
  ok('Original old and successful prefix context '+name,reuse=={'original_dependencies':control['dependencies'],'accepted_prior_targets':prior.copy(),'dependency_compilations':0,'dependency_replays':0})
  if i==5:continue
  objpath=run+'work/'+rel+'.olean';op=files[objpath]['pin'];rp=files[mp+'result.json']['pin']
  ok('Complete original success scope '+name,result['status']=='STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS' and result['native_processes']==3 and result['dependency_compilations']==result['dependency_replays']==0 and result['module']==name)
  ok('Result candidate/control/driver/source/audit/object binding '+name,result['source_commit']==act['candidate'] and result['workflow_run']=='52008309224' and result['control_sha256']==cp['sha256'] and result['driver_sha256']==driver_pin['sha256'] and result['source_sha256']==sp['sha256'] and result['audit_sha256']==ap['sha256'] and result['object_sha256']==op['sha256'] and result['object_bytes']==op['bytes'])
  ok('Original source review provenance exact '+name,result['original_source_commit']==row['original_source_commit'] and result['original_source_packet_blob']==origin['packet_blob'] and result['independent_source_review_blob']==origin['review_blob'] and result['independent_source_review_blobs']==origin['review_blobs'])
  ok('Result complete intended endpoint types '+name,result['endpoints']==row['endpoints'] and result['explicit_type_examples']==row['type_examples'] and result['full_type_examples']==len(row['type_examples']))
  ok('Only compile then same-object replay then full audit '+name,[v['stage'] for v in result['records']]==['compile','replay','audit'])
  expected_commands={'compile':[compiler,'-DwarningAsError=true','-j1','-o',work+'/'+rel+'.olean',work+'/'+rel+'.lean'],'replay':[checker,'-v',name],'audit':[compiler,'-DwarningAsError=true','-j1',out+'/modules/'+('%02d-'%i)+name.split('.')[-1]+'/ImportedAudit.lean']}
  for record in result['records']:
   stage=record['stage'];receipt=mp+'evidence/'+stage+'.json';log=mp+'evidence/'+stage+'.log';rpin=files[receipt]['pin'];lpin=files[log]['pin']
   ok('Actual standalone original receipt '+name+' '+stage,js(receipt)==record)
   ok('Exact original stage command '+name+' '+stage,record['command']==expected_commands[stage],record['command'])
   ok('Original stage successful and bounded '+name+' '+stage,record['status']=='PASS' and record['exit_code']==0 and 0<record['seconds']<1200 and record['limits']=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200} and record['LEAN_NUM_THREADS']=='1' and record['cwd']==record['LEAN_PATH']==work)
   ok('Source/audit/context/log whole byte binding '+name+' '+stage,record['source_sha256']==sp['sha256'] and record['audit_source_sha256']==ap['sha256'] and record['dependency_reuse_sha256']==files[mp+'evidence/dependency-reuse.json']['pin']['sha256'] and record['log_sha256']==lpin['sha256'])
   ok('Original same object after every stage '+name+' '+stage,record['object_sha256']==op['sha256'] and record['object_bytes']==op['bytes'] and (stage=='compile' or record['input_object_sha256']==op['sha256']))
   ok('No errors or untrusted axioms in successful stage '+name+' '+stage,not re.search(r'\berror:|sorryAx|INTERNAL PANIC|maximum recursion|deterministic timeout',text(log)))
   stages.append({'module':name,'stage':stage,'receipt_path':receipt,'receipt':rpin,'log_path':log,'log':lpin,'record':record})
  parsed={ep:[v.strip() for v in ax.split(',') if v.strip()] for ep,ax in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text(mp+'evidence/audit.log'))}
  ok('Complete axiom outputs for every admitted endpoint '+name,len(parsed)==len(row['endpoints']) and set(parsed)==set(row['endpoints']) and parsed==result['axioms'] and all(set(v)<=allowed for v in parsed.values()),parsed)
  aggregate_item=aggregate['accepted_modules'][i];ok('Full per-module result retained in aggregate '+name,aggregate_item=={**result,'result_path':mp[len(run):]+'result.json','result_sha256':rp['sha256']})
  for ep,example in zip(row['endpoints'],row['type_examples']):endpoints.append({'module':name,'endpoint':ep,'type_example':example,'type_pin':textpin(example),'axioms':parsed[ep],'original_full_audit':ap})
  modules.append({'original_batch_index':i,'module':name,'source':sp,'audit':ap,'object':op,'object_path':objpath,'source_path':sourcepath,'audit_path':mp+'ImportedAudit.lean','result':rp,'result_path':mp+'result.json','original_result':result,'dependency_snapshot':files[mp+'evidence/dependency-reuse.json']['pin'],'original_dependency_snapshot':reuse,'source_origin':origin,'trace_status':'PRESENT' if run+'work/'+rel+'.trace' in files else 'ABSENT_NOT_REQUIRED'})
  prior.append({'module':name,'source_sha256':sp['sha256'],'object_sha256':op['sha256'],'result_sha256':rp['sha256']})
 failed_name=names[5];failed_mp=run+'modules/05-'+failed_name.split('.')[-1]+'/';failed_result=js(failed_mp+'result.json');failed_receipt=js(failed_mp+'evidence/compile.json');failed_log=text(failed_mp+'evidence/compile.log');failed_rel=failed_name.replace('.','/')
 ok('Original aggregate failure preserves exactly prefix5',aggregate['status']=='FAILED' and aggregate['failed_module']==failed_name and aggregate['native_processes']==16 and 'compile failed' in aggregate['error'])
 ok('Failed sixth has no completed stages or acceptance',failed_result['status']=='FAILED' and failed_result['completed_records']==[] and failed_result['native_processes_total']==16 and failed_result['module']==failed_name and failed_result['source_commit']==act['candidate'] and failed_result['workflow_run']=='52008309224')
 ok('Exact failed original compile record',failed_receipt['stage']=='compile' and failed_receipt['status']=='FAIL' and failed_receipt['exit_code']==1 and 0<failed_receipt['seconds']<1200 and failed_receipt['log_sha256']==files[failed_mp+'evidence/compile.log']['pin']['sha256'])
 ok('Failed compiler exact current source/audit/context',failed_receipt['command']==[compiler,'-DwarningAsError=true','-j1','-o',work+'/'+failed_rel+'.olean',work+'/'+failed_rel+'.lean'] and failed_receipt['source_sha256']==control['modules'][5]['source_sha256'] and failed_receipt['audit_source_sha256']==control['modules'][5]['audit_sha256'] and failed_receipt['dependency_reuse_sha256']==files[failed_mp+'evidence/dependency-reuse.json']['pin']['sha256'])
 ok('Failure actual limits unchanged',failed_receipt['limits']=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200} and failed_receipt['LEAN_NUM_THREADS']=='1' and failed_receipt['cwd']==failed_receipt['LEAN_PATH']==work)
 ok('Concrete sixth line431 omega diagnostics retained',failed_log.count('.lean:431:42: error: omega could not prove the goal:')==2 and 'sorryAx' in failed_log and failed_name+'.physical_eight_seventeen_zero_one_one_selected' in failed_log)
 for rel in ['work/'+failed_rel+'.olean','work/'+failed_rel+'.trace','modules/05-'+failed_name.split('.')[-1]+'/evidence/replay.json','modules/05-'+failed_name.split('.')[-1]+'/evidence/replay.log','modules/05-'+failed_name.split('.')[-1]+'/evidence/audit.json','modules/05-'+failed_name.split('.')[-1]+'/evidence/audit.log']:ok('Failed sixth evidence explicitly absent '+rel,run+rel not in files)
 progress=js(run+'progress.json');ok('Preserved prefix progress no later acceptance',progress['status']=='IN_PROGRESS' and progress['accepted_modules']==aggregate['accepted_modules'] and progress['next_module']==failed_name and progress['native_processes']==15)
 actual_receipts=sorted(n for n in files if n.startswith(run+'modules/') and re.search(r'/evidence/(compile|replay|audit)\.json$',n))
 expected_receipts=sorted(v['receipt_path'] for v in stages)+[failed_mp+'evidence/compile.json']
 ok('Exactly16 original native stage receipts',len(actual_receipts)==16 and set(actual_receipts)==set(expected_receipts) and len(stages)==15 and len(modules)==5 and len(endpoints)==12)
 source_names=set(control['dependencies'])|set(names);available=set(control['dependencies']);edges={}
 for name in sorted(source_names):
  body=text(run+'work/'+name.replace('.','/')+'.lean');edges[name]=[v for v in re.findall(r'^import\s+(\S+)\s*$',body,re.M) if v.startswith('P196.')]
 for name in names:
  ok('Topological original target import context '+name,set(edges[name])<=available)
  available.add(name)
 todo=names[:5];closure=set()
 while todo:
  name=todo.pop()
  if name in closure:continue
  closure.add(name);todo.extend(edges[name])
 ok('Prefix5 semantic closure exactly old5 plus five successful targets',closure==set(control['dependencies'])|set(names[:5]) and len(closure)==10)
 ok('No validation-only object staged',all(run+'work/'+n.replace('.','/')+'.olean' not in files for n in rv['validation_only_modules']))
 ok('Collector actual whole binary reads and no new original actions',x['collector']['all_archive_and_extracted_binary_bodies_actually_read'] is True and x['collector']['new_native_processes']==x['collector']['old_native_processes']==x['collector']['provider_original_acquisitions']==x['collector']['ref_actions']==0 and x['collector']['process_network_audit_hook'] is True)
 findings=[
  'This is an independent original-evidence review of the five completed modules only; final Root admission is separate.',
  'The already-held original ZIP and all360 extracted files were read whole, CRC checked and independently hashed, including every actual new and old binary body.',
  'No provider log or ZIP was acquired, no compiler/checker executed, no dependency rebuilt and no ref changed by this review.',
  'The exact1547-check prior controller review is reused. Its complete139-file original payload tree and93318-byte prepared control are bound to actual original bytes.',
  'The prepared UTF-8 control and97590-byte ASCII-escaped run/preflight controls have identical JSON values but distinct byte identities. Per-module control_sha256 binds the prepared bytes.',
  'All five successful sources and full audits are exactly the independently reviewed authorities; the first metadata-only packet wrapper retains the66f7 scalar source and187+12 review.',
  'All12 intended endpoint examples are retained literally, rendered into the actual imported audits, and bound to full original result types.',
  'Exactly15 successful original stage receipts are present in compile,replay,audit order. A further single failed compile makes the aggregate16; it is not success credit.',
  'Each admitted object was read whole from both ZIP and extracted originals and matches every compile/replay/audit object hash and byte count.',
  'The original replay commands use lean4checker -v with the module name. The compiler commands retain warningAsError=true and -j1.',
  'Source-local autoImplicit=false and maxHeartbeats4000000 remain present. The actual argv does not separately include -DautoImplicit=false.',
  'All actual receipts preserve8GiB memory,1200s CPU/wall and one thread. The original hydration receipt binds accepted Runtime36 and its complete guard identities; hosted runtime binaries are not inside this proof archive.',
  'The actual old5 source/object pairs plus Foundation trace produce11 copied files. Their bytes match in prepared,preflight andrun work trees, with zero old native.',
  'The prior controller descriptor-only fixture limitation is not rewritten. This original review separately supplies actual whole binary and trace hash evidence.',
  'Both accepted suffix3 and accepted FirstExit batch/prefix contexts remain exact in the original validation records, with genuine Root admission pins.',
  'Every module records the same complete old dependency map and exactly its successful prior-target prefix. Full result hashes bind every prior entry.',
  'Validation-only QNine,MirroredNext,EightOne,E17,TerminalRows andPairedTerminal objects are not staged for these targets.',
  'The first successful endpoint uses propext andQuot.sound only; all12 axiom lists are permitted standard subsets, not artificially required to contain Classical.choice.',
  'Successful compile logs contain legitimate axiom output and are retained unchanged; no requirement that a successful log be empty is imposed.',
  'The sixth ZeroOneOneComplete fails only its actual compile at431:42 with two omega diagnostics. Its failed third endpoint prints sorryAx; that complete diagnostic is retained and all three sixth-module endpoints are excluded.',
  'The sixth object,trace,replay and imported-audit stage outputs are absent. The failed aggregate and prefix progress remain unchanged.',
  'Object Git identities in this report are computed from actual original bytes; creating or publishing those binary blobs and final acceptance remain Root responsibilities.'
 ]
 return {'schema':'p196-independent-repaired-six-r1-original-prefix5-review-v1','status':'PASS_ORIGINAL_PREFIX5_FULL12_EVIDENCE_ROOT_ADMISSION_REQUIRED','reviewer':'verification_route','input':pin(raw),'prior_controller_review':core(x['authorities']['independent_controller_review']),'root_activation':core(x['authorities']['root_activation']),'original_archive':original,'original_library_receipt':core(x['authorities']['original_library_receipt']),'original_extraction_receipt':core(x['authorities']['root_original_extraction']),'candidate':act['candidate'],'branch':act['branch'],'workflow_run':'52008309224','workflow_attempt':1,'scope':{'completed_original_modules':5,'completed_full_endpoints':12,'completed_native_stages':15,'aggregate_native_stages_including_failure':16,'copied_old_modules':5,'copied_old_files':11,'old_native_stages':0,'semantic_prefix_closure':10,'excluded_failed_modules':1,'excluded_failed_endpoints':3},'original_controls':{'prepared':cp,'run':files[run+'control.json']['pin'],'preflight':files[preflight+'control.json']['pin'],'equal_json_values':True,'per_module_control_sha256_binds':'prepared_raw_bytes'},'payload':{'leaves':139,'tree':tree_hash(payload)},'source_validation':source_validation,'accepted_context_validation':contexts,'copy_receipt':copies,'original_runtime_hydration':hydrate,'runtime_guard':control['runtime'],'modules':modules,'full_endpoint_table':endpoints,'original_stage_table':stages,'original_dependency_context':control['dependencies'],'literal_import_edges':edges,'original_failed_aggregate':aggregate,'original_progress':progress,'excluded_failure':{'module':failed_name,'result':files[failed_mp+'result.json']['pin'],'original_result':failed_result,'receipt':files[failed_mp+'evidence/compile.json']['pin'],'original_receipt':failed_receipt,'log':files[failed_mp+'evidence/compile.log']['pin'],'raw_log':failed_log,'new_object_present':False,'replay_present':False,'audit_stage_present':False,'all_endpoints_excluded':control['modules'][5]['endpoints']},'checks':checks,'check_count':len(checks),'findings':findings,'finding_count':len(findings),'execution':{'kind':'DATA_ONLY_ORIGINAL_EVIDENCE_REVIEW','original_archive_already_held':True,'new_native_processes':0,'old_native_processes':0,'provider_original_acquisitions':0,'ref_actions':0,'binary_publications':0,'root_final_admission_required':True}}

def main():
 parser=argparse.ArgumentParser();parser.add_argument('--input',required=True);parser.add_argument('--output',required=True);args=parser.parse_args()
 import sys
 def audit(event,arguments):
  if event in {'subprocess.Popen','os.system','os.posix_spawn','socket.__new__','socket.connect','socket.getaddrinfo'}:raise RuntimeError('Data-only checker blocks '+event)
 sys.addaudithook(audit)
 raw=Path(args.input).read_bytes();report=review(raw);body=dumps(report);Path(args.output).write_bytes(body);print(json.dumps({'status':report['status'],'checks':report['check_count'],'findings':report['finding_count'],'report':pin(body)},sort_keys=True))
if __name__=='__main__':main()
