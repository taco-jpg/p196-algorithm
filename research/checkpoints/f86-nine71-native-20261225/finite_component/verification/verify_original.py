"""Independent read-only original archive verification. Never executes packet code."""
from pathlib import Path,PurePosixPath
import json,hashlib,zipfile,io,stat,os,re,base64,zlib,collections
W=Path('/home/agent/audit_nine76_finite_custody_0001');W.mkdir(exist_ok=True)
O=Path('/home/agent/root_nine76_original_51861439237')
A=Path('/workspace/scratch/f86b97150128/root_nine76_activation')
HEAD='7fbbe6b72a7a28607a022684bf44dd9d14855575'; RUN=51861439237; JOB=160337119949
BOOT='r64-nine76-third-growth-bootstrap/'; NATIVE='r64-nine76-third-growth-native/'
MANIFEST='r64-nine76-third-growth-native-export-manifest.json'
OBJ='c67462ed8a90fa8d65169e39705fc2dc15f2be167728183c00ca77994b366194'
RUNTIME='7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'
checks=[]
def ck(name,ok,detail=None):
 r={'check':name,'passed':bool(ok)}
 if detail is not None:r['detail']=detail
 checks.append(r)
def sha(b):return hashlib.sha256(b).hexdigest()
def pin(b):return {'bytes':len(b),'sha256':sha(b),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def unique(pairs):
 d={}
 for k,v in pairs:
  if k in d:raise ValueError('Duplicate JSON key '+k)
  d[k]=v
 return d
def J(b):return json.loads(b,object_pairs_hook=unique)
def canonical(x):return json.dumps(x,sort_keys=True,separators=(',',':')).encode()
def save(n,x):
 p=W/n;p.parent.mkdir(parents=True,exist_ok=True)
 p.write_text(json.dumps(x,indent=2)+'\n')
def valid(n):return bool(n) and '\\' not in n and '\0' not in n and not PurePosixPath(n).is_absolute() and '..' not in PurePosixPath(n).parts and PurePosixPath(n).as_posix()==n
archive_path=O/'P196_Nine76_Failed_Original_51861439237.zip';outer=archive_path.read_bytes()
ck('outer_exact_identity',len(outer)==8848453 and sha(outer)=='2f267ad4c9b755cabc9603c37fb5b8b72c2198b3b0d69d265ee9ee62bd3fcb87')
xattrs={k:os.getxattr(archive_path,k).decode() for k in os.listxattr(archive_path)}
ck('original_library_identity',xattrs.get('user.library-file-id')=='libfile_b947b64ec3ec8191a2a5f0cfadd6e3bd' and xattrs.get('user.library-file-version')=='0')
oz=zipfile.ZipFile(io.BytesIO(outer));ck('outer_single_inner',oz.namelist()==['r64-nine76-third-growth-native-evidence.zip']);ck('outer_crc_all',oz.testzip() is None)
inner=oz.read(oz.infolist()[0]);ck('inner_exact_identity',len(inner)==9081872 and sha(inner)=='89c1c7453c39d52fd3a43b267d3cc23d739a7e50becd9ea2d548b56763abfc56')
z=zipfile.ZipFile(io.BytesIO(inner));infos=z.infolist();ck('inner908_unique',len(infos)==908 and len(set(x.filename for x in infos))==908);ck('inner_crc_all',z.testzip() is None)
bodies={};ziprows=[]
for info in infos:
 n=info.filename;b=z.read(info);bodies[n]=b
 r={'path':n,**pin(b),'crc32':format(info.CRC,'08x'),'zip_mode':stat.S_IMODE(info.external_attr>>16),'zip_kind':stat.S_IFMT(info.external_attr>>16),'compressed_bytes':info.compress_size};ziprows.append(r)
 ck('member_safe_crc_size:'+n,valid(n) and not info.is_dir() and r['zip_kind'] in [0,stat.S_IFREG] and info.file_size==len(b) and zlib.crc32(b)&0xffffffff==info.CRC)
manifest=J(bodies[MANIFEST]);members=manifest['members']
ck('manifest907_exact_coverage',len(members)==907 and set(members)==set(bodies)-{MANIFEST})
for n,r in members.items():ck('export_payload:'+n,r=={'bytes':len(bodies[n]),'sha256':sha(bodies[n])})
meta=J((O/'ORIGINAL_METADATA.json').read_bytes());provider_run=meta['run'];job=meta['jobs']['jobs'][0];artifact=meta['artifacts']['artifacts'][0]
ck('provider_first_push_original_identity',provider_run['id']==RUN and provider_run['head_sha']==HEAD and provider_run['head_branch']=='research/f86-nine76-third-growth-native-20261225' and provider_run['run_attempt']==1 and provider_run['event']=='push' and provider_run['conclusion']=='failure' and job['id']==JOB and job['run_id']==RUN and job['conclusion']=='failure')
ck('sole_original_acquisition',meta['log_acquisition_attempts']==meta['artifact_acquisition_attempts']==1)
ck('provider_artifact_exact',artifact['id']==17878109565 and artifact['size_in_bytes']==len(outer) and artifact['digest']=='sha256:'+sha(outer) and artifact['workflow_run']['head_sha']==HEAD and artifact['workflow_run']['id']==RUN)
steps={x['number']:x for x in job['steps']};ck('provider_actual_stage_outcomes',all(steps[i]['conclusion']=='success' for i in [3,4,6,7]) and steps[5]['conclusion']=='failure')
trees=J((W/'ACTIVATION_TREES.json').read_bytes());tree=trees['packet_tree'];gitrows={x['path']:x for x in tree['tree'] if x['type']=='blob'}
ck('active_tree808_untruncated',tree['sha']=='80fc9870def8284e636ff22d3d42a733c4bd5181' and not tree['truncated'] and len(gitrows)==808)
ck('actual_git_tree_chain',trees['root_tree']['sha']=='e62ced9fd23a0dad8cc5c1d99a486971109ddd52' and next(x['sha'] for x in trees['root_tree']['tree'] if x['path']=='research')==trees['research_tree']['sha'] and next(x['sha'] for x in trees['research_tree']['tree'] if x['path']=='checkpoints')==trees['checkpoints_tree']['sha'] and next(x['sha'] for x in trees['checkpoints_tree']['tree'] if x['path']=='f86-nine76-third-growth-native-20261225')==tree['sha'])
activation={}
for n,g in gitrows.items():
 p=A/n;b=p.read_bytes();activation[n]=b
 ck('active_git_blob:'+n,p.is_file() and not p.is_symlink() and g['mode']=='100644' and len(b)==g['size'] and pin(b)['git_blob_sha1']==g['sha'])
ck('active_local_exact_paths',{p.relative_to(A).as_posix() for p in A.rglob('*') if p.is_file()}==set(gitrows))
exported={n[len(BOOT):] for n in bodies if n.startswith(BOOT)}
omitted={r['path'][len(BOOT):] for r in manifest['omitted_regular_files'] if r['path'].startswith(BOOT) and r['reason']=='not_a_selected_object'}
ck('bootstrap791plus17exact',len(exported)==791 and len(omitted)==17 and exported.isdisjoint(omitted) and exported|omitted==set(activation))
ck('all_omissions_declared_historical_objects',len(manifest['omitted_regular_files'])==17 and all(n.endswith('.olean') for n in omitted) and manifest['allowed_retained_objects']==[])
for n in exported:ck('exported_bootstrap_exact:'+n,bodies[BOOT+n]==activation[n])
pins=J(activation['gate_pins.json']);review=J(activation['INDEPENDENT_CONTROL_REVIEW.json'])
ck('807pins_complete',len(pins['files'])==807 and set(pins['files'])==set(activation)-{'gate_pins.json'})
for n,d in pins['files'].items():ck('active_pin:'+n,sha(activation[n])==d)
ck('genuine806_control_map',review['status']=='PASS_NINE76_THIRD_GROWTH58_SOURCE_CONTROL_REVIEW_INACTIVE' and review['approved_immutable_input_sha256']=={n:d for n,d in pins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'} and len(review['approved_immutable_input_sha256'])==806)
ck('operative_review_descriptor',pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':sha(activation['INDEPENDENT_CONTROL_REVIEW.json'])})
run=J(bodies[NATIVE+'evidence/run.json']);intake=J(bodies[NATIVE+'evidence/intake58.json']);global_manifest=J(activation['accepted_imports.json']);supp=J(activation['SUPPLEMENTAL_INPUTS.json'])
ck('run_root_local_exact',bodies[NATIVE+'evidence/run.json']==(O/'run.json').read_bytes())
ck('run_failed_scope_and_four_only',run['status']=='failed' and run['source_commit']==HEAD and run['pins_sha256']==sha(activation['gate_pins.json']) and run['scope']=={'accepted_inputs':58,'new_modules':2,'new_endpoints':2,'native_stages':6} and run['native_processes_started']==run['native_launch_attempts']==4 and len(run['stages'])==4)
ck('no_old_proof_or_key',run['old_source_compilations']==run['old_replays']==run['canonical_key_updates']==run['supplemental_old_proof_processes']==0 and run['canonical_activation'] is False)
ck('intake58_counts',intake['status']=='passed' and intake['global_input_count']==56 and intake['supplemental_input_count']==2 and intake['accepted_input_count']==58 and len(intake['modules'])==58 and intake['native_commands_run']==intake['old_source_compilations']==intake['old_replays']==intake['canonical_key_updates']==0)
ck('intake58_pin',run['intake_sha256']==sha(bodies[NATIVE+'evidence/intake58.json']) and intake['global_manifest_sha256']==sha(activation['accepted_imports.json']) and intake['supplemental_input_sha256']==sha(activation['SUPPLEMENTAL_INPUTS.json']))
global_intake_bytes=bodies[NATIVE+'evidence/imports56/intake.json'];global_intake=J(global_intake_bytes)
ck('global_intake_hash',intake['global_intake_sha256']==sha(global_intake_bytes))
records=global_manifest['imports']+supp['inputs'];byname={r['module']:r for r in records};ik={r['module']:r for r in intake['modules']}
ck('all58_exact_names',len(byname)==58 and set(byname)==set(ik) and len(global_manifest['imports'])==56 and len(supp['inputs'])==2)
objmap={};srcmap={};source_bytes_rows=[]
for name,r in byname.items():
 a=ik[name];op=name.replace('.','/')+'.olean';sp=name.replace('.','/')+'.lean';objmap[op]=r['object']['sha256'];srcmap[sp]=r['source']['sha256']
 ck('original58_full_authority:'+name,a['source_sha256']==r['source']['sha256'] and a['object_sha256']==r['object']['sha256'] and a['original_source_record']==r['source'] and a['original_object_record']==r['object'] and a['original_acceptance']==r['original_acceptance'])
 ck('original58_normalized_modes_no_old_native:'+name,a['current_source_mode']==a['current_object_mode']==292 and a['current_modes_are_normalization_not_new_historical_claims'] is True and a['compiled_or_replayed'] is False and a['object_path'].endswith('/'+op) and a['source_path'].endswith('/'+sp))
 n=NATIVE+'evidence/imports56/'+sp if name in {q['module'] for q in global_manifest['imports']} else BOOT+r['source']['file']
 b=bodies[n];ck('complete58_exported_source:'+name,len(b)==r['source']['bytes'] and sha(b)==r['source']['sha256']);source_bytes_rows.append({'module':name,'member':n,**pin(b),'zip_mode':stat.S_IMODE(z.getinfo(n).external_attr>>16)})
ck('all58_object_source_snapshots',run['accepted_import_snapshot']==intake['object_snapshot']==objmap and run['accepted_source_snapshot']==intake['source_snapshot']==srcmap)
global_objects={r['module'].replace('.','/')+'.olean':r['object']['sha256'] for r in global_manifest['imports']}
ck('global56_snapshot',run['global_snapshot']==intake['global_object_snapshot']==global_objects)
ck('58_recorded_links_exact',len(run['accepted_import_links'])==58 and set(run['accepted_import_links'])==set(objmap) and all(v['object_sha256']==objmap[n] and v['target'].endswith('/'+n) for n,v in run['accepted_import_links'].items()))
ck('supplemental_admission_exact',run['supplemental_acceptance']==supp and supp['evidence_commit']=='26285568a1b8245c98b932af737948ab74ab4120')
for r in supp['inputs']:
 for kind in ['source','object','audit']:
  v=r[kind];b=activation[v['file']];ck('supplemental_complete_original:'+r['module']+':'+kind,len(b)==v['bytes'] and sha(b)==v['sha256'] and pin(b)['git_blob_sha1']==v['git_blob_sha1'])
runtime=J(activation['runtime_manifest.json']);expected={r['path']:r for r in runtime['files']};runtime_digest=sha(canonical(expected));kinds=collections.Counter(r['type'] for r in runtime['files'])
ck('complete_runtime_manifest_and_counts',sha(activation['runtime_manifest.json'])==RUNTIME and bodies['runtime-evidence/runtime_manifest.json']==activation['runtime_manifest.json'] and len(expected)==5145 and kinds=={'file':4672,'directory':461,'symlink':12} and runtime_digest=='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229')
for n,r in expected.items():
 fields={'file':{'path','type','source','mode','bytes','sha256'},'directory':{'path','type','source','mode'},'symlink':{'path','type','source','target','source_target'}}[r['type']]
 ck('runtime_original_record:'+n,set(r)==fields and (r['type']=='symlink' or r['mode'] in [420,493]))
unknowns=run['current_runtime_symlink_observations'];ck('all12_unknown_original_modes_preserved',len(unknowns)==12 and {x['path'] for x in unknowns}=={n for n,r in expected.items() if r['type']=='symlink'} and all(x['historical_pinned_mode'] is None and x['historical_mode_status']=='ABSENT_NOT_FILLED' and x['current_mode']==511 for x in unknowns) and run['original_compiler_binary_sha256'] is None and run['original_full_std_inventory'] is None and run['original_unknown_runtime_fields_preserved'] is True)
parents={'runtime/checker','runtime/system-libraries','runtime/system-libraries/usr','runtime/system-libraries/usr/lib','runtime/system-libraries/usr/lib/x86_64-linux-gnu','runtime/toolchain'}
def runtime_receipt(n,r):
 ck('runtime_receipt:'+n,r['status']=='passed' and r['manifest_sha256']==RUNTIME and r['declared_records']==5145 and r['actual_entries']==5151 and r['declared_regular_files']==4672 and r['expected_records_sha256']==r['actual_records_sha256']==runtime_digest and r['missing']==r['extra']==r['changed']==[] and set(r['hydrator_parent_directories'])==parents and all(v=={'path':k,'type':'directory','mode':493} for k,v in r['hydrator_parent_directories'].items()))
runtime_receipt('before_native',run['runtime_inventory_before_native'])
def post(n,p):
 ck('whole_root_postcheck:'+n,p['status']=='passed' and p['accepted_import_count']==p['actual_link_count']==58 and p['failures']==p['mode_failures']==[] and p['restored_objects']=={'status':'passed','count':58} and p['original56_objects']=={'status':'passed','count':56} and p['accepted58_sources']=={'status':'passed','count':58,'expected_count':58,'failures':[]} and p['new_object_hashes']=={'ThirdGrowthNinthSupport.olean':OBJ} and p['current_runtime_symlink_observations']=={'status':'passed','count':12,'historical_mode_claim':False})
 runtime_receipt(n,p['runtime'])
for i,s in enumerate(run['stages']):
 name=NATIVE+'evidence/'+s['log'];ck('original_stage_log:'+str(i),name in bodies and sha(bodies[name])==s['log_sha256']);post('stage'+str(i),s['postcheck'])
post('latest',run['latest_postcheck']);post('failure',run['failure_postcheck'])
stages=run['stages'];ck('exact_three_finite_then_failed_actual',[(s['module'],s['stage'],s['returncode'],s['status']) for s in stages]==[('ThirdGrowthNinthSupport','compile',0,'passed'),('ThirdGrowthNinthSupport','official_replay',0,'passed'),('ThirdGrowthNinthSupport','imported_audit',0,'passed'),('P196.Actual196NongrowthAdjacency.OuterElevenTenNinthNinthThirdGrowthSupport','compile',1,'failed')])
ck('actual_recorded_durations',all(abs(s['seconds']-e)<1e-8 for s,e in zip(stages,[359.198475012,139.474964482,0.368418178,3.775806885])))
lean='/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean';checker='/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker';basecmd=[lean,'-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
ck('exact_finite_commands',stages[0]['command']==basecmd+['-o','/home/runner/work/_temp/r64-nine76-third-growth-native/objects/ThirdGrowthNinthSupport.olean','ThirdGrowthNinthSupport.lean'] and stages[1]['command']==[checker,'ThirdGrowthNinthSupport'] and stages[2]['command']==basecmd+['Audits/ThirdGrowthNinthSupport.lean'] and all(s['cwd']=='/home/runner/work/_temp/r64-nine76-third-growth-native/lean' for s in stages))
ck('fixed_limits',pins['limits']=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864})
finite_source=bodies[NATIVE+'lean/ThirdGrowthNinthSupport.lean'];finite_audit=bodies[NATIVE+'lean/Audits/ThirdGrowthNinthSupport.lean'];finite_object=bodies[NATIVE+'objects/ThirdGrowthNinthSupport.olean']
ck('finite_exact_source_audit_object',len(finite_source)==25147 and sha(finite_source)=='4cc41e9db2e4dcfccac1421b233b4a1ec4fd77d69ceb2dfcedaeae11bd5bb293' and len(finite_audit)==2647 and sha(finite_audit)=='55e6011a773f6f56598817bf1e8e714d64fd20574c819b5e2867a62369dc3dec' and len(finite_object)==1091728 and sha(finite_object)==OBJ and finite_object==(O/'ThirdGrowthNinthSupport.olean').read_bytes())
ck('finite_source_audit_exact_selected_bootstrap',finite_source==activation['sources/ThirdGrowthNinthSupport.lean.txt'] and finite_audit==activation['audits/ThirdGrowthNinthSupport.lean.txt'])
target={'module':'ThirdGrowthNinthSupport','status':'passed','source_sha256':sha(finite_source),'audit_sha256':sha(finite_audit),'object_sha256':OBJ,'trace_sha256':None,'canonical_replay_key':None,'endpoint_axioms':{'ThirdGrowthNinthSupport.joint_support':['propext','Quot.sound']}}
ck('only_finite_target_accepted_exact_axioms_and_nulls',run['targets']==[target])
auditlog=bodies[NATIVE+'evidence/ThirdGrowthNinthSupport.imported_audit.log'];ck('exact_finite_axiom_log',auditlog==b"'ThirdGrowthNinthSupport.joint_support' depends on axioms: [propext, Quot.sound]\n")
ck('finite_no_recovery_axioms',all(x not in auditlog for x in [b'sorryAx',b'Classical.choice',b'Lean.ofReduceBool']))
actlog=bodies[NATIVE+'evidence/OuterElevenTenNinthNinthThirdGrowthSupport.compile.log'];ck('actual_failure_preserved_not_accepted',actlog==(O/'ACTUAL_COMPILE.log').read_bytes() and len(actlog)==1142 and sha(actlog)=='18b3186fe72d2e495da02c1fa4042456c073b370c7dbbf5f9e3421bf2c7af787' and b':557:16: error: failed to synthesize' in actlog and b':559:8: error: failed to synthesize' in actlog and b'sorryAx' in actlog and NATIVE+'objects/P196/Actual196NongrowthAdjacency/OuterElevenTenNinthNinthThirdGrowthSupport.olean' not in bodies)
ck('actual_later_stages_absent',all(NATIVE+'evidence/OuterElevenTenNinthNinthThirdGrowthSupport.'+s+'.log' not in bodies for s in ['official_replay','imported_audit']))
def body(s,n):
 m=re.search(r'^def '+n+r'\b[^\n]*:=\s*',s,re.M);return re.split(r'\n\n|\n(?=def\s)',s[m.end():],maxsplit=1)[0].strip()
fs=finite_source.decode();fa=finite_audit.decode();typ=fs.split('theorem joint_support\n',1)[1].split(' := by',1)[0];expanded=typ
expanded=expanded.replace('Prefix U',body(fs,'Prefix').replace('p.head.','U.head.'))
q='(futureModel U fa.val fb.val fc.val fd.val fe.val ff.val)';small=body(fs,'Small').replace('p.head.',q+'.head.').replace('p.c8',q+'.c8')
expanded=expanded.replace('Small '+q,small).replace('triple U','(U.head.c6,U.head.c7,U.c8)').replace('jointSupport',body(fs,'jointSupport'))
expanded=re.sub(r'\bpairs\b',lambda _:body(fs,'pairs'),expanded)
literal=fa.split('\nexample\n',1)[1].split(' :=',1)[0];norm=lambda s:re.sub(r'\s+','',s)
ck('full_generic_finite_audit_expanded_exact',norm(expanded)==norm(literal))
ck('finite_generic_api_argument_order',norm(fa.split(' :=',1)[1].split('#print',1)[0])==norm('ThirdGrowthNinthSupport.joint_support F J K U i j a b c fa fb fc fd fe ff hFseed hJseed hKseed hFbounds hJbounds hKbounds hUbound hJ hK hU hprefix hpair hsmall'))
jobbytes=(O/'ORIGINAL_JOB.log').read_bytes();ck('exact_original_job_log',len(jobbytes)==2470699 and sha(jobbytes)=='40e7e342710d2c1b55cefd9d1191ceb3c117bc3613d12a84d476e6c6ced68de0')
projected=[]
for line in jobbytes.decode().splitlines():
 line=re.sub(r'^\ufeff?\d{4}-\d\d-\d\dT[0-9:.]+Z\s*','',line)
 if line.startswith('P196_EVIDENCE_JSON '):projected.append(J(line[len('P196_EVIDENCE_JSON '):]))
complete=[r for r in projected if r['kind']=='complete'];ck('single_complete_projection_no_error',len(complete)==1 and not any(r['kind']=='projection_error' for r in projected));complete=complete[0]
files=[r for r in projected if r['kind']=='file'];chunks=[r for r in projected if r['kind']=='chunk'];projection_rows=[]
for rec in files:
 n=rec['path'];cs=sorted([r for r in chunks if r['path']==n],key=lambda x:x['index']);raw=[]
 ck('projection_chunk_sequence:'+n,len(cs)==rec['chunks'] and [r['index'] for r in cs]==list(range(rec['chunks'])))
 for i,c in enumerate(cs):
  b=base64.b64decode(c['base64'],validate=True);ck('projection_chunk:'+n+':'+str(i),c['offset']==i*24576 and len(b)==c['bytes'] and sha(b)==c['sha256']);raw.append(b)
 b=b''.join(raw);info=z.getinfo(n);ck('projection_archive_exact:'+n,b==bodies[n] and rec['bytes']==len(b) and rec['sha256']==sha(b) and rec['crc32']==format(info.CRC,'08x') and rec['original_zip_mode']==stat.S_IMODE(info.external_attr>>16));projection_rows.append(rec)
expected_paths=set(complete['expected_paths']);present={r['path'] for r in files};absent={r['path'] for r in complete['missing_files']}
ck('projection_exact16_scope_13present3missing',len(expected_paths)==16 and len(present)==13 and len(files)==13 and len(absent)==3 and present|absent==expected_paths and present.isdisjoint(absent) and all(n not in bodies for n in absent) and set(r['path'] for r in complete['files'])==present and [{k:v for k,v in r.items() if k!='kind'} for r in files]==complete['files'])
ck('projection_same_sealed_original_and_no_credit',complete['transport_complete'] is True and complete['all_expected_members_present'] is False and complete['original_inner_archive']=={'bytes':len(inner),'sha256':sha(inner)} and complete['recorded_job_status']=='failure' and complete['native_acceptance_claimed'] is False and complete['projected_partial_objects_are_not_accepted'] is True and all(complete[k]==0 for k in ['native_proof_processes','extractor_network_requests','hosted_same_artifact_downloads','original_provider_acquisition_requests']))
ck('original_seal_in_job_log',('R64_NINE76_EVIDENCE_SHA256='+sha(inner)) in jobbytes.decode() and ('R64_NINE76_EVIDENCE_BYTES='+str(len(inner))) in jobbytes.decode())
hydration=J(bodies['r64-nine76-third-growth-runtime-hydration.json']);bootstrap=J(bodies['r64-nine76-third-growth-runtime-bootstrap-status.json'])
ck('original_runtime_hydration_and_status',hydration['status']=='EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH' and hydration['manifest_sha256']==RUNTIME and hydration['records_verified']==5145 and hydration['regular_files_verified']==4672 and hydration['native_processes_launched']==hydration['runtime_builds']==hydration['p196_compilations']==hydration['p196_replays']==hydration['proof_acceptance_credit']==0 and bootstrap['status']=='passed' and bootstrap['parent_exit']==bootstrap['download_exit']==bootstrap['hydration_exit']==0)
output={'schema':1,'check_count':len(checks),'passed':sum(x['passed'] for x in checks),'failed':[x for x in checks if not x['passed']],'checks':checks,'original':{'run':RUN,'job':JOB,'attempt':1,'source_commit':HEAD,'outer':pin(outer),'inner':pin(inner),'library':xattrs,'provider_metadata':meta},'archive_rows':ziprows,'manifest':manifest,'retained_activation_rows':[{'path':n,**pin(b),'git_mode':gitrows[n]['mode'],'archived':n in exported,'omitted_by_declared_export_policy':n in omitted} for n,b in activation.items()],'all58_sources':source_bytes_rows,'intake58':intake,'run':run,'original_runtime_records_digest':runtime_digest,'projection':{'records':len(projected),'files':len(files),'chunks':len(chunks),'complete':complete,'file_rows':projection_rows},'finite_full_type':typ,'finite_expanded_full_type':expanded,'finite_literal_audit':fa,'selected_target':target,'limits':pins['limits'],'execution':{'original_acquisition_by_reviewer':0,'Lean':0,'official_checker':0,'controller_or_helper':0,'old_proof_repeat':0,'ref_action':0},'limitations':['Original old import roots and runtime binaries were intentionally not exported. Their unchanged physical state is authenticated through the original per-stage full-root/runtime postcheck receipts; this verifier does not claim a new physical replay or local reconstruction of those roots.','Seventeen historical unselected bootstrap objects are absent by the explicit export policy. Their bytes are independently checked against the exact retained activation Git tree and pins, without calling them exported archive members.','The two-module/six-stage original run failed. Only the finite three-stage component is eligible for acceptance; actual76 error-recovery sorryAx is rejected.']}
save('VERIFICATION.json',output)
save('ARCHIVE_CHECKS.json',{'schema':1,'outer':pin(outer),'inner':pin(inner),'outer_crc':'PASS','inner_crc':'PASS','members':ziprows,'bootstrap_exported':len(exported),'retained_omissions':[r for r in output['retained_activation_rows'] if r['omitted_by_declared_export_policy']],'all907_manifest_payloads_checked':True})
save('PROJECTION_BINDINGS.json',output['projection'])
print(json.dumps({'checks':output['check_count'],'passed':output['passed'],'failed':output['failed'],'projection':{'files':len(files),'chunks':len(chunks)},'finite_object':pin(finite_object),'finite_zip_mode':stat.S_IMODE(z.getinfo(NATIVE+'objects/ThirdGrowthNinthSupport.olean').external_attr>>16)},indent=2))
