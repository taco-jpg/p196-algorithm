from pathlib import Path,PurePosixPath
import io,json,hashlib,zipfile,stat,zlib,base64,re,os
R=Path('/home/agent/root_five_nine37_retry2_original_51865480080')
A=Path('/home/agent/root_five_nine37_retry2_activation')
P=R/'publication';P.mkdir(exist_ok=False)
checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def info(b):return {'bytes':len(b),'sha256':sha(b),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def need(x,label):
 checks.append({'check':label,'passed':bool(x)})
 if not x:raise AssertionError(label)
def save(n,b):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
def savej(n,v):save(n,(json.dumps(v,ensure_ascii=False,indent=2)+'\n').encode())
meta=json.loads((R/'ORIGINAL_METADATA.json').read_text());rm=meta['run'];jobs=meta['jobs']['jobs'];ar=meta['artifacts']['artifacts']
head='ee7eed670dbf3a207bb4f0a8bac183c84365f040'
need(rm['id']==51865480080 and rm['head_sha']==head and rm['head_branch']=='research/f86-five-nine-seventh-retry2-native-20261225' and rm['event']=='push' and rm['run_attempt']==1 and rm['status']=='completed' and rm['conclusion']=='success','exact successful original run identity')
need(len(jobs)==1 and jobs[0]['id']==160350096304 and jobs[0]['conclusion']=='success','exact successful original job')
need(len(ar)==1 and ar[0]['id']==17879800828 and ar[0]['workflow_run']['head_sha']==head and not ar[0]['expired'],'exact once-acquired artifact')
Z=R/'P196_FiveNine37_Retry2_Original_51865480080.zip';outer=Z.read_bytes()
need(len(outer)==16793925 and sha(outer)=='bdbbe90ceec15661d870354bb30c6ea1fa42ea06645b7e9f1ec2bc871f17ef9d' and ar[0]['digest']=='sha256:'+sha(outer),'complete provider outer archive identity')
oz=zipfile.ZipFile(io.BytesIO(outer));need(oz.testzip() is None and oz.namelist()==['r64-five-nine-seventh-native-evidence.zip'],'outer archive CRC and exact sealed inner member')
inner=oz.read(oz.namelist()[0]);need(len(inner)==17037641 and sha(inner)=='92b910f463389a367019390386b5f94a9024794385d8ff6eb804063773bc0e17','complete sealed inner identity')
z=zipfile.ZipFile(io.BytesIO(inner));names=z.namelist();need(z.testzip() is None and len(names)==len(set(names))==884,'complete884-member CRC census')
mn='r64-five-nine-seventh-native-export-manifest.json';manifest=json.loads(z.read(mn))
need(manifest['job_status']=='success' and manifest['omitted_regular_files']==[] and len(manifest['members'])==883 and set(names)==set(manifest['members'])|{mn},'exact883-payload manifest without omissions')
for n in names:
 zi=z.getinfo(n);p=PurePosixPath(n);b=z.read(zi)
 need(not p.is_absolute() and '..' not in p.parts and not zi.is_dir() and stat.S_IFMT(zi.external_attr>>16) in [0,stat.S_IFREG],'safe original regular member '+n)
 need(zlib.crc32(b)&0xffffffff==zi.CRC,'original member CRC '+n)
 if n!=mn:need(manifest['members'][n]=={'bytes':len(b),'sha256':sha(b)},'entire original manifest payload '+n)
pins=json.loads((A/'gate_pins.json').read_text());bp='r64-five-nine-seventh-bootstrap/';boot=['gate_pins.json',*pins['files']]
need(len(boot)==732 and {n[len(bp):] for n in names if n.startswith(bp)}==set(boot),'exact complete732 bootstrap body inventory')
for n in boot:need(z.read(bp+n)==(A/n).read_bytes(),'whole actual final bootstrap body '+n)
nr='r64-five-nine-seventh-native';rn=nr+'/evidence/run.json';r=json.loads(z.read(rn))
need(z.read(rn)==(R/'run.json').read_bytes() and r['status']=='passed' and r['source_commit']==head and r['pins_sha256']==sha((A/'gate_pins.json').read_bytes()),'successful current original receipt binds exact head/pins')
scope={'accepted_inputs':37,'new_modules':1,'new_endpoints':1,'native_stages':3}
need(r['scope']==pins['new_scope']==scope and r['native_processes_started']==r['native_launch_attempts']==3 and len(r['targets'])==1 and len(r['stages'])==3,'exact one-module/one-endpoint/three-stage native scope')
for k in ['old_source_compilations','old_replays','canonical_key_updates','old_middle_source_compilations','old_middle_replays','old_five_nine_source_compilations','old_five_nine_replays','version_probes']:need(r[k]==0,'zero old/native/key operation '+k)
need(r['canonical_activation'] is False and r['original35_count']==35 and r['original36_count']==36 and r['accepted_import_count']==37 and r['accepted_middle_count']==1 and r['accepted_five_nine_count']==1,'honest component/current37 and original35/36 boundaries')
im=json.loads((A/'accepted_imports.json').read_text());imports=im['imports'];need(len(imports)==37,'exact37 accepted manifest records')
expected={x['module'].replace('.','/')+'.olean':x['object']['sha256'] for x in imports}
need(r['accepted_import_snapshot']==expected and set(r['accepted_import_links'])==set(expected),'complete37 source/object link inventory')
for row in imports:
 p=row['module'].replace('.','/');need(r['accepted_import_links'][p+'.olean']=={'target':'/home/runner/work/_temp/r64-five-nine-seventh-native-imports/'+p+'.olean','object_sha256':row['object']['sha256']},'exact accepted object/link '+p)
 b=z.read(nr+'/evidence/imports/'+p+'.lean');need(len(b)==row['source']['bytes'] and sha(b)==row['source']['sha256'],'whole restored accepted source '+p)
for count,rel,key in [(35,'original36/original35/accepted_imports.json','original35_import_snapshot'),(36,'original36/accepted_imports.json','original36_import_snapshot')]:
 old=json.loads((A/rel).read_text())['imports'];ex={x['module'].replace('.','/')+'.olean':x['object']['sha256'] for x in old}
 need(len(old)==count and r[key]==ex and all(expected[n]==h for n,h in ex.items()),'exact complete original'+str(count)+' object subset')
target=pins['targets'][0];mod=target['module'];ep=target['endpoints'][0];short=mod.rsplit('.',1)[1];objrel=mod.replace('.','/')+'.olean'
need(r['source_graph']=={**{x['module']:x['imports'] for x in imports},mod:target['source_imports']},'exact38-node source graph')
need(target['source_imports']==['P196.Actual196NongrowthAdjacency.OuterElevenFiveNineFuture'] and target['audit_imports']==[mod],'sole accepted direct import and full new-module audit')
source_member=nr+'/lean/'+mod.replace('.','/')+'.lean';audit_member=nr+'/lean/Audits/'+short+'.lean';object_member=nr+'/objects/'+objrel
source=z.read(source_member);audit=z.read(audit_member);object_bytes=z.read(object_member)
need(source==(A/target['source_file']).read_bytes() and sha(source)==target['source_sha256']=='6b3393c4689d0007ead2fb9500e0b1aa4c72e881d800f4b077437b102afa3b4b' and len(source)==15487,'exact compiled source bytes')
need(audit==(A/target['audit_file']).read_bytes() and sha(audit)==target['audit_sha256']=='83040f531a997512de1d63a0d102e748a81199361f82cb7744d3405fbecb803c' and len(audit)==2510,'exact original complete imported audit')
need(object_bytes==(R/(short+'.olean')).read_bytes() and len(object_bytes)==2254064 and sha(object_bytes)=='5334999956f407c3c0d48694b38b89d34018a75f5ef01fa0c3b4359027b873e2' and info(object_bytes)['git_blob']=='f32a0ba719ad996bc44aa3040080d768dd159bd6','complete original proof object identity')
host=json.loads((R/'OBJECT_HOSTING.json').read_text())
need(host['hosted_git_blob']==info(object_bytes)['git_blob'] and host['raw_hosting_attempts']==1 and host['full_raw_readback_status']=='PASSED_COMPLETE_ORIGINAL_BYTES' and host['full_raw_readback_commit']=='b96d8bc117c8a8ed7dd52541932ddc3104797348','new raw hosted object full original-byte readback')
need(stat.S_IMODE(z.getinfo(object_member).external_attr>>16)==420,'observed original object archive mode0644')
expected_target={'module':mod,'status':'passed','source_sha256':sha(source),'audit_sha256':sha(audit),'object_sha256':sha(object_bytes),'trace_sha256':None,'canonical_replay_key':None,'endpoint_axioms':{ep:['propext','Classical.choice','Quot.sound']}}
need(r['targets']==[expected_target],'exact endpoint and observed axiom subset, null trace/key')
compiler='/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean';checker='/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker';flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
commands=[[compiler,*flags,'-o','/home/runner/work/_temp/'+nr+'/objects/'+objrel,mod.replace('.','/')+'.lean'],[checker,mod],[compiler,*flags,'Audits/'+short+'.lean']]
times=[6.937590387,0.5688576760000075,0.5692315639999919]
def runtime(v,label):
 need(v['status']=='passed' and v['manifest_sha256']=='7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9' and v['actual_entries']==5151 and v['declared_records']==5145 and v['declared_regular_files']==4672 and v['expected_records_sha256']==v['actual_records_sha256']=='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229' and v['missing']==v['extra']==v['changed']==[],label)
def postcheck(pc,label):
 need(pc['status']=='passed' and pc['accepted_import_count']==pc['actual_link_count']==37 and pc['failures']==pc['mode_failures']==[] and pc['restored_objects']=={'status':'passed','count':37} and pc['original35_objects']=={'status':'passed','count':35} and pc['original36_objects']=={'status':'passed','count':36} and pc['new_object_hashes']=={objrel:sha(object_bytes)},label+' same object and entire37/35/36 guards')
 runtime(pc['runtime'],label+' entire5151 runtime guards')
runtime(r['runtime_inventory_before_native'],'all original runtime entries before native')
for i,(st,name) in enumerate(zip(r['stages'],['compile','official_replay','imported_audit'])):
 need(st['module']==mod and st['stage']==name and st['status']=='passed' and st['returncode']==0 and not st.get('timeout',False) and st['seconds']==times[i] and st['command']==commands[i] and st['cwd']=='/home/runner/work/_temp/'+nr+'/lean','exact original '+name+' command and result')
 logname=nr+'/evidence/'+st['log'];b=z.read(logname);need(sha(b)==st['log_sha256'] and b'error:' not in b and b'sorryAx' not in b,'entire original '+name+' log identity and no errors/recovery')
 if name=='official_replay':need(b==b'','exact original successful empty replay log')
 else:
  matches=re.findall(r"'"+re.escape(ep)+r"' depends on axioms:\s*\[([^\]]*)\]",b.decode(),re.S)
  need(len(matches)==1 and [x.strip() for x in matches[0].split(',')]==expected_target['endpoint_axioms'][ep],'complete actual '+name+' endpoint axiom declaration')
 postcheck(st['postcheck'],name);save('original/'+logname,b)
postcheck(r['latest_postcheck'],'final acceptance')
need(r['runtime']==pins['runtime'] and r['original_compiler_binary_sha256'] is None and r['original_full_std_inventory'] is None and r['original_unknown_runtime_fields_preserved'] is True,'exact original runtime and honest historical unknowns')
intake=nr+'/evidence/imports/intake.json';need(sha(z.read(intake))==r['intake_sha256'],'whole current37 intake receipt binding')
review=json.loads((A/'INDEPENDENT_CONTROL_REVIEW.json').read_text());sr=json.loads((A/'source_reviews/SEVENTH_INDEPENDENT_SOURCE_REVIEW.json').read_text());sb=json.loads((A/'source_reviews/SEVENTH_INDEPENDENT_BINDINGS.json').read_text())
need(review['status']=='PASS_FIVE_NINE_SEVENTH37_SOURCE_CONTROL_REVIEW_INACTIVE' and review['blocking_findings']==[] and sr['status']=='PASS_UNCOMPILED' and sr['candidate']['commit']=='526cf36166337259f0cc64c71f959fdff0282453' and sb['complete_candidate_source']==source.decode() and sb['complete_literal_audit']==audit.decode(),'actual source and controls genuinely reviewed before original execution')
ss=source.decode();aa=audit.decode();start=ss.index('theorem '+ep.rsplit('.',1)[1]+'\n')+len('theorem '+ep.rsplit('.',1)[1]+'\n');literal=ss[start:ss.index(':= by',start)].rstrip();al=aa[aa.index('example\n')+len('example\n'):aa.index(' :=\n')].rstrip()
need(review['full_contract']['binders']==19 and review['full_contract']['premises']==16 and review['full_contract']['full_source_type']==literal and review['full_contract']['literal_audit_type']==al and review['full_contract']['full_audit']==aa,'full original19/16 theorem and exact expanded audit')
need(re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',aa)==[ep] and not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b|#eval|run_cmd|run_tac',ss),'single full imported endpoint with no admissions or alternate execution')
logfile=(R/'ORIGINAL_JOB.log').read_bytes();need(len(logfile)==3454608 and sha(logfile)=='8c710f6cdbf4a117d721d10c4f2c1c40ef7ea1238a42926ea52d4100e269abd3','whole once-acquired original job log')
records=[]
for line in logfile.decode().splitlines():
 if 'P196_EVIDENCE_JSON ' in line:
  tail=line.split('P196_EVIDENCE_JSON ',1)[1]
  if tail.startswith('{'):records.append(json.loads(tail))
complete=[x for x in records if x['kind']=='complete'];need(len(complete)==1,'one original complete projection marker');comp=complete[0]
need(comp['transport_complete'] is True and comp['all_expected_members_present'] is True and comp['missing_files']==[] and comp['recorded_job_status']=='success' and comp['native_acceptance_claimed'] is False and comp['original_inner_archive']=={'bytes':len(inner),'sha256':sha(inner)},'complete original byte transport bound to the same sealed archive')
projection=[];chunk_count=0
for row in [x for x in records if x['kind']=='file']:
 chunks=sorted([x for x in records if x['kind']=='chunk' and x['path']==row['path']],key=lambda x:x['index']);need(len(chunks)==row['chunks'] and [x['index'] for x in chunks]==list(range(len(chunks))),'complete original projected chunks '+row['path']);parts=[]
 for c in chunks:
  b=base64.b64decode(c['base64'],validate=True);need(len(b)==c['bytes'] and sha(b)==c['sha256'] and c['offset']==c['index']*24576,'exact original projected chunk '+row['path']+'/'+str(c['index']));parts.append(b);chunk_count+=1
 b=b''.join(parts);zi=z.getinfo(row['path']);need(b==z.read(zi) and len(b)==row['bytes'] and sha(b)==row['sha256'] and row['crc32']==format(zi.CRC,'08x') and row['original_zip_mode']==stat.S_IMODE(zi.external_attr>>16),'complete original projection bytes and modes '+row['path']);projection.append({k:v for k,v in row.items() if k!='kind'})
need(len(projection)==9 and chunk_count==110 and projection==comp['files'],'exact9-file/110-chunk original complete projection')
need(os.getxattr(Z,'user.library-file-id').decode()=='libfile_1edfbd497a708191817391da2f0b5c34' and os.getxattr(Z,'user.library-file-version').decode()=='0','persistent exact original Library custody')
for n in [rn,mn,intake,source_member,audit_member,object_member,'r64-five-nine-seventh-native-controller.log','r64-five-nine-seventh-bootstrap.log','r64-five-nine-seventh-runtime-bootstrap-status.json','r64-five-nine-seventh-runtime-hydration.json']:save('original/'+n,z.read(n))
savej('ROOT_CHECKS.json',{'schema':1,'status':'PASSED_COMPLETE_ORIGINAL_NATIVE_CUSTODY','checks':checks,'old_native_reexecution':False})
savej('PROJECTION_BINDINGS.json',{'schema':1,'files':projection,'complete':comp,'chunks':chunk_count,'all_original_bytes_verified':True})
outcome={'schema':1,'status':'ACCEPTED_EXACT_ONE_ENDPOINT','P196_status':'UNDECIDED','original':{'run_id':51865480080,'job_id':160350096304,'run_attempt':1,'head_sha':head,'head_branch':rm['head_branch'],'event':'push','artifact_id':17879800828,'outer_archive':info(outer),'inner_archive':info(inner),'job_log':info(logfile),'log_acquisition_attempts':1,'artifact_acquisition_attempts':1},'scope':scope,'module':mod,'endpoint':ep,'original_binders':19,'original_premises':16,'source':info(source),'audit':info(audit),'object':{**info(object_bytes),'hosted_git_blob':info(object_bytes)['git_blob'],'original_zip_mode':420,'raw_hosted_readback_commit':host['full_raw_readback_commit'],'raw_full_readback_passed':True},'axioms':{ep:['propext','Classical.choice','Quot.sound']},'original_trace_sha256':None,'original_canonical_replay_key':None,'original_source_mode':420,'original_object_mode':420,'stages':[{k:v for k,v in s.items() if k!='postcheck'} for s in r['stages']],'full_public_type':literal,'full_literal_audit_type':al,'all37_original_inputs_preserved':True,'original35_and36_roots_preserved':True,'all5151_runtime_entries_preserved':True,'root_checks':len(checks),'archive_members':884,'manifest_payloads':883,'all732_activated_bootstrap_bodies_exact':True,'original_projection_files':9,'original_projection_chunks':110,'library_file_id':'libfile_1edfbd497a708191817391da2f0b5c34','prior_failed_originals_preserved':['94a623afb7fb30c8d5a4e37eb115e67d1beb1bb3','84581fecb2882d8dd29f7fc50fb2e6b8e556f322'],'scope_qualification':'Only the original full19/16 actual196 conditional support theorem is accepted. This does not resolve P196 or establish unrestricted realizability of every surviving support tuple. The earlier timeout location remains unknown; the current source simply has an observed successful original run.','current_native_reexecutions':0,'old_native_reexecutions':0,'canonical_key_updates':0,'main_mutations':0}
savej('OUTCOME.json',outcome)
save('ORIGINAL_JOB.log',logfile);save('ORIGINAL_METADATA.json',(R/'ORIGINAL_METADATA.json').read_bytes());save('OBJECT_HOSTING.json',(R/'OBJECT_HOSTING.json').read_bytes());save('OBJECT_TRANSPORT_INITIAL_FAILURE.json',(R/'OBJECT_TRANSPORT_INITIAL_FAILURE.json').read_bytes());save('verify_original.py',Path(__file__).read_bytes())
rows=[{'file':p.relative_to(P).as_posix(),**info(p.read_bytes()),'mode':'100644','encoding':'base64' if p.suffix=='.olean' else 'utf-8'} for p in sorted(P.rglob('*')) if p.is_file()]
(R/'PUBLICATION_ROWS.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps({'status':outcome['status'],'checks':len(checks),'files':len(rows),'object':outcome['object'],'projection_files':len(projection),'projection_chunks':chunk_count,'complete_outer_bytes':len(outer),'complete_manifest':883,'all_bootstrap':732,'source':outcome['source'],'audit':outcome['audit']}))
