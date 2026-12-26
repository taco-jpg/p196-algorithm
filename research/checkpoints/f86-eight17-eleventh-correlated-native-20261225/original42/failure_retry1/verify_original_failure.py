#!/usr/bin/env python3
"""Data-only custody verification of the already acquired original Eight17 retry1.
No Lean, model, project helper, controller, checker binary, provider or ref action.
TRANSFER_PRIVATE is deliberately neither read nor published.
"""
from pathlib import Path, PurePosixPath
import base64, hashlib, io, json, os, shutil, stat, zipfile, zlib

ROOT=Path('/home/agent/root_eight17_retry1_original_51875381058')
WORK=Path('/home/agent/cap_eight17_retry1_failure_intake_0001')
OUT=WORK/'packet'
OUT.mkdir(parents=True,exist_ok=True)
HEAD='75a60711d33dfbd8907c056723700d785fdbaa0a'
MODULE='P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSeventeen'
SHORT=MODULE.rsplit('.',1)[1]
PREFIX='r64-eight17-native'
checks=[]
def check(name,passed,detail=None):
    row={'name':name,'pass':bool(passed)}
    if detail is not None: row['detail']=detail
    checks.append(row)
def pin(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
      'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def load(path): return json.loads(path.read_bytes())
def dump(path,value):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(value,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')
def copy_bytes(source,dest):
    dest.parent.mkdir(parents=True,exist_ok=True)
    dest.write_bytes(source.read_bytes())
    check('published exact copy:'+str(dest.relative_to(OUT)),dest.read_bytes()==source.read_bytes())

metadata=load(ROOT/'ORIGINAL_METADATA.json')
materialized=load(ROOT/'MATERIALIZED_METADATA.json')
library=load(ROOT/'LIBRARY_RECEIPT.json')
git=load(WORK/'ACTUAL_NATIVE_TREE.json')
check('original run identity',metadata['run']['id']==51875381058 and metadata['run']['head_sha']==HEAD and metadata['run']['run_attempt']==1)
check('original job identity',metadata['original_job_id']==160381993161)
check('original completed failure',metadata['run']['status']=='completed' and metadata['run']['conclusion']=='failure')
check('one original acquisition each',metadata['original_log_requests']==1 and metadata['original_artifact_requests']==1)
check('original artifact identity',metadata['artifacts']['artifacts'][0]['id']==17883905842)
outer_path=ROOT/'P196_Eight17_Retry1_Original_51875381058.zip'
outer=outer_path.read_bytes()
check('exact outer archive',len(outer)==6480386 and pin(outer)['sha256']=='9d4ff0895ea8787cee8cfb2131bbc43eb44edeef96def6f98a6e60ff45f8f1eb')
with zipfile.ZipFile(io.BytesIO(outer)) as oz:
    check('single original inner member',oz.namelist()==['r64-eight17-native-evidence.zip'])
    inner=oz.read('r64-eight17-native-evidence.zip')
check('original inner exact local bytes',inner==(ROOT/'r64-eight17-native-evidence.zip').read_bytes())
check('original inner pin',len(inner)==6665829 and pin(inner)['sha256']=='12d03d4b23a0c7c592ab045f9efaf0a2b928cd218cb6e88e0cecfe273e2f69f4')
members=[]
with zipfile.ZipFile(io.BytesIO(inner)) as iz:
    names=iz.namelist()
    check('859 unique original members',len(names)==859 and len(set(names))==859)
    check('no unsafe paths',all(not PurePosixPath(x).is_absolute() and '..' not in PurePosixPath(x).parts and '\\' not in x for x in names))
    check('private transfer absent',all('TRANSFER_PRIVATE' not in x for x in names))
    contents={}
    materials={r['path']:r for r in materialized['members']}
    for zi in iz.infolist():
        b=iz.read(zi.filename)
        contents[zi.filename]=b
        local=ROOT/'original'/zi.filename
        mode=(zi.external_attr>>16)&0o7777
        p=pin(b); crc=f'{zlib.crc32(b)&0xffffffff:08x}'
        check('CRC:'+zi.filename,(zlib.crc32(b)&0xffffffff)==zi.CRC)
        check('byte count:'+zi.filename,len(b)==zi.file_size)
        check('full extracted bytes:'+zi.filename,local.is_file() and local.read_bytes()==b)
        prior=materials.get(zi.filename,{})
        check('root materialization pin:'+zi.filename,prior.get('bytes')==len(b) and prior.get('sha256')==p['sha256'] and prior.get('crc32')==crc and prior.get('original_mode')==mode)
        members.append({'path':zi.filename,**p,'original_zip_mode':mode,'crc32':crc,'current_extracted_lstat_mode':stat.S_IMODE(local.lstat().st_mode)})
manifest_name='r64-eight17-native-export-manifest.json'
manifest=json.loads(contents[manifest_name])
check('original export status failed',manifest['job_status']=='failure')
check('exact858 export payload names',set(manifest['members'])==set(contents)-{manifest_name} and len(manifest['members'])==858)
for path,decl in manifest['members'].items():
    check('export manifest:'+path,pin(contents[path])['sha256']==decl['sha256'] and len(contents[path])==decl['bytes'])
check('export no old binary roots',manifest['old_import_roots_exported'] is False and manifest['provider_cache_exported'] is False and manifest['runtime_binary_archive_exported'] is False)
bootstrap='r64-eight17-bootstrap/'
bt={r['path']:r for r in git['tree']['tree'] if r['type']=='blob'}
check('native Git head and tree',git['commit']['sha']==HEAD and git['commit']['tree']['sha']=='a5c8f56f0d9d4ab3b3d8aefce9f589871b5333a7')
check('native packet complete771',git['tree']['truncated'] is False and len(bt)==771)
boot={path[len(bootstrap):]:b for path,b in contents.items() if path.startswith(bootstrap)}
check('exact actual bootstrap path set',set(boot)==set(bt))
bootstrap_rows=[]
for path,b in boot.items():
    g=bt[path];p=pin(b)
    check('actual native Git bootstrap:'+path,p['git_blob_sha1']==g['sha'] and p['bytes']==g['size'] and g['mode']=='100644')
    bootstrap_rows.append({'path':path,**p,'git_mode':g['mode'],'actual_git_blob':g['sha']})
pins=json.loads(boot['gate_pins.json'])
check('770 operative file pins',len(pins['files'])==770)
check('exact gate self-exclusion',set(pins['files'])==set(boot)-{'gate_pins.json'})
for path,h in pins['files'].items():
    check('operative hash:'+path,pin(boot[path])['sha256']==h)
check('exact f2 native scope',pins['native_task_fence']==2 and pins['new_scope']=={'accepted_inputs':42,'new_modules':1,'new_endpoints':1,'native_stages':3})
check('exact unchanged process limits',pins['limits']=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864})
run_name=PREFIX+'/evidence/run.json'
log_name=PREFIX+'/evidence/'+SHORT+'.compile.log'
source_name=PREFIX+'/lean/P196/Actual196NongrowthAdjacency/'+SHORT+'.lean'
audit_name=PREFIX+'/lean/Audits/'+SHORT+'.lean'
run=json.loads(contents[run_name])
check('actual original source commit',run['source_commit']==HEAD)
check('original pins binding',run['pins_sha256']==pin(boot['gate_pins.json'])['sha256'])
check('one failed compile only',run['status']=='failed' and len(run['stages'])==1 and run['stages'][0]['stage']=='compile' and run['stages'][0]['module']==MODULE)
stage=run['stages'][0]
check('actual return code and duration',stage['returncode']==-6 and stage['seconds']==12.495926419)
check('exact complete stack overflow log',contents[log_name]==b'\nStack overflow detected. Aborting.\n' and pin(contents[log_name])['sha256']=='1d585ca2457f796085080a27322dcd6d72331a0c7c93241d4a9ac6067ede21bd' and stage['log_sha256']==pin(contents[log_name])['sha256'])
check('no accepted targets or objects',run['targets']==[] and stage['postcheck']['new_object_hashes']=={} and not any(x.startswith(PREFIX+'/objects/') for x in contents))
check('no replay or audit logs',PREFIX+'/evidence/'+SHORT+'.official_replay.log' not in contents and PREFIX+'/evidence/'+SHORT+'.imported_audit.log' not in contents)
check('exact staged source',pin(contents[source_name])['sha256']=='65c0ede6407804f9af891db97d41052bdfb8d8842de5c156f08ae89ee2d704af' and len(contents[source_name])==30382)
check('exact original full audit',pin(contents[audit_name])['sha256']=='31bc34c3559bbe8aeee1f8a925f86cb71db6855a279cec148b9c1652a831a236' and len(contents[audit_name])==1775)
check('operative target source exact',contents[source_name]==boot[pins['targets'][0]['source_file']])
check('operative target audit exact',contents[audit_name]==boot[pins['targets'][0]['audit_file']])
check('one native process, no old proof execution',run['native_processes_started']==1 and run['old_source_compilations']==0 and run['old_replays']==0 and run['canonical_key_updates']==0)
for label,post in [('compile',stage['postcheck']),('latest',run['latest_postcheck']),('failure',run['failure_postcheck'])]:
    check(label+' overall preservation',post['status']=='passed' and post['accepted_import_count']==42 and post['actual_link_count']==42 and post['new_object_hashes']=={} and post['failures']==[])
for label,post in [('compile',stage['postcheck']),('latest',run['latest_postcheck'])]:
    check(label+' restored-object guard',post['restored_objects']['status']=='passed' and post['restored_objects']['count']==42 and post['mode_failures']==[])
for label,rt in [('before',run['runtime_inventory_before_native']),('compile',stage['postcheck']['runtime']),('latest',run['latest_postcheck']['runtime']),('failure',run['failure_runtime_postcheck'])]:
    check(label+' full runtime guard',rt['status']=='passed' and rt['actual_entries']==5151 and rt['manifest_sha256']=='7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9' and rt['missing']==[] and rt['extra']==[] and rt['changed']==[] and rt['expected_records_sha256']==rt['actual_records_sha256'])
check('failure mode guard',run['failure_import_modes']['status']=='passed')
check('historical unknown compiler and Std retained',run['original_compiler_binary_sha256'] is None and run['original_full_std_inventory'] is None and run['original_unknown_runtime_fields_preserved'] is True)
accepted=json.loads(boot['accepted_imports.json'])
check('exact42 imported identities',len(accepted['imports'])==42 and len(run['accepted_import_snapshot'])==42 and len(run['accepted_import_links'])==42)
for row in accepted['imports']:
    path=row['module'].replace('.','/')+'.olean'
    check('original input snapshot:'+row['module'],run['accepted_import_snapshot'].get(path)==row['object']['sha256'] and run['accepted_import_links'][path]['object_sha256']==row['object']['sha256'])
parts=[load(p) for p in sorted((ROOT/'log_parts').glob('*.json'))]
check('eight preserved original job-log parts',len(parts)==8 and all(isinstance(x,str) for x in parts))
job=(ROOT/'ORIGINAL_JOB.log').read_bytes()
check('complete original job-log reconstruction',''.join(parts).encode('utf-8')==job and len(''.join(parts))==metadata['log_characters'])
check('exact original job-log pin',len(job)==391000 and pin(job)['sha256']=='473a7bb9fb5c10d5a1a7fcec2ae93e231305052e35e61ca81778ccaf94ee7070')
frames=[]
for line in job.decode('utf-8').splitlines():
    if 'P196_EVIDENCE_JSON ' not in line: continue
    tail=line.split('P196_EVIDENCE_JSON ',1)[1]
    if tail.startswith('{'): frames.append(json.loads(tail))
complete=[x for x in frames if x['kind']=='complete']
fileframes=[x for x in frames if x['kind']=='file']
chunks=[x for x in frames if x['kind']=='chunk']
check('complete six-file fifteen-chunk projection',len(complete)==1 and len(fileframes)==6 and len(chunks)==15)
done=complete[0]
check('original projection sealed archive binding',done['original_inner_archive']=={'bytes':len(inner),'sha256':pin(inner)['sha256']} and done['transport_complete'] is True and done['recorded_job_status']=='failure')
check('projection no acceptance claim',done['native_acceptance_claimed'] is False and done['projected_partial_objects_are_not_accepted'] is True)
for f in fileframes:
    path=f['path']; group=sorted([x for x in chunks if x['path']==path],key=lambda x:x['index'])
    check('projection chunk count:'+path,len(group)==f['chunks'])
    pieces=[]
    for i,ch in enumerate(group):
        b=base64.b64decode(ch['base64'],validate=True)
        check('projection chunk:'+path+':'+str(i),ch['index']==i and ch['offset']==i*24576 and len(b)==ch['bytes'] and pin(b)['sha256']==ch['sha256'])
        pieces.append(b)
    data=b''.join(pieces)
    check('projection original exact:'+path,data==contents[path] and len(data)==f['bytes'] and pin(data)['sha256']==f['sha256'])
check('exact three missing outputs',len(done['missing_files'])==3 and set(x['path'] for x in done['missing_files'])==set(done['expected_paths'])-set(x['path'] for x in fileframes))
check('all missing outputs truly absent',all(x['path'] not in contents for x in done['missing_files']))
check('Library receipt exact original',library['status']=='succeeded' and library['library_file_id']=='libfile_e0a655ea98248191a99be41541ed7a3f' and library['current_version_number']==0 and library['file_size_bytes']==len(outer))
attrs={k:os.getxattr(outer_path,k).decode() for k in os.listxattr(outer_path)}
check('original Library attrs',attrs.get('user.library-file-id')==library['library_file_id'] and attrs.get('user.library-file-version')=='0')
# Preserve exact original text evidence; the whole original archive remains in Library.
for name in ['ORIGINAL_METADATA.json','MATERIALIZED_METADATA.json','LIBRARY_RECEIPT.json','ORIGINAL_JOB.log']:
    copy_bytes(ROOT/name,OUT/name)
for part in sorted((ROOT/'log_parts').glob('*.json')):
    copy_bytes(part,OUT/'log_parts'/part.name)
selected=['r64-eight17-bootstrap.log','r64-eight17-native-controller.log',manifest_name,run_name,log_name,source_name,audit_name,'runtime-evidence/job_outcomes.json']
for name in selected:
    copy_bytes(ROOT/'original'/name,OUT/'original'/name)
copy_bytes(WORK/'ACTUAL_NATIVE_TREE.json',OUT/'ACTUAL_NATIVE_TREE.json')
copy_bytes(Path(__file__),OUT/'verify_original_failure.py')
dump(OUT/'ORIGINAL_BYTE_PROJECTION.json',{'schema':1,'file_records':fileframes,'completion':done,'decoded_chunks':len(chunks),'all_chunks_verified':True,'no_reacquisition':True})
history={'schema':1,'reviewer':'root/cap_continuation','source_authorship':'Reviewer authored the staged seventeen_one_model source transformation now observed to fail. This custody report is evidence validation, not independent source approval.','initial_read_only_inspection_errors':['len() applied to integer projection member count','items() applied to string job-log part','index 0 applied to dictionary export members'],'correction':'Inspect actual JSON shapes; no original file was modified and no project code was executed.','excluded_private_file':'TRANSFER_PRIVATE.json was not read or published.','native_or_model_actions':0,'provider_or_artifact_acquisitions':0,'ref_mutations':0}
dump(OUT/'VERIFIER_HISTORY.json',history)
outcome={'schema':1,'status':'FAILED_ORIGINAL_COMPILE_STACK_OVERFLOW_NO_ACCEPTANCE','original':{'run_id':51875381058,'job_id':160381993161,'attempt':1,'head_sha':HEAD,'artifact_id':17883905842,'branch':metadata['run']['head_branch'],'root_original_log_acquisitions':1,'root_original_artifact_acquisitions':1,'verifier_original_acquisitions':0},'scope':run['scope'],'actual_stages':run['stages'],'source':pin(contents[source_name]),'audit':pin(contents[audit_name]),'compile_log':pin(contents[log_name]),'compile_log_text':contents[log_name].decode(),'new_object':None,'replay_performed':False,'imported_audit_performed':False,'endpoint_accepted':False,'faulting_declaration':'UNKNOWN_NO_PROGRESS_MARKERS','staged_replacement_resolved_crash':False,'outer_archive':pin(outer),'inner_archive':pin(inner),'Library':library,'archive_members':859,'export_payloads':858,'actual_bootstrap_files':771,'operative_pins':770,'original_inputs':42,'original_runtime_entries':5151,'preserved_unknowns':{'original_compiler_binary_sha256':None,'original_full_std_inventory':None},'mode_qualification':'ZIP modes retain historical observations. Extracted local lstat modes are separately recorded, not substituted for original provenance.','authorship':history['source_authorship'],'diagnosis_qualification':'The exact failed log does not localize a theorem or prove a recursion cause. No second native or model run occurred during this custody verification.'}
dump(OUT/'OUTCOME.json',outcome)
bindings={'schema':1,'status':'PASS_COMPLETE_ORIGINAL_BYTE_CUSTODY' if all(x['pass'] for x in checks) else 'FAILED_CUSTODY_CHECKS','checks':checks,'check_count':len(checks),'failed':[x for x in checks if not x['pass']],'original_member_rows':members,'actual_bootstrap_rows':bootstrap_rows,'outer_archive':pin(outer),'inner_archive':pin(inner),'job_log':pin(job),'original_library_attrs':attrs,'projection_file_rows':fileframes,'missing_output_rows':done['missing_files'],'current_native_admission_claimed':False}
dump(OUT/'ORIGINAL_BINDINGS.json',bindings)
(OUT/'README.md').write_text('# Eight17 retry1 original failure\n\nComplete data-only custody of the original 51875381058/1 failure. The sole compile returned -6 after 12.495926419 seconds; its 36-byte log contains only a stack-overflow message. No declaration is localized and no object, replay, imported audit or endpoint is accepted. All original input/runtime guards passed. The complete original archive remains in its exact Library version; every archive member, export record, native bootstrap blob and projected byte was checked. TRANSFER_PRIVATE is excluded. The verifier authored the staged source and makes no independent source-approval claim here.\n',encoding='utf-8')
published=[]
for p in sorted(OUT.rglob('*')):
    if p.is_file():published.append({'path':p.relative_to(OUT).as_posix(),**pin(p.read_bytes())})
dump(WORK/'PUBLICATION_FILES.json',published)
print(json.dumps({'status':bindings['status'],'checks':len(checks),'failed':bindings['failed'],'files':len(published),'bytes':sum(x['bytes'] for x in published),'root':str(OUT)}))
if bindings['failed']:raise SystemExit(1)

