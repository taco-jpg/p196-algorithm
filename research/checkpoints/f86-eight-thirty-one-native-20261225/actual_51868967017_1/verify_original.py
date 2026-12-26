#!/usr/bin/env python3
"""Verify already acquired Eight31 original as data. Never execute archive code."""
from pathlib import Path, PurePosixPath
import ast, base64, gzip, hashlib, io, json, re, stat, zipfile, zlib

R=Path('/home/agent/audit_eight31_original_custody_0001')
O=Path('/home/agent/root_eight31_retry1_original_51868967017')
HEAD='cacd758dd44e51c1389ca096b538597430f66b7a'
BOOT='r64-eight-thirty-one-bootstrap/'
WORK='r64-eight-thirty-one-native/'
MOD='P196.Actual196NongrowthAdjacency.OuterElevenTenEighthThirtyOneSupport'
STEM=MOD.rsplit('.',1)[1]
ENDPOINT=MOD+'.actual196_0001000_ten_eighth_thirty_one_support'
RUNTIME_SHA='7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'
RUNTIME_RECORDS='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229'
OBJECT_SHA='eccef00145cc7640b78694afd05de0b15468023900a17be2e0f5bc10334074d6'
checks=[]
def check(label,ok,detail=None):checks.append({'check':label,'passed':bool(ok),**({'detail':detail} if detail is not None else {})})
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def unique(pairs):
    d={}
    for k,v in pairs:
        if k in d:raise ValueError('Duplicate JSON key: '+k)
        d[k]=v
    return d
def parse(b):return json.loads(b,object_pairs_hook=unique)
def ptr(d,p):
    for key in p.strip('/').split('/'):
        key=key.replace('~1','/').replace('~0','~');d=d[int(key)] if isinstance(d,list) else d[key]
    return d
metadata=parse((O/'ORIGINAL_METADATA.json').read_bytes());library=parse((O/'LIBRARY_RECEIPT.json').read_bytes());hosting=parse((O/'OBJECT_HOSTING.json').read_bytes())
outer=(O/'P196_Eight31_Retry1_Original_51868967017.zip').read_bytes();op=pin(outer)
check('exact original outer archive',op['bytes']==9214333==metadata['expected_outer_bytes'] and op['sha256']=='9822e0261df9e88eea5af1c469c0d773b8ff6eee0f51eac0d52429fc2f6b0b00'==metadata['expected_outer_sha256'])
with zipfile.ZipFile(io.BytesIO(outer)) as z:
    oi=z.infolist();check('sole original outer member',len(oi)==1 and oi[0].filename=='r64-eight-thirty-one-native-evidence.zip')
    inner=z.read(oi[0]);check('outer member CRC',zlib.crc32(inner)&0xffffffff==oi[0].CRC and len(inner)==oi[0].file_size)
ip=pin(inner);check('original materialized inner exact',(O/'artifact/r64-eight-thirty-one-native-evidence.zip').read_bytes()==inner)
payload={};infos={};archive_rows=[]
with zipfile.ZipFile(io.BytesIO(inner)) as z:
    entries=z.infolist();names=[x.filename for x in entries];check('879 original unique entries',len(entries)==879 and len(set(names))==879)
    for info in entries:
        n=info.filename;path=PurePosixPath(n);safe=not path.is_absolute() and '..' not in path.parts and path.as_posix()==n and '\\' not in n and not info.is_dir() and stat.S_IFMT(info.external_attr>>16) in (0,stat.S_IFREG)
        check('safe regular original member '+n,safe)
        b=z.read(info);payload[n]=b;infos[n]=info
        check('original CRC and size '+n,len(b)==info.file_size and zlib.crc32(b)&0xffffffff==info.CRC)
        local=O/'original'/n;check('exact existing local original '+n,local.is_file() and not local.is_symlink() and local.read_bytes()==b)
        archive_rows.append({'path':n,**pin(b),'original_zip_mode':stat.S_IMODE(info.external_attr>>16),'crc32':format(info.CRC,'08x'),'compression':info.compress_type,'compressed_bytes':info.compress_size})
def raw(n):return payload[n]
def j(n):return parse(raw(n))
manifest_name='r64-eight-thirty-one-native-export-manifest.json';manifest=j(manifest_name)
check('complete878-member export census',len(manifest['members'])==878 and set(manifest['members'])==set(payload)-{manifest_name})
check('original exporter has zero omissions',manifest['omitted_regular_files']==[] and manifest['job_status']=='success')
check('old object/provider roots not exported',manifest['old_import_roots_exported'] is False and manifest['provider_cache_exported'] is False and manifest['runtime_binary_archive_exported'] is False)
for n,spec in manifest['members'].items():check('original export content hash '+n,{'bytes':len(raw(n)),'sha256':pin(raw(n))['sha256']}==spec)
bootstrap={n[len(BOOT):]:b for n,b in payload.items() if n.startswith(BOOT)}
actual=parse((R/'ACTUAL_ACTIVATION_TREE.json').read_bytes());actual_rows={r['path']:r for r in actual['tree'] if r['type']=='blob'}
check('all787 actual activation blobs exported',len(bootstrap)==len(actual_rows)==787 and set(bootstrap)==set(actual_rows) and actual['truncated'] is False)
for n,b in bootstrap.items():
    r=actual_rows[n];check('actual activation Git identity '+n,pin(b)['git_blob_sha1']==r['sha'] and len(b)==r['size'] and r['mode']=='100644')
pins=parse(bootstrap['gate_pins.json']);review=parse(bootstrap['INDEPENDENT_CONTROL_REVIEW.json']);source_review=parse(bootstrap['source_reviews/OuterElevenTenEighthThirtyOneSupport.json']);target=pins['targets'][0]
scope={'accepted_inputs':43,'new_modules':1,'new_endpoints':1,'native_stages':3}
check('enabled exact43/1/1/3',pins['enabled'] is True and pins['new_scope']==scope and len(pins['targets'])==1 and target['module']==MOD and target['endpoints']==[ENDPOINT])
check('exact786 payload pins',len(pins['files'])==786 and set(pins['files'])==set(bootstrap)-{'gate_pins.json'})
for n,sha in pins['files'].items():check('all original payload pins '+n,pin(bootstrap[n])['sha256']==sha)
check('genuine current Cap control review byte exact',bootstrap['INDEPENDENT_CONTROL_REVIEW.json']==(R/'GENUINE_CONTROL_REVIEW.json').read_bytes() and pin(bootstrap['INDEPENDENT_CONTROL_REVIEW.json'])['sha256']=='b37626d7d1f8879cbc0ebbc2a227ef39944b5d114414073692bd84c3bf07b7a2')
check('genuine controls exact approved boundaries',review['schema']==1 and review['status']=='PASS_EIGHT_THIRTY_ONE43_SOURCE_CONTROL_REVIEW_INACTIVE' and review['approved_scope']==scope and review['approved_limits']==pins['limits'] and review['approved_immutable_input_sha256']=={n:h for n,h in pins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'} and review['reviewer']['candidate_author']=='root/audit_existing' and review['reviewer']['agent']=='root/cap_continuation')
check('genuine four code pins',len(review['approved_code_sha256'])==4 and all(pins['files'][n]==h for n,h in review['approved_code_sha256'].items()))
check('operative two-field descriptor',pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':pins['files']['INDEPENDENT_CONTROL_REVIEW.json']})
check('exact active workflow',bootstrap['WORKFLOW.yml']==(R/'ACTUAL_WORKFLOW.yml').read_bytes() and pin(bootstrap['WORKFLOW.yml'])['sha256']==review['approved_workflow_sha256'])
claim=parse(bootstrap['ACTUAL_NATIVE_CLAIM.json'])['task'];check('original launch retains f2',pins['native_task_fence']==claim['fence']==2 and claim['agentNumber']==64 and claim['owner']=='bowen' and claim['taskId']=='p196-r64-eight-thirty-one-native-43-1-1')

run=j(WORK+'evidence/run.json');mrun=metadata['run'];job=metadata['jobs']['jobs'][0];artifact=metadata['artifacts']['artifacts'][0]
check('one original push attempt/provider success',mrun['id']==51868967017 and mrun['run_attempt']==1 and mrun['event']=='push' and mrun['head_sha']==HEAD and mrun['head_branch']=='research/f86-eight-thirty-one-retry1-native-20261225' and mrun['conclusion']==job['conclusion']=='success' and job['id']==160361251231 and job['run_id']==mrun['id'])
check('original artifact metadata joins',artifact['id']==17881261653 and artifact['workflow_run']['id']==mrun['id'] and artifact['workflow_run']['head_sha']==HEAD and artifact['digest']=='sha256:'+op['sha256'] and artifact['size_in_bytes']==len(outer))
check('single collection and explicit missing job log',metadata['original_artifact_acquisitions']==1 and metadata['original_log_acquisition_attempts']==1 and metadata['original_log_available'] is False and metadata['log_failure']=='Transport closed; no retry authorized or performed')
check('Library exact original custody',library['library_file_id']=='libfile_2205d28600488191b5f267e25ae8af88' and library['current_version_number']==0 and library['file_size_bytes']==len(outer) and library['status']=='succeeded')
check('actual run source and pins',run['source_commit']==HEAD and run['pins_sha256']==pin(bootstrap['gate_pins.json'])['sha256'] and run['status']=='passed' and run['scope']==scope)
check('exact three new process launches',run['native_processes_started']==run['native_launch_attempts']==len(run['stages'])==3 and len(run['targets'])==1)
check('no old proof or ledger action',run['old_source_compilations']==run['old_replays']==run['canonical_key_updates']==run['version_probes']==0 and run['canonical_activation'] is False)
check('old runtime unknowns remain unknown',run['original_compiler_binary_sha256'] is None and run['original_full_std_inventory'] is None and run['original_unknown_runtime_fields_preserved'] is True)
accepted=run['targets'][0];check('actual selected target source audit object',accepted['module']==MOD and accepted['status']=='passed' and accepted['source_sha256']==target['source_sha256']=='fdb35f9f0e4ec4ff950a95d6c99d8fab51b725ab198b00c375317764cad97138' and accepted['audit_sha256']==target['audit_sha256']=='f792d74cce0a7779671fe84e460bd94289415caaa9d2354393ba34334f140125' and accepted['object_sha256']==OBJECT_SHA)
check('exact standard axioms and null standalone keys',accepted['endpoint_axioms']=={ENDPOINT:['propext','Classical.choice','Quot.sound']} and accepted['trace_sha256'] is None and accepted['canonical_replay_key'] is None)
object_name=WORK+'objects/'+MOD.replace('.','/')+'.olean';ob=raw(object_name);check('full original object identity',pin(ob)=={'bytes':7959936,'sha256':OBJECT_SHA,'git_blob_sha1':'341dfdd4392d534bf96913a0182dbd29e84e300d'})
check('only one selected object exported',manifest['allowed_new_objects']==[object_name] and [n for n in payload if n.endswith('.olean')]==[object_name])
source_name=WORK+'lean/'+MOD.replace('.','/')+'.lean';audit_name=WORK+'lean/Audits/'+STEM+'.lean'
source=raw(source_name).decode();audit=raw(audit_name).decode();check('actual source and audit exact frozen originals',raw(source_name)==bootstrap[target['source_file']] and raw(audit_name)==bootstrap[target['audit_file']] and len(raw(source_name))==96320 and len(raw(audit_name))==2965)
check('current genuine source review exact',source_review['status']=='PASS_UNCOMPILED' and source_review['candidate']['commit']=='39d887d0805f21fb72b3f7a9bab79dca91dd38c8' and source_review['source']['sha256']==target['source_sha256'] and source_review['audit']['sha256']==target['audit_sha256'] and source_review['endpoint']==ENDPOINT)
marker='theorem '+ENDPOINT.rsplit('.',1)[1];lit=source.split(marker,1)[1].split(' := by',1)[0];alit=re.split(r'(?m)^example\b',audit)[1].split(' :=',1)[0];endpoint=parse(bootstrap['ENDPOINTS.json'])['endpoints'][0]
check('full literal17/14 audit exact',endpoint['literal_type']==lit and endpoint['audit_literal_type']==alit and re.sub(r'\s','',lit)==re.sub(r'\s','',alit) and endpoint['original_binders']==17 and endpoint['original_premises']==14 and pin(lit.encode())['sha256']==endpoint['literal_type_sha256'])
check('single source declaration and imported audit',source.count(marker)==1 and len(re.findall(r'(?m)^theorem\s+',source))==1 and len(re.findall(r'(?m)^example\b',audit))==1 and re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',audit)==[ENDPOINT] and re.findall(r'^import (\S+)',audit,re.M)==[MOD])

manifest_inputs=parse(bootstrap['accepted_imports.json']);imps=manifest_inputs['imports'];intake=j(WORK+'evidence/imports/intake.json');current={r['module']:r for r in imps};intake_rows={r['module']:r for r in intake['modules']}
check('complete43 accepted input census',len(imps)==len(current)==len(intake_rows)==run['accepted_import_count']==43 and set(current)==set(intake_rows) and intake['status']=='passed' and intake['native_commands_run']==0 and intake['context_conflicts']==[])
check('exact actual intake digest',pin(raw(WORK+'evidence/imports/intake.json'))['sha256']==run['intake_sha256'] and intake['manifest_sha256']==pin(bootstrap['accepted_imports.json'])['sha256'] and raw(WORK+'evidence/imports/accepted_imports.json')==bootstrap['accepted_imports.json'])
check('original complete43 providers preserved',run['original_acceptance_authority']==manifest_inputs['authority'] and run['original35_count']==35 and run['accepted91_count']==3 and run['accepted_prior_ten_count']==2 and run['accepted_boundary_count']==run['accepted_eight_count']==run['accepted_eight_compatibility_count']==1)
snapshot={r['module'].replace('.','/')+'.olean':r['object']['sha256'] for r in imps}
check('complete43 object snapshots exact',run['accepted_import_snapshot']==intake['object_snapshot']==snapshot and set(run['accepted_import_links'])==set(snapshot))
for name,r in current.items():
    row=intake_rows[name];src=WORK+'evidence/imports/'+name.replace('.','/')+'.lean';objpath=name.replace('.','/')+'.olean'
    check('original accepted row authority '+name,row['imports']==r['imports'] and row['source_provider']==r['source'] and row['object_provider']==r['object'] and row['original_acceptance']==r['original_acceptance'])
    check('original source bytes '+name,len(raw(src))==row['source_bytes']==r['source']['bytes'] and pin(raw(src))['sha256']==row['source_sha256']==r['source']['sha256'])
    check('original object identity and link '+name,row['object_sha256']==r['object']['sha256']==snapshot[objpath] and row['object_bytes']==r['object']['bytes'] and run['accepted_import_links'][objpath]=={'target':row['object_path'],'object_sha256':r['object']['sha256']})
    check('current readonly source mode '+name,stat.S_IMODE(infos[src].external_attr>>16)==0o444)
for i,r in enumerate(intake['receipts']):
    name=WORK+'evidence/imports/original-receipts/'+Path(r['path']).name;provider=ptr(manifest_inputs,r['manifest_pointer'])
    check('original trace/alias receipt '+str(i),provider==r['provider'] and len(raw(name))==r['bytes']==provider['bytes'] and pin(raw(name))['sha256']==r['sha256']==provider['sha256'])
check('all35 original trace/alias receipts present',len(intake['receipts'])==35)
for i,row in enumerate(intake['downloads']):
    provider=row['provider'];check('recorded original byte transfer '+str(i),row['bytes']==provider['bytes'] and row['sha256']==provider['sha256'])
graph={r['module']:r['imports'] for r in imps};graph[MOD]=target['source_imports'];check('exact44-node source graph',run['source_graph']==graph and len(graph)==44)
seen=set();visiting=set()
def visit(n):
    if n in ('Std','Init'):return
    assert n in graph and n not in visiting
    if n in seen:return
    visiting.add(n)
    for child in graph[n]:visit(child)
    visiting.remove(n);seen.add(n)
visit(MOD);check('all accepted inputs reachable without cycles',seen==set(graph))

runtime_manifest=parse(bootstrap['runtime_manifest.json']);expected={r['path']:r for r in runtime_manifest['files']};counts={t:sum(r['type']==t for r in expected.values()) for t in ['file','directory','symlink']};computed_records=pin(json.dumps(expected,sort_keys=True,separators=(',',':')).encode())['sha256']
check('full original5145 manifest and expected hash',pin(bootstrap['runtime_manifest.json'])['sha256']==RUNTIME_SHA and len(expected)==5145 and counts=={'file':4672,'directory':461,'symlink':12} and computed_records==RUNTIME_RECORDS)
check('all12 historical symlink modes unknown',all('mode' not in r and set(r)=={'path','source','source_target','target','type'} for r in expected.values() if r['type']=='symlink'))
check('current runtime receipt equal pinned runtime',run['runtime']==pins['runtime'] and raw('runtime-evidence/runtime_manifest.json')==bootstrap['runtime_manifest.json'])
limits=pins['limits'];check('unchanged configured resource envelope',limits=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864})
def runtime_check(label,row):
    check(label+' complete5151 recorded runtime',row['status']=='passed' and row['manifest_sha256']==RUNTIME_SHA and row['declared_records']==5145 and row['actual_entries']==5151 and row['declared_regular_files']==4672 and row['expected_records_sha256']==row['actual_records_sha256']==RUNTIME_RECORDS and row['missing']==row['extra']==row['changed']==[] and len(row['hydrator_parent_directories'])==6)
runtime_check('before native',run['runtime_inventory_before_native'])
def postcheck(label,row):
    check(label+' all43 objects/links and mode result',row['status']=='passed' and row['accepted_import_count']==row['actual_link_count']==43 and row['failures']==[] and row['restored_objects']=={'status':'passed','count':43} and row['mode_failures']==[] and row['new_object_hashes']=={MOD.replace('.','/')+'.olean':OBJECT_SHA})
    runtime_check(label,row['runtime'])
stages=run['stages'];check('exact three stages in order',[(r['module'],r['stage']) for r in stages]==[(MOD,s) for s in ['compile','official_replay','imported_audit']])
flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false'];nativebase='/home/runner/work/_temp/r64-eight-thirty-one-native';compiler='/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean';checker='/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker'
commands=[[compiler,*flags,'-o',nativebase+'/objects/'+MOD.replace('.','/')+'.olean',MOD.replace('.','/')+'.lean'],[checker,MOD],[compiler,*flags,'Audits/'+STEM+'.lean']]
for i,row in enumerate(stages):
    log=WORK+'evidence/'+row['log'];b=raw(log)
    check('original stage status and exact command '+row['stage'],row['status']=='passed' and row['returncode']==0 and row['command']==commands[i] and row['cwd']==nativebase+'/lean' and 0<=row['seconds']<1200 and not row.get('timeout',False))
    check('original log hash '+row['stage'],pin(b)['sha256']==row['log_sha256'] and b'sorryAx' not in b and b'error:' not in b and b'INTERNAL PANIC' not in b)
    if i!=1:
        matches=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",b.decode(),re.S)
        check('exact original axioms '+row['stage'],matches==[(ENDPOINT,'propext,\n Classical.choice,\n Quot.sound')] or len(matches)==1 and matches[0][0]==ENDPOINT and [x.strip() for x in matches[0][1].split(',')]==['propext','Classical.choice','Quot.sound'])
    postcheck('after '+row['stage'],row['postcheck'])
postcheck('terminal',run['latest_postcheck'])
check('isolated original LEAN_PATH',run['lean_path']==nativebase+'/objects' and run['project_lean_roots']==[nativebase+'/objects'])
bootstrap_log=raw('r64-eight-thirty-one-bootstrap.log').decode();check('actual original preflight receipt','preflight_passed' in bootstrap_log and '"native_processes_started": 0' in bootstrap_log)
runtime_boot=j('r64-eight-thirty-one-runtime-bootstrap-status.json');check('actual runtime bootstrap passed',runtime_boot['status']=='passed' and runtime_boot['parent_exit']==runtime_boot['download_exit']==runtime_boot['hydration_exit']==0 and runtime_boot['native_processes_started']==0)
gz=gzip.compress(ob,compresslevel=9,mtime=0);check('deterministic hosted gzip equals original bytes',pin(gz)=={'bytes':2456383,'sha256':'0b8e6b6281c22eceefdc9d6f537bd2af70ee130270f129383214372edeb55efa','git_blob_sha1':'e3f0d055d4e6777d5bd96e690610f09a62fb6ba5'} and gzip.decompress(gz)==ob)
check('honest hosted versus unhosted object identities',hosting['commit']=='f6128434ee9c1a505668a860e6c23654904ef241' and hosting['raw_original_git_blob_hosted'] is False and hosting['hosted_git_blob']=='e3f0d055d4e6777d5bd96e690610f09a62fb6ba5' and hosting['raw_original']['computed_git_blob']=='341dfdd4392d534bf96913a0182dbd29e84e300d' and hosting['raw_original']['sha256']==OBJECT_SHA and hosting['complete_hosted_file_readbacks']==1)
failed=[c for c in checks if not c['passed']]
result={'schema':1,'status':'PASS_ORIGINAL_EIGHT31_CUSTODY' if not failed else 'FAILED_ORIGINAL_EIGHT31_CUSTODY','review_kind':'Data-only original receipt/custody verification, not independent reapproval of previously authored controls.','checks':checks,'check_count':len(checks),'passed':len(checks)-len(failed),'failed':failed,'original_run':51868967017,'original_job':160361251231,'original_head':HEAD,'outer':op,'inner':ip,'archive_member_count':len(payload),'manifest_payloads':len(manifest['members']),'bootstrap_bodies':len(bootstrap),'bootstrap_tree':actual['sha'],'archive_rows':archive_rows,'actual_stages':stages,'target':accepted,'scope':scope,'object_original_mode':stat.S_IMODE(infos[object_name].external_attr>>16),'source_original_mode':stat.S_IMODE(infos[source_name].external_attr>>16),'audit_original_mode':stat.S_IMODE(infos[audit_name].external_attr>>16),'runtime_record_sha256':computed_records,'original_unknown_runtime_symlink_modes':12,'job_log_available':False,'job_log_acquisition_attempts':1,'job_log_projection_verified':False,'provider_original_reacquisitions':0,'candidate_or_archive_code_executions':0,'Lean_or_checker_processes':0,'mathematical_finite_reevaluations':0,'ref_changes':0,'qualification':'All original43 source bytes, intake/source/object/provider identities and recorded whole-root/runtime postchecks are authenticated. Old object roots and runtime binaries were intentionally not exported; no fresh physical access to those original runner roots is claimed. The full new object bytes are present in the authenticated archive. Complete original job log/projection unavailable after one Transport closed result; archive evidence alone is used.'}
(R/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'checks':len(checks),'failed':failed,'outer':op,'inner':ip,'object_mode':result['object_original_mode'],'source_mode':result['source_original_mode'],'audit_mode':result['audit_original_mode']},indent=2))
raise SystemExit(bool(failed))
