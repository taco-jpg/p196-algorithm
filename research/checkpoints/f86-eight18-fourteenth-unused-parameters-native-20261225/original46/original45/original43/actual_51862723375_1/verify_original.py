from pathlib import Path,PurePosixPath
import io,json,hashlib,zipfile,stat,zlib,base64,os
CFG=[
('eight31',51862723375,160341229747,'b5d27445df5fa92a07a886e9dc8f6bda8dacf099','research/f86-eight-thirty-one-native-20261225',17877638539,'r64-eight-thirty-one','P196_Eight31_Failed_Original_51862723375.zip',6192063,'120e26466e4166434fed6f50a74ed12a2c1a766baaffa985c53a78d5e803314c',6406027,'2faee50eda8158e94d1604fd62c67ccbbfa0611295333c45be648bad0051361e',821,732,43,31.730360004000005,7136,'5d3e89f197e46a52c335f9760ae13060078608365100242f32bade7c8c6a4ff5',14,'libfile_9177272d6da08191ad52cd16d4294203','39d887d0805f21fb72b3f7a9bab79dca91dd38c8','Seven local-definition/Nat versus SmallNine hypothesis mismatches and seven unnecessarySimpa errors; error-recovery sorryAx is rejected.'),
('eight49',51863714156,160344379175,'1a549e7ab4d2e17aed9d19c3c08eb2de62d50b3e','research/f86-eight-four-nine-next-native-20261225',17878223187,'r64-eight-four-nine-next','P196_Eight49_Failed_Original_51863714156.zip',5655727,'c1f8bd498d4b9c0dcb9de4058d8290affbc0a40abda08d0785102096809af9d0',5848566,'48f6d19963e1c217078222d1f277c382fa99114a35df362fdc647eab7da3c56f',790,702,42,19.512556200999995,1314,'a60cf70d5d5c13f01629f024723b0e09cfce05ab4e109024c655fdae1b56d25d',3,'libfile_6695581c5af881919bac8f313be32d2a','317fe7cd8a85cec7da572cc311bfff54b411a808','Two unnecessarySimpa errors and a parser error from consecutive declaration documentation comments. Printed allowed endpoint axioms do not imply successful compilation or object acceptance.')
]
def sha(b):return hashlib.sha256(b).hexdigest()
def info(b):return {'bytes':len(b),'sha256':sha(b),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
results=[]
for key,rid,jid,head,branch,aid,prefix,fn,ob,oh,ib,ih,nmembers,nboot,ninputs,seconds,lb,lh,nerrors,lib,repair,diagnosis in CFG:
 R=Path('/home/agent/root_'+key+'_original_'+str(rid));A=Path('/home/agent/root_'+key+'_activation');Z=R/fn;PUB=R/'publication';PUB.mkdir(exist_ok=False);checks=[]
 def need(ok,label):
  checks.append({'check':label,'passed':bool(ok)})
  if not ok:raise AssertionError(key+': '+label)
 def save(n,b):
  p=PUB/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
 def savej(n,v):save(n,(json.dumps(v,ensure_ascii=False,indent=2)+'\n').encode())
 meta=json.loads((R/'ORIGINAL_METADATA.json').read_text());rm=meta['run'];art=meta['artifacts']['artifacts'][0];jobs=meta['jobs']['jobs']
 need(rm['id']==rid and rm['head_sha']==head and rm['head_branch']==branch and rm['event']=='push' and rm['run_attempt']==1 and rm['status']=='completed' and rm['conclusion']=='failure','exact terminal original run')
 need(len(jobs)==1 and jobs[0]['id']==jid and jobs[0]['conclusion']=='failure','exact original terminal job')
 need(art['id']==aid and art['workflow_run']['head_sha']==head and not art['expired'],'exact original artifact')
 outer=Z.read_bytes();need(len(outer)==ob and sha(outer)==oh and art['digest']=='sha256:'+sha(outer),'whole original outer ZIP identity')
 oz=zipfile.ZipFile(io.BytesIO(outer));need(oz.testzip() is None and oz.namelist()==[prefix+'-native-evidence.zip'],'outer CRC and exact single inner archive')
 inner=oz.read(oz.namelist()[0]);need(len(inner)==ib and sha(inner)==ih,'whole original inner ZIP identity')
 z=zipfile.ZipFile(io.BytesIO(inner));names=z.namelist();need(z.testzip() is None and len(names)==len(set(names))==nmembers,'complete inner CRC and member census')
 mn=prefix+'-native-export-manifest.json';manifest=json.loads(z.read(mn))
 need(manifest['job_status']=='failure' and manifest['omitted_regular_files']==[],'failure export and no declared omissions')
 need(set(names)==set(manifest['members'])|{mn} and len(manifest['members'])==nmembers-1,'complete exact manifest coverage')
 for n in names:
  p=PurePosixPath(n);zi=z.getinfo(n);b=z.read(zi)
  need(not p.is_absolute() and '..' not in p.parts and not zi.is_dir() and stat.S_IFMT(zi.external_attr>>16) in [0,stat.S_IFREG],'safe regular archive member '+n)
  need(zlib.crc32(b)&0xffffffff==zi.CRC,'original CRC '+n)
  if n!=mn:need(manifest['members'][n]=={'bytes':len(b),'sha256':sha(b)},'whole archived payload hash '+n)
 pins=json.loads((A/'gate_pins.json').read_text());bp=prefix+'-bootstrap/';baseline=['gate_pins.json',*pins['files']]
 need(len(baseline)==nboot and {n[len(bp):] for n in names if n.startswith(bp)}==set(baseline),'complete exact activated bootstrap census')
 for n in baseline:need(z.read(bp+n)==(A/n).read_bytes(),'exact activated bootstrap bytes '+n)
 nr=prefix+'-native';rn=nr+'/evidence/run.json';r=json.loads(z.read(rn));need(z.read(rn)==(R/'run.json').read_bytes(),'exact selected current receipt')
 need(r['status']=='failed' and r['source_commit']==head and r['pins_sha256']==sha((A/'gate_pins.json').read_bytes()),'actual receipt binds head and enabled pins')
 scope={'accepted_inputs':ninputs,'new_modules':1,'new_endpoints':1,'native_stages':3}
 need(r['scope']==scope and r['native_processes_started']==r['native_launch_attempts']==1 and len(r['stages'])==1 and r['targets']==[],'one failed compile, no accepted target or later stage')
 need(r['old_source_compilations']==r['old_replays']==r['canonical_key_updates']==0 and r['canonical_activation'] is False,'no old proof execution or canonical promotion')
 need(r['accepted_import_count']==ninputs and r['original35_count']==35 and r['accepted91_count']==3 and r['accepted_prior_ten_count']==2 and r['accepted_boundary_count']==1 and r['accepted_eight_count']==1,'exact accepted input cohorts')
 if key=='eight31':need(r['accepted_eight_compatibility_count']==1,'exact43rd accepted compatibility input')
 imports=json.loads((A/'accepted_imports.json').read_text())['imports'];need(len(imports)==ninputs,'complete input manifest')
 snapshots={x['module'].replace('.','/')+'.olean':x['object']['sha256'] for x in imports}
 need(r['accepted_import_snapshot']==snapshots and set(r['accepted_import_links'])==set(snapshots),'full accepted input object/link sets')
 for row in imports:
  p=row['module'].replace('.','/');link=r['accepted_import_links'][p+'.olean']
  need(link=={'target':'/home/runner/work/_temp/'+prefix+'-native-imports/'+p+'.olean','object_sha256':row['object']['sha256']},'accepted object and link '+p)
  b=z.read(nr+'/evidence/imports/'+p+'.lean');need(len(b)==row['source']['bytes'] and sha(b)==row['source']['sha256'],'restored accepted source '+p)
 target=pins['targets'][0];mod=target['module'];stem=mod.rsplit('.',1)[1];st=r['stages'][0]
 need(r['source_graph']=={**{x['module']:x['imports'] for x in imports},mod:target['source_imports']},'exact complete source graph')
 need(st['module']==mod and st['stage']=='compile' and st['status']=='failed' and st['returncode']==1 and st['seconds']==seconds and not st.get('timeout',False),'exact original compile diagnostic result')
 logname=nr+'/evidence/'+st['log'];log=z.read(logname)
 need(len(log)==lb and sha(log)==lh==st['log_sha256'] and log==(R/'ACTUAL_COMPILE.log').read_bytes(),'whole original compile log')
 need(log.decode().count('error:')==nerrors,'exact observed error count')
 need(('sorryAx' in log.decode())==(key=='eight31'),'truthful recovery axiom distinction')
 need(nr+'/objects/'+mod.replace('.','/')+'.olean' not in names and st['postcheck']['new_object_hashes']=={},'no new object present or accepted')
 pc=st['postcheck'];need(pc['status']=='passed' and pc['accepted_import_count']==pc['actual_link_count']==ninputs and pc['restored_objects']=={'status':'passed','count':ninputs} and pc['failures']==pc['mode_failures']==[],'whole accepted input/object/mode guards after failure')
 def runtime(v,label):
  need(v['status']=='passed' and v['manifest_sha256']=='7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9' and v['actual_entries']==5151 and v['declared_records']==5145 and v['declared_regular_files']==4672 and v['expected_records_sha256']==v['actual_records_sha256']=='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229' and v['missing']==v['extra']==v['changed']==[],label)
 runtime(r['runtime_inventory_before_native'],'all5151 entries before native');runtime(pc['runtime'],'all5151 entries after failed compile');runtime(r['failure_runtime_postcheck'],'all5151 entries after cleanup')
 need(r['failure_postcheck']['status']=='passed' and r['failure_postcheck']['accepted_import_count']==r['failure_postcheck']['actual_link_count']==ninputs and r['failure_postcheck']['new_object_hashes']=={} and r['failure_postcheck']['failures']==[] and r['failure_import_modes']=={'status':'passed'},'final cleanup original input/object/link/mode guards')
 need(r['original_compiler_binary_sha256'] is None and r['original_full_std_inventory'] is None and r['original_unknown_runtime_fields_preserved'] is True,'historical unknown runtime fields preserved')
 for role in ['source','audit']:
  member=nr+'/lean/'+(mod.replace('.','/')+'.lean' if role=='source' else 'Audits/'+stem+'.lean');b=z.read(member)
  need(b==(A/target[role+'_file']).read_bytes() and sha(b)==target[role+'_sha256'],'complete original current '+role)
  save('source/'+(stem+'.lean' if role=='source' else 'FullTypeAudit.lean'),b)
 logfile=(R/'ORIGINAL_JOB.log').read_bytes();records=[]
 for line in logfile.decode().splitlines():
  if 'P196_EVIDENCE_JSON ' in line:
   tail=line.split('P196_EVIDENCE_JSON ',1)[1]
   if tail.startswith('{'):records.append(json.loads(tail))
 complete=[x for x in records if x['kind']=='complete'];need(len(complete)==1,'one original projection completion marker');comp=complete[0]
 need(comp['transport_complete'] is True and comp['native_acceptance_claimed'] is False and comp['recorded_job_status']=='failure' and comp['original_inner_archive']=={'bytes':len(inner),'sha256':sha(inner)},'truthful original projection binds sealed ZIP')
 projection=[]
 for row in [x for x in records if x['kind']=='file']:
  chunks=sorted([x for x in records if x['kind']=='chunk' and x['path']==row['path']],key=lambda x:x['index'])
  need(len(chunks)==row['chunks'] and [x['index'] for x in chunks]==list(range(len(chunks))),'complete projected chunks '+row['path']);parts=[]
  for ch in chunks:
   b=base64.b64decode(ch['base64'],validate=True);need(len(b)==ch['bytes'] and sha(b)==ch['sha256'] and ch['offset']==ch['index']*24576,'original chunk '+row['path']+'/'+str(ch['index']));parts.append(b)
  b=b''.join(parts);zi=z.getinfo(row['path']);need(b==z.read(zi) and len(b)==row['bytes'] and sha(b)==row['sha256'] and row['crc32']==format(zi.CRC,'08x') and row['original_zip_mode']==stat.S_IMODE(zi.external_attr>>16),'projection original bytes/mode/CRC '+row['path'])
  projection.append({k:v for k,v in row.items() if k!='kind'})
 for row in comp['missing_files']:need(row['path'] not in names and row['reason']=='absent_from_preserved_original','honest absent projection '+row['path'])
 need(comp['all_expected_members_present'] is False,'failure never manufactures missing object/replay/audit')
 for n in [rn,mn,logname,prefix+'-native-controller.log',prefix+'-bootstrap.log',prefix+'-runtime-bootstrap-status.json',prefix+'-runtime-hydration.json']:save('original/'+n,z.read(n))
 need(os.getxattr(Z,'user.library-file-id').decode()==lib and os.getxattr(Z,'user.library-file-version').decode()=='0','persistent Library original custody')
 outcome={'schema':1,'status':'FAILED_NEW_SOURCE_COMPILE_NO_ACCEPTANCE','P196_status':'UNDECIDED','original':{'run':rid,'job':jid,'attempt':1,'head':head,'branch':branch,'artifact':aid,'outer':info(outer),'inner':info(inner),'job_log':info(logfile),'log_acquisition_attempts':1,'artifact_acquisition_attempts':1},'scope':scope,'stage':{k:v for k,v in st.items() if k!='postcheck'},'new_object_present':False,'official_replay_executed':False,'imported_full_type_audit_executed':False,'accepted_axioms':None,'source_sha256':target['source_sha256'],'audit_sha256':target['audit_sha256'],'full_public_binders':17,'full_public_premises':14,'all_original_input_source_object_links_modes_preserved':True,'all5151_runtime_entries_preserved':True,'root_checks':len(checks),'manifest_payloads':nmembers-1,'archive_members':nmembers,'all_bootstrap_bodies_exact':nboot,'library_file_id':lib,'diagnosis':diagnosis,'bounded_repair_candidate':repair,'bounded_repair_status':'SOURCE_ONLY_UNCOMPILED_INDEPENDENT_REVIEW_PENDING','whole_original_preserved':True}
 savej('OUTCOME.json',outcome);savej('ROOT_CHECKS.json',{'schema':1,'status':'PASSED_ORIGINAL_FAILURE_CUSTODY','checks':checks,'not_proof_acceptance':True});savej('PROJECTION_BINDINGS.json',{'schema':1,'files':projection,'complete':comp,'original_sealed_archive_authoritative':True})
 save('ORIGINAL_JOB.log',logfile);save('ORIGINAL_METADATA.json',(R/'ORIGINAL_METADATA.json').read_bytes());save('verify_original.py',Path(__file__).read_bytes())
 rows=[{'file':p.relative_to(PUB).as_posix(),**info(p.read_bytes()),'mode':'100644'} for p in sorted(PUB.rglob('*')) if p.is_file()];(R/'PUBLICATION_ROWS.json').write_text(json.dumps(rows,indent=2)+'\n')
 results.append({'key':key,'status':outcome['status'],'checks':len(checks),'files':len(rows),'original_log':info(logfile),'projection_files':len(projection),'diagnosis':diagnosis});print(json.dumps(results[-1]))
Path('/home/agent/root_eight31_eight49_original_custody_results.json').write_text(json.dumps(results,indent=2)+'\n')
