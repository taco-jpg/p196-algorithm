from pathlib import Path,PurePosixPath
import io,json,hashlib,zipfile,stat,zlib,base64,os,re
R=Path('/home/agent/root_five_nine37_retry1_original_51859275536')
A=Path('/workspace/scratch/f86b97150128/root_five_nine37_retry1_activation')
Z=R/'P196_FiveNine37_Retry1_Failed_Original_51859275536.zip'
PUB=R/'publication';PUB.mkdir(exist_ok=True)
checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def info(b):return {'bytes':len(b),'sha256':sha(b),'git_blob':git(b)}
def need(ok,label):
 checks.append({'check':label,'passed':bool(ok)})
 if not ok:raise AssertionError(label)
def save(n,b):
 p=PUB/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
def savej(n,d):save(n,(json.dumps(d,ensure_ascii=False,indent=2)+'\n').encode())
meta=json.loads((R/'ORIGINAL_METADATA.json').read_text());runmeta=meta['run']
need(runmeta['id']==51859275536 and runmeta['head_sha']=='6298a2cca4d04a52bf416046da8ebfa0a904234b' and runmeta['run_attempt']==1 and runmeta['event']=='push' and runmeta['head_branch']=='research/f86-five-nine-seventh-retry1-native-20261225' and runmeta['status']=='completed' and runmeta['conclusion']=='failure','terminal exact original identity')
jobs=meta['jobs']['jobs'];need(len(jobs)==1 and jobs[0]['id']==160330193760 and jobs[0]['conclusion']=='failure','exact single terminal job')
artifact=meta['artifacts']['artifacts'][0]
need(artifact['id']==17878217325 and artifact['workflow_run']['head_sha']==runmeta['head_sha'] and not artifact['expired'],'exact original artifact identity')
outer=Z.read_bytes();need(len(outer)==15528035 and sha(outer)=='f3322070142a80b98e64137a2d22e8db6071661436d7c0b2781f1afddc03e860' and artifact['digest']=='sha256:'+sha(outer),'exact provider outer hash/size')
with zipfile.ZipFile(io.BytesIO(outer)) as oz:
 need(oz.namelist()==['r64-five-nine-seventh-native-evidence.zip'],'one exact sealed inner ZIP')
 inner=oz.read(oz.infolist()[0])
need(len(inner)==15752832 and sha(inner)=='f47d98a5d62b01369c078559d7c5251beeb1f62d594f99ab97c758c7114f1da2','exact sealed inner hash/size')
pins=json.loads((A/'gate_pins.json').read_text())
with zipfile.ZipFile(io.BytesIO(inner)) as z:
 names=z.namelist();need(len(names)==len(set(names))==833,'833 unique original ZIP members')
 mn='r64-five-nine-seventh-native-export-manifest.json'
 manifest=json.loads(z.read(mn))
 need(manifest['job_status']=='failure' and manifest['omitted_regular_files']==[],'original exporter records failure with no omitted regular files')
 need(set(names)==set(manifest['members'])|{mn} and len(manifest['members'])==832,'exact832-member manifest coverage')
 for n in names:
  p=PurePosixPath(n);zi=z.getinfo(n)
  need(not p.is_absolute() and '..' not in p.parts and not zi.is_dir() and stat.S_IFMT(zi.external_attr>>16) in [0,stat.S_IFREG],'safe regular original member '+n)
  raw=z.read(zi)
  need(zlib.crc32(raw)&0xffffffff==zi.CRC,'original CRC '+n)
  if n!=mn:need(manifest['members'][n]=={'bytes':len(raw),'sha256':sha(raw)},'original manifest content '+n)
 bp='r64-five-nine-seventh-bootstrap/'
 baseline=['gate_pins.json',*pins['files']]
 need(len(baseline)==684,'684 final activated bootstrap bodies')
 need({n[len(bp):] for n in names if n.startswith(bp)}==set(baseline),'exact complete bootstrap export')
 for n in baseline:
  raw=z.read(bp+n);need(raw==(A/n).read_bytes(),'actual activated bootstrap exact '+n)
 rn='r64-five-nine-seventh-native/evidence/run.json';r=json.loads(z.read(rn))
 need(r['status']=='failed' and r['source_commit']==runmeta['head_sha'] and r['pins_sha256']==sha((A/'gate_pins.json').read_bytes()),'receipt exact head and gate pins')
 need(r['scope']=={'accepted_inputs':37,'new_modules':1,'new_endpoints':1,'native_stages':3} and r['native_processes_started']==1,'one native compile in37/1/1/3 scope')
 need(r['old_source_compilations']==r['old_replays']==r['canonical_key_updates']==0 and r['canonical_activation'] is False,'no old proof execution or canonical activation')
 need(r['old_middle_source_compilations']==r['old_middle_replays']==r['old_five_nine_source_compilations']==r['old_five_nine_replays']==0,'no old Middle/FiveNine proof execution')
 need(r['accepted_import_count']==37 and r['original35_count']==35 and r['original36_count']==36,'exact complete accepted input counts')
 im=json.loads((A/'accepted_imports.json').read_text());imports=im['imports'];need(len(imports)==37,'37 exact manifest input records')
 expected={x['module'].replace('.','/')+'.olean':x['object']['sha256'] for x in imports}
 need(r['accepted_import_snapshot']==expected,'all37 exact accepted object identities')
 need(set(r['accepted_import_links'])==set(expected),'all37 exact accepted object links')
 for n,h in expected.items():
  link=r['accepted_import_links'][n]
  need(link=={'target':'/home/runner/work/_temp/r64-five-nine-seventh-native-imports/'+n,'object_sha256':h},'exact accepted link and object '+n)
  name='r64-five-nine-seventh-native/evidence/imports/'+n[:-6]+'.lean'
  source_rec=next(x['source'] for x in imports if x['module'].replace('.','/')+'.olean'==n)
  raw=z.read(name);need(len(raw)==source_rec['bytes'] and sha(raw)==source_rec['sha256'],'actual restored source identity '+n)
 target=pins['targets'][0];mod=target['module'];endpoint=target['endpoints'][0]
 need(r['targets']==[],'no target accepted after compile failure')
 need(r['source_graph']=={**{x['module']:x['imports'] for x in imports},mod:target['source_imports']},'complete38-node source graph unchanged')
 need(len(r['stages'])==1,'no later replay or imported audit stage')
 stage=r['stages'][0]
 need(stage['module']==mod and stage['stage']=='compile' and stage['status']=='failed' and stage['returncode']==124 and stage['timeout'] is True and stage['seconds']==1200.01150773,'actual1200-second compilation timeout')
 logname='r64-five-nine-seventh-native/evidence/'+stage['log']
 need(z.read(logname)==b'' and stage['log_sha256']==sha(b''),'empty original compilation log; exact hotspot unknown')
 objname='r64-five-nine-seventh-native/objects/'+mod.replace('.','/')+'.olean'
 need(objname not in names and stage['postcheck']['new_object_hashes']=={},'no emitted current proof object')
 pc=stage['postcheck']
 need(pc['status']=='passed' and pc['accepted_import_count']==pc['actual_link_count']==37 and pc['failures']==pc['mode_failures']==[] and pc['restored_objects']=={'status':'passed','count':37} and pc['original35_objects']=={'status':'passed','count':35} and pc['original36_objects']=={'status':'passed','count':36},'all37/original35/original36/source/object/mode postchecks passed')
 def runtime(x,label):
  need(x['status']=='passed' and x['manifest_sha256']=='7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9' and x['actual_entries']==5151 and x['declared_records']==5145 and x['declared_regular_files']==4672 and x['expected_records_sha256']==x['actual_records_sha256']=='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229' and x['missing']==x['extra']==x['changed']==[],label)
 runtime(r['runtime_inventory_before_native'],'whole runtime before native exact')
 runtime(pc['runtime'],'whole runtime after failed native exact')
 runtime(r['failure_runtime_postcheck'],'whole runtime final failure cleanup exact')
 need(r['failure_postcheck']['status']=='passed' and r['failure_postcheck']['accepted_import_count']==37 and r['failure_postcheck']['new_object_hashes']=={} and r['failure_postcheck']['failures']==[],'final failure cleanup accepted roots exact')
 for k in ['failure_import_modes','failure_original35_modes','failure_original36_modes']:need(r[k]=={'status':'passed'},'final mode guard '+k)
 need(r['original_full_std_inventory'] is None and r['original_unknown_runtime_fields_preserved'] is True,'historical unknown runtime fields not fabricated')
 for role in ['source','audit']:
  member='r64-five-nine-seventh-native/lean/'+(mod.replace('.','/')+'.lean' if role=='source' else 'Audits/'+mod.rsplit('.',1)[1]+'.lean')
  raw=z.read(member);need(raw==(A/target[role+'_file']).read_bytes() and sha(raw)==target[role+'_sha256'],'exact current '+role)
  save('source/OuterElevenFiveNineSeventhSupport.lean' if role=='source' else 'source/FullTypeAudit.lean',raw)
 logfile=(R/'ORIGINAL_JOB.log').read_bytes();records=[]
 for line in logfile.decode().splitlines():
  if 'P196_EVIDENCE_JSON ' in line:
   tail=line.split('P196_EVIDENCE_JSON ',1)[1]
   if tail.startswith('{'):records.append(json.loads(tail))
 complete=[x for x in records if x['kind']=='complete']
 need(len(complete)==1,'one complete post-seal original projection record')
 comp=complete[0]
 need(comp['transport_complete'] is True and comp['native_acceptance_claimed'] is False and comp['recorded_job_status']=='failure' and comp['original_inner_archive']=={'bytes':len(inner),'sha256':sha(inner)},'truthful failed-run projection bound to original ZIP')
 projection=[]
 for row in [x for x in records if x['kind']=='file']:
  chunks=sorted([x for x in records if x['kind']=='chunk' and x['path']==row['path']],key=lambda x:x['index'])
  need(len(chunks)==row['chunks'] and [x['index'] for x in chunks]==list(range(len(chunks))),'complete projected chunks '+row['path'])
  parts=[]
  for c in chunks:
   part=base64.b64decode(c['base64'],validate=True)
   need(len(part)==c['bytes'] and sha(part)==c['sha256'] and c['offset']==c['index']*24576,'exact projected chunk '+row['path']+'/'+str(c['index']))
   parts.append(part)
  raw=b''.join(parts);zi=z.getinfo(row['path'])
  need(raw==z.read(zi) and len(raw)==row['bytes'] and sha(raw)==row['sha256'] and row['crc32']==format(zi.CRC,'08x') and row['original_zip_mode']==stat.S_IMODE(zi.external_attr>>16),'projection identical to original member '+row['path'])
  projection.append({k:v for k,v in row.items() if k!='kind'})
 for row in comp['missing_files']:need(row['path'] not in names and row['reason']=='absent_from_preserved_original','honest original missing projection '+row['path'])
 need(comp['all_expected_members_present'] is False,'failure projection does not invent object/replay/audit')
 selected=[rn,mn,logname,'r64-five-nine-seventh-native-controller.log','r64-five-nine-seventh-bootstrap.log','r64-five-nine-seventh-runtime-bootstrap-status.json','r64-five-nine-seventh-runtime-hydration.json']
 for n in selected:save('original/'+n,z.read(n))
 savej('PROJECTION_BINDINGS.json',{'schema':1,'source':'Original once-acquired job log and same sealed original ZIP','files':projection,'complete':comp,'no_original_reacquisition':True})
 need(os.getxattr(Z,'user.library-file-id').decode()=='libfile_9bafef3f7f5881919fc2645b08fa1b04' and os.getxattr(Z,'user.library-file-version').decode()=='0','persistent Library custody exact')
 outcome={'schema':1,'status':'FAILED_COMPILE_TIMEOUT_NO_ACCEPTANCE','P196_status':'UNDECIDED','original':{'run':51859275536,'job':160330193760,'attempt':1,'head':runmeta['head_sha'],'artifact':17878217325,'outer':info(outer),'inner':info(inner),'original_job_log':info(logfile),'log_acquisitions':1,'artifact_acquisitions':1},'scope':r['scope'],'stage':{k:stage[k] for k in ['module','stage','status','returncode','timeout','seconds','command','log','log_sha256']},'new_object_present':False,'official_replay_executed':False,'imported_audit_executed':False,'axioms':None,'source_sha256':target['source_sha256'],'audit_sha256':target['audit_sha256'],'original_public_binders':19,'original_public_premises':16,'all37_accepted_inputs_preserved':True,'original35_and36_roots_preserved':True,'all5151_runtime_entries_preserved':True,'root_checks':len(checks),'all832_manifest_bodies_checked':True,'all684_bootstrap_bodies_exact':True,'archive_members':833,'library_file_id':'libfile_9bafef3f7f5881919fc2645b08fa1b04','native_failure_location':'Unknown: original compiler log is empty. Do not claim a proven elaboration hotspot.','retry2_source':'526cf36166337259f0cc64c71f959fdff0282453','retry2_status':'Source-only optimization hypothesis, independently reviewed separately.'}
 savej('OUTCOME.json',outcome)
 savej('ROOT_CHECKS.json',{'schema':1,'status':'PASSED_ORIGINAL_FAILURE_CUSTODY_VERIFICATION','checks':checks,'not_a_Lean_acceptance':True})
save('ORIGINAL_JOB.log',(R/'ORIGINAL_JOB.log').read_bytes());save('ORIGINAL_METADATA.json',(R/'ORIGINAL_METADATA.json').read_bytes())
save('verify_original.py',Path(__file__).read_bytes())
rows=[{'file':p.relative_to(PUB).as_posix(),**info(p.read_bytes()),'mode':'100644'} for p in sorted(PUB.rglob('*')) if p.is_file()]
(R/'PUBLICATION_ROWS.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps({'status':outcome['status'],'checks':len(checks),'files':len(rows),'outer':info(outer),'inner':info(inner),'job_log':info(logfile),'current_source':target['source_sha256'],'projection_files':len(projection),'no_native_acceptance':True}))
