from pathlib import Path,PurePosixPath
import io,json,hashlib,zipfile,stat,re,gzip
BASE=Path('/workspace/scratch/f86b97150128/root_eight42_original_51857090650')
BASE.mkdir(exist_ok=True)
activation=BASE.parent/'root_eight42_activation'
archive=BASE.parent/'P196_Eight42_Original_51857090650.zip'
checks=[]
def need(p,m):
 checks.append({'check':m,'passed':bool(p)})
 if not p:raise AssertionError(m)
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
outer=archive.read_bytes()
need(len(outer)==9740454 and sha(outer)=='0f0a1811ed04520af74003f62f801a3f065dd75c5ec6f9a954d30bf04bbbe65a','original provider artifact identity')
with zipfile.ZipFile(io.BytesIO(outer)) as oz:
 need(oz.testzip() is None,'outer CRC')
 need(oz.namelist()==['r64-eight-ninth-compatibility-native-evidence.zip'],'exact sole outer member')
 inner=oz.read(oz.namelist()[0])
need(len(inner)==10021720 and sha(inner)=='e3e594eb6a0306b14075fc48f59418a39a0456360faa44590e36cd79fd323757','inner archive identity')
with zipfile.ZipFile(io.BytesIO(inner)) as z:
 need(z.testzip() is None,'inner CRC')
 names=z.namelist();need(len(names)==len(set(names))==682,'682 unique inner paths')
 mp='r64-eight-ninth-compatibility-native-export-manifest.json'
 manifest=json.loads(z.read(mp))
 need(set(names)==set(manifest['members'])|{mp},'exact681-member current manifest coverage')
 need(manifest['job_status']=='success' and manifest['omitted_regular_files']==[],'complete original successful export')
 for name,row in manifest['members'].items():
  b=z.read(name);need(len(b)==row['bytes'] and sha(b)==row['sha256'],'current manifest identity '+name)
 for name in names:
  pp=PurePosixPath(name);need(not pp.is_absolute() and '..' not in pp.parts,'safe export path '+name)
  info=z.getinfo(name);need(stat.S_ISREG(info.external_attr>>16),'regular exported body '+name)
  dst=BASE/'original'/name;dst.parent.mkdir(parents=True,exist_ok=True)
  if dst.exists():need(dst.read_bytes()==z.read(info),'preserve previously materialized member '+name)
  else:dst.write_bytes(z.read(info))
 root='r64-eight-ninth-compatibility-native/'
 boot='r64-eight-ninth-compatibility-bootstrap/'
 pins=json.loads((activation/'gate_pins.json').read_text())
 expected_boot={'gate_pins.json',*pins['files']}
 need({n[len(boot):] for n in names if n.startswith(boot)}==expected_boot,'exact final591 bootstrap file set')
 for name in sorted(expected_boot):
  b=z.read(boot+name)
  need(b==(activation/name).read_bytes(),'launched activation body '+name)
  if name!='gate_pins.json':need(sha(b)==pins['files'][name],'operative activation pin '+name)
 r=json.loads(z.read(root+'evidence/run.json'))
 need(r['status']=='passed' and r['source_commit']=='279690e024a7edbdb3167ca042ee7a1ff248881b','successful exact original head')
 need(r['pins_sha256']==sha(z.read(boot+'gate_pins.json'))=='5b149babed2ee60d0b87aff82aece6c0a7490d4930f42626f08aa0c6e4d89493','exact activated pins receipt')
 need(r['scope']=={'accepted_inputs':42,'new_modules':1,'new_endpoints':1,'native_stages':3},'exact42/1/1/3 scope')
 need(r['accepted_import_count']==42 and r['original35_count']==35 and r['accepted91_count']==3 and r['accepted_prior_ten_count']==2 and r['accepted_boundary_count']==r['accepted_eight_count']==1,'exact complete input partition')
 need(all(r[k]==0 for k in ['old_source_compilations','old_replays','canonical_key_updates','version_probes']),'no old proof executions or probes')
 need(r['canonical_activation'] is False,'no canonical activation')
 need(r['original_compiler_binary_sha256'] is None and r['original_full_std_inventory'] is None and r['original_unknown_runtime_fields_preserved'] is True,'historical unknown runtime fields preserved')
 need(r['native_processes_started']==r['native_launch_attempts']==3,'exact three native launches')
 need(len(r['targets'])==1 and len(r['stages'])==3,'one target and three completed stages')
 target=r['targets'][0]; spec=pins['targets'][0]
 module=spec['module'];endpoint=spec['endpoints'][0];stem=module.rsplit('.',1)[1]
 objpath=module.replace('.','/')+'.olean';srcpath=module.replace('.','/')+'.lean'
 source=z.read(root+'lean/'+srcpath);audit=z.read(root+'lean/Audits/'+stem+'.lean')
 need(source==(activation/spec['source_file']).read_bytes() and sha(source)==spec['source_sha256']=='6a31981e48c1112b4975b426766cea4607a3c5aa3b01f51c7c19e47bfcf07f0b','exact reviewed source153644')
 need(audit==(activation/spec['audit_file']).read_bytes() and sha(audit)==spec['audit_sha256']=='3cfcbb165e19cf28dadf8487e32e2ef4124567e42315f7fa32445fc4fe11b267','exact reviewed full audit1729')
 need(len(source)==153644 and len(audit)==1729,'source and audit byte lengths')
 row=json.loads(z.read(boot+'ENDPOINTS.json'))['endpoints'][0]
 literal=source.decode().split('theorem '+endpoint.rsplit('.',1)[1],1)[1].split(' := by',1)[0]
 aliteral=re.split(r'(?m)^example\b',audit.decode())[1].split(' :=',1)[0]
 compact=lambda t:re.sub(r'\s','',t)
 need(literal==row['literal_type'] and aliteral==row['audit_literal_type'] and compact(literal)==compact(aliteral),'exact source/audit full literal endpoint')
 need(row['original_binders']==17 and row['original_premises']==14,'original17/14 contract retained')
 need(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',source.decode()),'no prohibited source proof escape')
 obj=z.read(root+'objects/'+objpath)
 need(len(obj)==15861152 and sha(obj)==target['object_sha256']=='81cdd215a0db1d45a6c2acff50ac2791dd1da0ea33c84fb7952085ad328dae48','exact new object identity')
 need(target['status']=='passed' and target['module']==module and target['source_sha256']==sha(source) and target['audit_sha256']==sha(audit),'accepted target identities')
 need(target['endpoint_axioms']=={endpoint:['propext','Classical.choice','Quot.sound']},'only standard three axioms')
 need(target['trace_sha256'] is None and target['canonical_replay_key'] is None,'no invented trace or replay key')
 need([s['stage'] for s in r['stages']]==['compile','official_replay','imported_audit'],'exact stage order')
 def runtime(v,label):
  need(v['status']=='passed' and v['actual_entries']==5151 and all(v[k]==[] for k in ['missing','extra','changed']),label+' complete runtime preservation')
  need(v['expected_records_sha256']==v['actual_records_sha256']=='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229',label+' exact runtime records')
  need(v['manifest_sha256']=='7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9',label+' pinned runtime manifest')
 runtime(r['runtime_inventory_before_native'],'before native')
 for s in r['stages']:
  need(s['module']==module and s['status']=='passed' and s['returncode']==0,'successful stage '+s['stage'])
  log=z.read(root+'evidence/'+s['log']);need(sha(log)==s['log_sha256'],'exact original stage log '+s['stage'])
  need(not any(w in log for w in [b'sorryAx',b'Lean.ofReduceBool',b'error:',b'warning:']),'no diagnostic proof escape '+s['stage'])
  if s['stage']!='official_replay':
   text=log.decode(); ax=re.search(r'depends on axioms:\s*\[([^\]]*)\]',text)
   need(ax is not None and [w.strip() for w in ax.group(1).split(',')]==['propext','Classical.choice','Quot.sound'] and endpoint in text,'full original endpoint axiom audit '+s['stage'])
  else:need(s['command'][-1]==module and 'lean4checker' in s['command'][0],'official kernel replay command')
  p=s['postcheck']
  need(p['status']=='passed' and p['accepted_import_count']==p['actual_link_count']==42 and p['failures']==p['mode_failures']==[],'complete postcheck '+s['stage'])
  need(p['restored_objects']=={'status':'passed','count':42} and p['new_object_hashes']=={objpath:sha(obj)},'same new object and all42 inputs '+s['stage'])
  runtime(p['runtime'],s['stage'])
 need(r['latest_postcheck']==r['stages'][-1]['postcheck'],'final preservation is actual final stage')
 imports=json.loads(z.read(boot+'accepted_imports.json'))['imports'];need(len(imports)==42,'all42 manifest rows')
 intake=json.loads(z.read(root+'evidence/imports/intake.json'));need(intake['status']=='passed' and sha(z.read(root+'evidence/imports/intake.json'))==r['intake_sha256'],'original intake authority')
 im={v['module']:v for v in intake['modules']};need(len(im)==42,'all42 intake modules')
 expected_snapshot={}
 for item in imports:
  mn=item['module'];op=mn.replace('.','/')+'.olean';sp=mn.replace('.','/')+'.lean'
  expected_snapshot[op]=item['object']['sha256']
  b=z.read(root+'evidence/imports/'+sp)
  need(sha(b)==item['source']['sha256'] and len(b)==item['source']['bytes'],'accepted source '+mn)
  need(im[mn]['source_sha256']==sha(b) and im[mn]['object_sha256']==item['object']['sha256'] and im[mn]['object_bytes']==item['object']['bytes'] and im[mn]['imports']==item['imports'],'accepted original intake row '+mn)
  need(im[mn]['original_acceptance']==item['original_acceptance'],'original admission authority '+mn)
  need(r['accepted_import_links'][op]['object_sha256']==item['object']['sha256'],'bound accepted link '+mn)
  need(stat.S_IMODE(z.getinfo(root+'evidence/imports/'+sp).external_attr>>16)==0o444,'export source readonly '+mn)
 need(r['accepted_import_snapshot']==expected_snapshot,'all42 object snapshots exact')
 need(set(n for n in names if n.startswith(root+'objects/'))=={root+'objects/'+objpath},'exactly one new proof object exported')
 need(manifest['allowed_new_objects']==[root+'objects/'+objpath],'export declares exactly the accepted proof object')
 need(not manifest['old_import_roots_exported'] and not manifest['provider_cache_exported'] and not manifest['runtime_binary_archive_exported'],'no unintended provider or runtime export')
 need(r['project_lean_roots']==[r['lean_path']] and r['lean_path'].endswith('/r64-eight-ninth-compatibility-native/objects'),'sole project import root')
 summary={'status':'PASS_ORIGINAL42_COMPILATION_REPLAY_FULL_AUDIT','checks':len(checks),'outer':{'bytes':len(outer),'sha256':sha(outer)},'inner':{'bytes':len(inner),'sha256':sha(inner)},'manifest_members':len(manifest['members']),'inner_members':len(names),'source_commit':r['source_commit'],'native_status':'passed','new_object':{'bytes':len(obj),'sha256':sha(obj),'git_blob':git(obj),'hosted_raw':False},'stages':[{'stage':s['stage'],'seconds':s['seconds'],'command':s['command'],'log':s['log'],'log_sha256':s['log_sha256']} for s in r['stages']],'original_binders':17,'original_premises':14,'endpoint':endpoint,'endpoint_axioms':target['endpoint_axioms'],'standalone_original_job_log':{'attempted_once':True,'status':'failed','error':'Transport closed','retry':False},'accepted_new_objects':1,'checks_detail':checks}
 (BASE/'ROOT_CHECKS.json').write_text(json.dumps(summary,indent=2)+'\n')
 gz=gzip.compress(obj,compresslevel=9,mtime=0);(BASE/(stem+'.olean.gz')).write_bytes(gz)
 transport={'codec':'gzip','raw':summary['new_object'],'gzip':{'bytes':len(gz),'sha256':sha(gz),'git_blob':git(gz)},'original_artifact_id':17876149880,'original_outer_sha256':sha(outer),'original_inner_member':'r64-eight-ninth-compatibility-native-evidence.zip','original_object_member':root+'objects/'+objpath,'mode':stat.S_IMODE(z.getinfo(root+'objects/'+objpath).external_attr>>16)}
 (BASE/'OBJECT_TRANSPORT.json').write_text(json.dumps(transport,indent=2)+'\n')
 print(json.dumps({k:v for k,v in summary.items() if k!='checks_detail'}))
 print(json.dumps(transport))
