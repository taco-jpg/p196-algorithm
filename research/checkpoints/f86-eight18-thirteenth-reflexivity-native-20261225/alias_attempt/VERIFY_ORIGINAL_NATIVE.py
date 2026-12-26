from pathlib import Path, PurePosixPath
import hashlib,json,re,stat,zipfile
R=Path(__file__).resolve().parent
A=R.parent/'root-alias-active-finalization'
P=R.parent/'audit-alias-native/packet'
W='r64-eight18-alias-repair-native'; B='r64-eight18-alias-repair-bootstrap'
HEAD='2ba372005161b11fd639de27e7e833b940f2a10a'
checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def ck(n,v):checks.append({'name':n,'pass':bool(v)})
def J(p):return json.loads(p.read_text())
def rt(n,x):
 ck(n+'.status',x['status']=='passed')
 ck(n+'.inventory',(x['manifest_sha256'],x['declared_records'],x['actual_entries'],x['declared_regular_files'])==('7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9',5145,5151,4672))
 ck(n+'.parents',len(x['hydrator_parent_directories'])==6 and all(v['type']=='directory' and v['mode']==493 for v in x['hydrator_parent_directories'].values()))
 ck(n+'.unchanged',x['missing']==x['extra']==x['changed']==[] and x['expected_records_sha256']==x['actual_records_sha256']=='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229')
outer=(R/'ORIGINAL_ARTIFACT.zip').read_bytes();inner=(R/'ORIGINAL_INNER.zip').read_bytes()
ck('outer.identity',len(outer)==40322642 and sha(outer)=='48f732c6abc1e78fe6a1d32dfba68e4049a76de267898d2ab9ee47804098a323')
ck('inner.identity',len(inner)==41216061 and sha(inner)=='c4a65ef9daf6140de1affec7118e6cbd35049537c402c33e955cebc204d962ac')
with zipfile.ZipFile(R/'ORIGINAL_ARTIFACT.zip') as z:
 ck('outer.single_carrier',z.namelist()==[W+'-evidence.zip'])
 ck('outer.exact_carrier',z.read(W+'-evidence.zip')==inner)
targets=[]
with zipfile.ZipFile(R/'ORIGINAL_INNER.zip') as z:
 names=z.namelist();ns=set(names)
 ck('inner.unique3116',len(names)==len(ns)==3116);ck('inner.safe',all(not PurePosixPath(n).is_absolute() and '..' not in PurePosixPath(n).parts for n in names));ck('inner.all_crc',z.testzip() is None)
 en=W+'-export-manifest.json';ex=json.loads(z.read(en));ck('export.exact_members',ns==set(ex['members'])|{en})
 ck('export.failed_job_preserved',ex['job_status']=='failure' and not ex['old_import_roots_exported'] and not ex['provider_cache_exported'] and not ex['runtime_binary_archive_exported'])
 for n,x in ex['members'].items():
  d=z.read(n);i=z.getinfo(n);ck('export.body.'+n,len(d)==x['bytes']==i.file_size and sha(d)==x['sha256']);ck('export.mode.'+n,stat.S_ISREG(i.external_attr>>16) and stat.S_IMODE(i.external_attr>>16) in (0o444,0o600,0o644))
 selected=J(R/'SELECTED_ORIGINAL_ROWS.json');ck('selected.count',len(selected)==19)
 for x in selected:
  n=x['original_path'];d=z.read(n);i=z.getinfo(n);ck('selected.exact.'+n,d==(R/'selected_originals'/n).read_bytes() and len(d)==x['bytes'] and sha(d)==x['sha256'] and i.CRC==x['crc32'] and i.external_attr>>16==x['full_posix_mode'])
 pb=z.read(B+'/gate_pins.json');p=json.loads(pb);ck('pins.actual_active',pb==(A/'gate_pins.json').read_bytes())
 ck('pins.scope_enabled',p['enabled'] is True and p['native_task_fence']==1 and p['activation_blockers']==[] and p['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':'c0fe854c90d18dacc0ee2bee98abbe6c50b106f5fc64cc89e5ef18c539dd881f'})
 ck('review.actual_genuine',z.read(B+'/INDEPENDENT_CONTROL_REVIEW.json')==(A/'INDEPENDENT_CONTROL_REVIEW.json').read_bytes())
 omitted=J(P/'PIN_EXPORT_DATA_MODEL.json')['omitted_paths'];ck('pins.six_original_omissions',len(omitted)==6 and ex['omitted_regular_files']==[{'path':B+'/'+x,'reason':'not_the_new_object'} for x in omitted]);ck('pins.count3012',len(p['files'])==3012)
 for n,h in p['files'].items():ck('pin.'+n,B+'/'+n not in ns if n in omitted else B+'/'+n in ns and sha(z.read(B+'/'+n))==h)
 run=json.loads(z.read(W+'/evidence/run.json'));scope={'accepted_inputs':48,'new_modules':4,'new_endpoints':4,'native_stages':12}
 ck('run.original_head_failed',run['source_commit']==HEAD and run['status']=='failed')
 ck('run.original_pins',run['pins_sha256']==sha(pb)=='614758ba37b8fe3f4bbcbcea0674bcc1b0fbbd8d19c6b4ed866fd7dcc7b4dc1b')
 ck('run.exact_partial_scope',run['scope']==p['new_scope']==scope and len(run['targets'])==1 and len(run['stages'])==run['native_processes_started']==run['native_launch_attempts']==4)
 ck('run.no_old_or_canonical',all(run[k]==0 for k in ['old_source_compilations','old_replays','canonical_key_updates','version_probes']) and run['canonical_activation'] is False)
 m=json.loads(z.read(B+'/accepted_imports.json'));snap={x['module'].replace('.','/')+'.olean':x['object']['sha256'] for x in m['imports']}
 ck('accepted48.original_records',z.read(B+'/accepted_imports.json')==(P/'accepted_imports.json').read_bytes() and len(snap)==48 and run['accepted_import_snapshot']==snap and run['accepted_import_count']==48)
 ck('accepted48.links',len(run['accepted_import_links'])==48 and {k:v['object_sha256'] for k,v in run['accepted_import_links'].items()}==snap and all(v['target']=='/home/runner/work/_temp/'+W+'-imports/'+k for k,v in run['accepted_import_links'].items()))
 graph=json.loads(z.read(B+'/EXACT_SOURCE_CLOSURE.json'));ck('graph.exact52',run['source_graph']==graph['graph'] and graph['total_nodes']==len(run['source_graph'])==52 and graph['project_edges']==88 and graph['standard_edges']==5)
 ib=z.read(W+'/evidence/imports/intake.json');intake=json.loads(ib)
 ck('intake.exact48',sha(ib)==run['intake_sha256']=='57e8305e661838d5f05c401c00cbdbe9fa4ec64d74260c78559e2adfd9e9bae3' and intake['status']=='passed' and len(intake['modules'])==48 and intake['records']==[] and intake['context_conflicts']==[] and intake['native_commands_run']==0 and intake['object_snapshot']==snap)
 ck('runtime.exact',run['runtime']==p['runtime'] and run['runtime']['compiler_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023')
 ck('runtime.original_unknowns',run['original_compiler_binary_sha256'] is None and run['original_full_std_inventory'] is None and run['original_unknown_runtime_fields_preserved'] is True)
 ck('runtime.lean_path',run['lean_path']=='/home/runner/work/_temp/'+W+'/objects' and run['project_lean_roots']==[run['lean_path']]);rt('runtime.before',run['runtime_inventory_before_native'])
 t=p['targets'][0];actual=run['targets'][0];ep=json.loads(z.read(B+'/ENDPOINTS.json'))['endpoints'][0];mod=t['module'];stem=mod.split('.')[-1];mp=mod.replace('.','/');endpoint=t['endpoints'][0]
 srcn=W+'/lean/'+mp+'.lean';audn=W+'/lean/Audits/'+stem+'.lean';objn=W+'/objects/'+mp+'.olean';src=z.read(srcn);aud=z.read(audn);obj=z.read(objn);oh=sha(obj)
 ck('passed.module_endpoint',mod==actual['module']==ep['module'] and actual['status']=='passed' and ep['endpoint']==endpoint)
 ck('passed.source',src==z.read(B+'/'+t['source_file']) and len(src)==t['source_bytes'] and sha(src)==t['source_sha256']==actual['source_sha256'])
 ck('passed.audit',aud==z.read(B+'/'+t['audit_file']) and len(aud)==t['audit_bytes'] and sha(aud)==t['audit_sha256']==actual['audit_sha256'])
 ck('passed.object',len(obj)==6023432 and oh==actual['object_sha256']=='857b9cbe98b16eeeafc1438aa53f7283cb9c97436c318345b57b264caf92ad06' and obj==(R/'selected_originals'/objn).read_bytes())
 ck('passed.full_literal_types',ep['literal_type'] in src.decode() and ep['audit_literal_type'] in aud.decode() and sha(ep['literal_type'].encode())==ep['literal_type_sha256'] and sha(ep['audit_literal_type'].encode())==ep['audit_literal_type_sha256'])
 ck('passed.original_scope',(ep['original_binders'],ep['original_premises'],ep['conclusion_implications'])==(17,14,5) and ep['literal_type'].startswith(ep['public_telescope']))
 authority=p['source_authorities'][mod];rb=z.read(B+'/'+authority['file']);review=json.loads(rb)
 ck('passed.genuine_source',len(rb)==authority['bytes'] and sha(rb)==authority['sha256'] and review['status']=='PASS_UNCOMPILED' and review['complete_source_type']==ep['literal_type'] and review['complete_literal_audit_type']==ep['audit_literal_type'])
 ck('passed.no_escape',not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b',src.decode()+'\n'+aud.decode()))
 ck('passed.standard_axioms',actual['endpoint_axioms']=={endpoint:['propext','Classical.choice','Quot.sound']} and actual['trace_sha256'] is None and actual['canonical_replay_key'] is None)
 for j,s in enumerate(run['stages']):
  n='stage.'+str(j);log=z.read(W+'/evidence/'+s['log']);ck(n+'.log',sha(log)==s['log_sha256']);ck(n+'.cwd',s['cwd']=='/home/runner/work/_temp/'+W+'/lean');ck(n+'.bounded_time',0<=s['seconds']<1200)
  if j<3:
   label=['compile','official_replay','imported_audit'][j];ck(n+'.passed',s['module']==mod and s['stage']==label and s['status']=='passed' and s['returncode']==0)
   if j==1:ck(n+'.official_replay',s['command'][0].endswith('/checker/.lake/build/bin/lean4checker') and s['command'][1:]==[mod] and log==b'')
   else:
    tail=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']+(['-o',run['lean_path']+'/'+mp+'.olean',mp+'.lean'] if j==0 else ['Audits/'+stem+'.lean'])
    ck(n+'.exact_lean_command',s['command'][0].endswith('/toolchain/bin/lean') and s['command'][1:]==tail)
    ck(n+'.exact_log',log==b'' if j==0 else ' '.join(log.decode().split())=="'"+endpoint+"' depends on axioms: [propext, Classical.choice, Quot.sound]")
  else:
   ck(n+'.actual_next_failure',s['module']==p['targets'][1]['module'] and s['stage']=='compile' and s['status']=='failed' and s['returncode']==1 and ':499:30: error: unsolved goals' in log.decode() and '⊢ 14 ≤ 14' in log.decode())
  post=s['postcheck'];ck(n+'.unchanged48',post['status']=='passed' and post['accepted_import_count']==post['actual_link_count']==48 and post['restored_objects']=={'status':'passed','count':48} and post['mode_failures']==post['failures']==[])
  ck(n+'.unchanged_passed_object',post['new_object_hashes']=={mp+'.olean':oh});rt(n+'.runtime',post['runtime'])
 ck('original.only_passed_new_object',[n for n in names if n.endswith('.olean')]==[objn] and objn in ex['allowed_new_objects'] and len(ex['allowed_new_objects'])==4)
 ck('original.remaining_two_unattempted',all(s['module'] not in [x['module'] for x in p['targets'][2:]] for s in run['stages']))
 ck('original.failure_unchanged',run['latest_postcheck']==run['stages'][-1]['postcheck'] and run['failure_postcheck']['status']=='passed' and run['failure_import_modes']['status']=='passed');rt('failure.runtime',run['failure_runtime_postcheck'])
 targets.append({'label':t.get('label',stem),'module':mod,'endpoint':endpoint,'source_member':srcn,'audit_member':audn,'object_member':objn,'source_bytes':len(src),'source_sha256':sha(src),'source_git_blob_sha1':git(src),'audit_bytes':len(aud),'audit_sha256':sha(aud),'audit_git_blob_sha1':git(aud),'object_bytes':len(obj),'object_sha256':oh,'object_git_blob_sha1':git(obj),'original_zip_mode':z.getinfo(objn).external_attr>>16,'permission_mode':stat.S_IMODE(z.getinfo(objn).external_attr>>16),'literal_type':ep['literal_type'],'expanded_literal_audit_type':ep['audit_literal_type'],'public_telescope':ep['public_telescope'],'original_binders':17,'original_premises':14,'conclusion_implications':5,'additional_public_premises':0,'genuine_source_review':authority,'actual_stages':run['stages'][:3],'endpoint_axioms':actual['endpoint_axioms'],'new_result':'Exact previously reviewed actual196 branch TwelfthZero endpoint; complete original type retained.'})
bad=[c for c in checks if not c['pass']]
report={'schema':1,'status':'PASS_ROOT_ORIGINAL_NATIVE_PREFIX_VERIFICATION' if not bad else 'FAIL_ROOT_ORIGINAL_NATIVE_PREFIX_VERIFICATION','P196':'UNDECIDED','original_run':{'run':52022083425,'job':160848540719,'attempt':1,'head':HEAD,'aggregate':'failure'},'accepted_prefix':{'modules':1,'full_endpoints':1,'stages':3,'old_inputs':48,'closure_after_admission':49},'failed_next':{'module':p['targets'][1]['module'],'compile_returncode':1,'error':'Unclosed local natural reflexivity goal 14 <= 14 at499:30','later_modules_unattempted':2},'original_carriers':{'outer_bytes':len(outer),'outer_sha256':sha(outer),'sealed_bytes':len(inner),'sealed_sha256':sha(inner),'complete_members':3116},'original_acquisitions':{'LOG':1,'LOG_outcome':'transport_closed_no_complete_string_no_retry','ART':1,'ART_closed':True},'checks':checks,'check_count':len(checks),'failed_checks':bad,'targets':targets,'native_processes_by_verifier':0,'original_provider_calls_by_verifier':0,'native_acceptance_requires_custody_publication':True}
(R/'ROOT_ORIGINAL_NATIVE_CHECKS.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'failed':bad,'targets':[{'module':x['module'],'object_bytes':x['object_bytes'],'object_sha256':x['object_sha256']} for x in targets]}))
raise SystemExit(bool(bad))
