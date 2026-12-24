"""Read-only independent intake of Joint4/16 original artifact; no native proof processes."""
from pathlib import Path
import hashlib,io,json,zipfile,re,stat,collections,importlib.util
ROOT=Path('/tmp/p196-joint16-intake71/run51680555851');OUT=ROOT/'independent-r71';OUT.mkdir(exist_ok=True)
PP='home/runner/work/_temp/r74-joint16-packet/';EP='home/runner/work/_temp/r74-joint16-evidence/';WP=PP+'work/'
WORK='/home/runner/work/_temp/r74-joint16-packet/work'
SYS='/workspace/scratch/ffba608bf883/native_runtime/runtime'
COMP=SYS+'/toolchain/bin/lean';CHECKER=SYS+'/checker/.lake/build/bin/lean4checker'
NAMES=['P196.Actual196NongrowthAdjacency.'+x for x in ('TwoNongrowthHead','OneNineResidual','OneNineNextColumn','OneNineTwoNongrowth')]
SHA='f85da64fe6436612406cea1b9bce7f5750fd523139daf16bce2176ed2fc2edec'
COMMIT='02e39756e271ab9d023b471bcee5874deb137596'
RUNTIME='7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'
digest=lambda b:hashlib.sha256(b).hexdigest()
info=lambda b:{'bytes':len(b),'sha256':digest(b)}
def save(name,obj):
 p=OUT/name;p.write_text(json.dumps(obj,indent=2)+'\n');return {'path':str(p),**info(p.read_bytes())}
raw=(ROOT/'original-artifact.zip').read_bytes();assert len(raw)==31339360 and digest(raw)==SHA
z=zipfile.ZipFile(io.BytesIO(raw));assert len(z.infolist())==len(set(z.namelist()))==446 and z.testzip() is None
assert all(not n.startswith('/') and '..' not in Path(n).parts for n in z.namelist())
seen={}
def read(n):
 zi=z.getinfo(n);assert not zi.is_dir() and not stat.S_ISLNK(zi.external_attr>>16)
 b=z.read(zi);seen[n]=info(b);return b
def J(n):return json.loads(read(n))
def spec(n):
 if n not in seen:read(n)
 return {'kind':'archive_member','archive':'joint4_actual','member':n,**seen[n]}
oldpath=Path('/tmp/p196-global71/joint_input/JOINT_ORIGINAL_INPUT_PREFLIGHT.json')
oldraw=oldpath.read_bytes();assert digest(oldraw)=='b12c11c9f9c62f04296bdd13865185ec73e69b6a67bbb57e4ab09b0a0a95ce3f';old=json.loads(oldraw)
hp=Path('/tmp/p196-global71/gate_draft/restore_imports.py');assert digest(hp.read_bytes())=='0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802'
sp=importlib.util.spec_from_file_location('r71_joint_parser',hp);helper=importlib.util.module_from_spec(sp);sp.loader.exec_module(helper)
result=J(EP+'result.json');contract=J(PP+'controller/gate_contract.json')
assert result['status']=='PASS_4_STRICT_COMPILES_4_SAME_OBJECT_REPLAYS_16_IMPORTED_TYPES_AXIOMS'
assert result['target_modules']==NAMES and result['new_module_count']==4
assert result['endpoint_count']==result['new_endpoint_count']==16 and result['dependency_count']==19
assert result['errors']==[] and result['dependency_recompilations']==result['old_dependency_new_math_credit']==0
assert result['native_processes_started']==len(result['commands'])==9
assert result['fabricated_traces_or_keys'] is False and result['canonical_verify_py_executed'] is False
assert result['preflight']=='PASS' and result['within_combined_budget'] is True and result['combined_elapsed_seconds']<1200
assert result['resources']['memory_bytes']==8589934592 and result['resources']['parallelism']==1 and len(result['resources']['actual_affinity'])==1
assert contract['toolchain']=='leanprover/lean4:v4.19.0' and contract['allow_dependency_recompilation'] is False
assert digest(read(PP+'controller/run_joint16.py'))==contract['runner_sha256']
assert digest(read(PP+'controller/lean_source.py'))==contract['scanner']['sha256']
FLAGS=['-j1','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true']
assert contract['strict_flags']==FLAGS
ENV={'LANG':'C.UTF-8','LC_ALL':'C.UTF-8','LD_LIBRARY_PATH':SYS+'/toolchain/lib/lean','LEAN_NUM_THREADS':'1','LEAN_PATH':WORK,'LEAN_SYSROOT':SYS+'/toolchain'}
rb=J(EP+'runtime-binding.json')
assert rb['environment']==ENV and rb['compiler']==COMP and rb['checker']==CHECKER
assert rb['checker_commit_from_original_control']=='e11f65c651edd58d68ba260015d2bfde5102cd7f'
assert rb['checker_sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
assert rb['compiler_sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
runtime_member='workspace/scratch/ffba608bf883/native_runtime/export_evidence/runtime_manifest.json'
raw=read(runtime_member);assert digest(raw)==RUNTIME;rt=json.loads(raw)
assert len(rt['files'])==5145
assert collections.Counter(r['type'] for r in rt['files'])=={'file':4672,'directory':461,'symlink':12}
assert sum(r['bytes'] for r in rt['files'] if r['type']=='file')==1832847521
rtbefore=J(EP+'runtime-before.json');rtafter=J(EP+'runtime-after.json')
assert rtbefore==rtafter and rtbefore['status']=='PASS' and rtbefore['manifest_sha256']==RUNTIME
assert rtbefore['entries']==5145 and rtbefore['filesystem_entries']==5151 and len(rtbefore['implicit_parent_directories'])==6
for rec in [*rb['original_receipts'].values(),rb['fresh_hydration_receipt']]:
 assert info(read(rec['path'].lstrip('/')))=={'bytes':rec['bytes'],'sha256':rec['sha256']}
dependencies={}
for d in old['dependencies']:
 pair={}
 for role in ('source','object'):
  s=d['actual'][role];b=read(s['archive_member']);assert info(b)=={'bytes':s['bytes'],'sha256':s['sha256']}
  pair[role]=info(b)
  if role=='source':assert helper.lean_imports(b)==d['imports']
 pair['accepted_carrier']=d['original_baseline']['recorded_accepted_carrier'];dependencies[d['module']]=pair
assert len(dependencies)==19 and set(contract['receipt_pins'])==set(old['original_receipt_members'])
for name,s in old['original_receipt_members'].items():
 assert info(read(s['archive_member']))=={'bytes':s['bytes'],'sha256':s['sha256']}
 assert contract['receipt_pins'][name]['sha256']==s['sha256'] and contract['receipt_pins'][name]['bytes']==s['bytes']
db=J(EP+'dependencies-before.json');da=J(EP+'dependencies-after.json')
assert db['status']=='PASS' and db['records']==da==dependencies
wb=J(EP+'work-before.json');wa=J(EP+'work-after.json')
assert all(wa.get(n)==row for n,row in wb.items())
assert set(wa)-set(wb)=={n.replace('.','/')+ext for n in NAMES for ext in ('.olean','.ilean','.c')}
for n,row in wa.items():assert info(read(WP+n))==row
nested={}
for name in ('frozen-inputs.zip','work-products-after.zip'):
 raw=read(EP+name)
 with zipfile.ZipFile(io.BytesIO(raw)) as inner:
  assert len(inner.namelist())==len(set(inner.namelist())) and inner.testzip() is None
  binding_index=None
  for member in inner.namelist():
   if inner.getinfo(member).is_dir():continue
   if name=='frozen-inputs.zip' and member=='frozen-input-bindings.json':
    binding_raw=inner.read(member);binding=json.loads(binding_raw)
    external={'/home/runner/work/_temp/r74-joint16-runtime-receipt.json',SYS.rsplit('/runtime',1)[0]+'/export_evidence/export_receipt.json',SYS.rsplit('/runtime',1)[0]+'/export_evidence/runtime_manifest.json',COMP,CHECKER}
    assert set(binding)=={'/'+PP+n for n in inner.namelist() if n!='frozen-input-bindings.json'}|external
    for original,identity in binding.items():
     if original in {COMP,CHECKER}:
      original_row=next(x for x in rt['files'] if x['path']=='runtime/'+original[len(SYS)+1:])
      assert identity=={'bytes':original_row['bytes'],'sha256':original_row['sha256']}
     else:assert info(read(original.lstrip('/')))==identity
    binding_index={**info(binding_raw),'entries':len(binding),'all_original_bindings_verified':True,'external_runtime_metadata_count':3,'external_binary_identities_bound_to_original_full_runtime_manifest':2}
   else:assert inner.read(member)==read(PP+member),member
  nested[name]={**info(raw),'members':len(inner.namelist()),'direct_members_byte_identical':True,'generated_binding_index':binding_index}
sources={};objects={};imports={}
for n in NAMES:
 stem=n.replace('.','/');sr=read(WP+stem+'.lean');ob=read(WP+stem+'.olean')
 sources[n]=info(sr);objects[n]=info(ob);imports[n]=helper.lean_imports(sr)
 assert sources[n]==wb[stem+'.lean'] and stem+'.olean' not in wb and objects[n]==result['compiler_emitted_objects'][n]
 assert not re.search(r'(?m)^\s*(?:axiom|constant)\s|\b(?:sorry|admit)\b',sr.decode())
assert sources[NAMES[1]]['sha256']=='3caaf7c06202780b24764feb4121c582393d43a5d8cdf10fae6a2076f5eff572'
for t in old['source_only_targets']:
 if t['module']!=NAMES[1]:assert sources[t['module']]=={'bytes':t['bytes'],'sha256':t['sha256']}
audit_member=WP+'audits/ImportedJointStrictAudit.lean';audit=read(audit_member)
assert len(audit)==12052 and digest(audit)=='3a340ae1c24da05455dcbaceec8fb522236cb6047de8ef92fc01905e8b3e85d0'
assert contract['audit']['sha256']==digest(audit) and contract['audit']['bytes']==len(audit)
rules=J(EP+'source-rules.json');assert rules['status']=='PASS' and rules['errors']==[] and rules['explicit_audit_examples']==16
assert rules['scanner_sha256']==contract['scanner']['sha256'] and len(rules['import_graph'])==23
for d in old['dependencies']:assert rules['import_graph'][d['module']]==d['imports']
for n in NAMES:assert rules['import_graph'][n]==imports[n]
STAGES=[f'compile-{i}' for i in range(1,5)]+[f'replay-{i}' for i in range(1,5)]+['imported-type-axiom-audit']
assert [c['stage'] for c in result['commands']]==STAGES
stage_summary=[]
for index,stage in enumerate(STAGES):
 c=J(EP+stage+'.command.json');assert c==result['commands'][index]
 assert c['status']=='PASS' and c['exit_code']==0 and read(EP+stage+'.exitcode')==b'0\n'
 assert c['cwd']==WORK and c['environment']==ENV and c['memory_bytes']==8589934592
 assert c['actual_affinity']==result['resources']['actual_affinity']
 assert 0<c['remaining_wall_seconds']<=1200 and 0<=c['elapsed_seconds']<c['remaining_wall_seconds']
 log=read(c['log'].lstrip('/'));assert info(log)=={'bytes':c['log_bytes'],'sha256':c['log_sha256']}
 if stage.startswith('compile-'):
  i=int(stage.split('-')[1]);n=NAMES[i-1];stem=WORK+'/'+n.replace('.','/')
  assert c['command']==[COMP,*FLAGS,'--root='+WORK,'-o',stem+'.olean','-i',stem+'.ilean','-c',stem+'.c',stem+'.lean']
  assert c['module']==n and c['source_sha256']==sources[n]['sha256'] and c['compiler_emitted_object']==objects[n]
  assert c['objects_before']=={m:objects[m] for m in NAMES[:i-1]}
 elif stage.startswith('replay-'):
  i=int(stage.split('-')[1]);n=NAMES[i-1]
  assert c['command']==[CHECKER,'-v',n] and c['module']==n and c['source_sha256']==sources[n]['sha256']
  assert c['input_object']==objects[n] and c['objects_before']==objects and c['same_object_official_replay'] is True
  selection=[{'module':n,'path':WORK+'/'+n.replace('.','/')+'.olean',**objects[n]}]
  assert c['prefix_selection_before']==c['prefix_selection_after']==selection
  assert log.decode()=='replaying '+n+'\n'
 else:
  assert c['command']==[COMP,*FLAGS,'--root='+WORK,WORK+'/audits/ImportedJointStrictAudit.lean']
  assert c['source_sha256']==digest(audit) and c['objects_before']==objects
 stage_summary.append({'stage':stage,'module':c['module'],'exit_code':0,'seconds':c['elapsed_seconds'],
 'command_receipt':spec(EP+stage+'.command.json'),'log':spec(c['log'].lstrip('/'))})
boundary_specs=[]
for name in ['preflight']+[s+'-'+v for s in STAGES for v in ['before','after']]+['final']:
 row=J(EP+'boundaries/'+name+'.json');assert row['status']=='PASS' and row['dependencies']==dependencies
 if name=='preflight':expected={}
 elif name.startswith('compile-'):
  i=int(name.split('-')[1]);count=i-1 if name.endswith('-before') else i;expected={n:objects[n] for n in NAMES[:count]}
 else:expected=objects
 assert row['compiler_emitted_objects']==expected
 boundary_specs.append(spec(EP+'boundaries/'+name+'.json'))
assert len(boundary_specs)==20
matches=re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",read(EP+'imported-type-axiom-audit.log').decode(),re.S)
assert len(matches)==16 and len({n for n,_ in matches})==16
axioms={n:[a.strip() for a in v.split(',') if a.strip()] for n,v in matches}
assert list(axioms)==result['endpoints']==contract['endpoints'] and axioms==result['axioms']
assert set(contract['allowed_axioms'])=={'propext','Classical.choice','Quot.sound'}
assert all(set(v)<=set(contract['allowed_axioms']) for v in axioms.values())
assert re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',audit.decode())==list(axioms)
assert len(re.findall(r'(?m)^example\b',audit.decode()))==16
meta={n:json.loads((ROOT/n).read_bytes()) for n in ['run-metadata.json','jobs-metadata.json','artifacts-metadata.json']}
assert meta['run-metadata.json']['id']==51680555851 and meta['run-metadata.json']['head_sha']==COMMIT and meta['run-metadata.json']['conclusion']=='success'
job=next(x for x in meta['jobs-metadata.json']['jobs'] if x['id']==159754679298)
assert job['run_id']==51680555851 and job['conclusion']=='success'
artifact=next(x for x in meta['artifacts-metadata.json']['artifacts'] if x['id']==17806856589)
assert artifact['size_in_bytes']==31339360
cp=Path('/tmp/p196-global71/global207_final/JOINT_SOURCE_CONTRACT_REVIEW.json')
cr=cp.read_bytes();assert digest(cr)=='a68b5a1f0d4604302df2a91a6604c768415b463ca622696810f5e41ceb98865e'
rows=[];records=[]
for i,n in enumerate(NAMES,1):
 compile_member=EP+f'compile-{i}.command.json';s=spec(compile_member);s['id']=s['sha256'];records.append(s)
 rows.append({'module':n,'imports':imports[n],
 'source':spec(WP+n.replace('.','/')+'.lean'),'object':spec(WP+n.replace('.','/')+'.olean'),
 'original_acceptance':{
 'status':'ACTUAL_STRICT_COMPILE_SAME_OBJECT_OFFICIAL_REPLAY_AND_FULL16_TYPE_AXIOM_AUDIT',
 'source_commit':COMMIT,'run_id':51680555851,'job_id':159754679298,'artifact_id':17806856589,
 'record_sha256':s['sha256'],'record_module_entry':J(compile_member),
 'compile_receipt':spec(compile_member),'replay_receipt':spec(EP+f'replay-{i}.command.json'),
 'imported_type_axiom_receipt':spec(EP+'imported-type-axiom-audit.command.json'),
 'original_run_receipt':spec(EP+'result.json'),
 'endpoint_axioms':{k:v for k,v in axioms.items() if k.startswith(n+'.')},
 'trace_sha256':None,'replay_key':None,
 'trace_key_note':'Original standalone compiler/replay receipts; no Lake trace or acceptance key was emitted or invented.'}})
receipt_specs={n:spec(n) for n in list(seen) if n.startswith(EP) and not n.endswith('.zip')}
fragment={'schema':'p196-r71-joint4-actual-provider-fragment-v1','status':'FOUR_ORIGINAL_OBJECTS_ACCEPTED_BY_ACTUAL_EVIDENCE_INTAKE',
'enabled':False,'providers':{'joint4_actual':{'kind':'artifact','artifact_id':17806856589,'format':'zip','bytes':31339360,'sha256':SHA}},
'records':records,'imports':rows,'original_receipts':receipt_specs,
'original_audit_source':spec(audit_member),'original_contract':spec(PP+'controller/gate_contract.json'),
'original_controller':spec(PP+'controller/run_joint16.py'),'new_native_work_by_intake':0,
'invented_replay_keys':False,'global_p196_verdict':'UNRESOLVED'}
fragment_meta=save('JOINT4_ACTUAL_PROVIDERS.json',fragment)
review={'schema':'p196-r71-joint4-actual-acceptance-intake-v1',
'status':'PASS_ACTUAL_FOUR_MODULE_SIXTEEN_ENDPOINT_ACCEPTANCE',
'source_commit':COMMIT,'run_id':51680555851,'job_id':159754679298,'artifact_id':17806856589,
'archive':{'path':str(ROOT/'original-artifact.zip'),'bytes':31339360,'sha256':SHA,'members':446,'crc_passed':True},
'original_result':spec(EP+'result.json'),'native_process_count':9,'strict_compiles':4,'official_same_object_replays':4,
'original_imported_type_axiom_audit_count':1,'audited_endpoint_count':16,'allowed_axioms':sorted(contract['allowed_axioms']),
'actual_endpoint_axioms':axioms,'source_bindings':sources,'object_bindings':objects,'source_imports':imports,
'commands':stage_summary,'source_contract_boundary':{'unchanged_three_sources':True,
'residual_source_sha256':sources[NAMES[1]]['sha256'],'original_full16_audit_unchanged':True,
'independent_review':{'path':str(cp),**info(cr)}},
'original19_source_object_pairs_rehashed_and_unchanged':True,'original52_receipt_bytes_and_contract_pins_unchanged':True,
'all20_process_boundary_snapshots_verified':True,'boundary_receipts':boundary_specs,
'all_original_work_files_unchanged':True,'only_four_compiler_product_triples_added':True,
'nested_original_evidence':nested,
'runtime':{'manifest':spec(runtime_member),'before':spec(EP+'runtime-before.json'),'after':spec(EP+'runtime-after.json'),
'binding':spec(EP+'runtime-binding.json'),'entries':5145,'regular_files':4672,'directories':461,'symlinks':12,
'ordinary_parent_directories':6,'full_recorded_before_after_checks_identical':True,
'compiler_sha256':rb['compiler_sha256'],'checker_sha256':rb['checker_sha256'],
'checker_source_commit':rb['checker_commit_from_original_control']},
'provider_fragment':fragment_meta,'baseline_original_input_preflight':{'path':str(oldpath),**info(oldraw)},
'original_metadata':{n:info((ROOT/n).read_bytes()) for n in ['run-metadata.json','jobs-metadata.json','artifacts-metadata.json','original-job.log']},
'trace_key_policy':'No standalone trace or accepted-kernel key invented; exact actual compile/replay/type receipts retained.',
'scope':'Original Joint4/16 acceptance and dependency intake only; no Global3/9 or P196 resolution.',
'native_proof_processes_by_intake':0,'network_requests':0,'API_writes':0,'old_reproofs':0}
review_meta=save('JOINT4_ACCEPTANCE_INTAKE_REVIEW.json',review)
members_meta=save('SELECTED_ORIGINAL_MEMBERS.json',seen)
print(json.dumps({'review':review_meta,'providers':fragment_meta,'selected_members':members_meta,'objects':objects}))

