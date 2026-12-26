"""Author DATA-only inspection. Never imports or executes any project controller, helper or proof."""
from pathlib import Path
import ast,copy,hashlib,json,re,stat,sys

B=Path('/home/agent/uniform_eight18_tenth44_gate_0001'); P=B/'packet'
checks=[]
def ck(name,condition,detail=None):
 row={'name':name,'pass':bool(condition)}
 if detail is not None:row['detail']=detail
 checks.append(row)
 if not condition:print('FAILED '+name,flush=True)
def raw(n):return (P/n).read_bytes()
def text(n):return raw(n).decode('utf-8')
def data(n):return json.loads(raw(n))
def sha(b):return hashlib.sha256(b).hexdigest()
def ident(n):
 b=raw(n)
 return {'path':n,'bytes':len(b),'sha256':sha(b),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def constants(s):
 out={}
 for n in ast.parse(s).body:
  if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
   try:out[n.targets[0].id]=ast.literal_eval(n.value)
   except (ValueError,TypeError):pass
 return out
def function(s,name):
 n=next(x for x in ast.parse(s).body if isinstance(x,ast.FunctionDef) and x.name==name)
 return ''.join(s.splitlines(True)[n.lineno-1:n.end_lineno])
def imports(s):return re.findall(r'(?m)^import\s+(\S+)\s*$',s)
def path_for(module,suffix):return module.replace('.','/')+suffix
def record_check(label,n,r):
 a=ident(n)
 ck(label+' bytes',a['bytes']==r['bytes'])
 ck(label+' SHA256',a['sha256']==r['sha256'])
 ck(label+' Git',a['git_blob_sha1']==r.get('git_blob_sha1',r.get('git_blob',r.get('sha'))))
 ck(label+' regular mode',not(P/n).is_symlink() and stat.S_IMODE((P/n).stat().st_mode)==0o644 and r.get('mode','100644')=='100644')

allnames=[p.relative_to(P).as_posix() for p in sorted(P.rglob('*')) if p.is_file()]
ck('No private transfer body',all('TRANSFER_PRIVATE' not in n for n in allnames))
ck('No symlinks in prepared packet',all(not p.is_symlink() for p in P.rglob('*')))
pins=data('gate_pins.json');oldpins=data('original43/gate_pins.json');c=constants(text('run_gate.py'));oc=constants(text('original43/run_gate.py'))
code=text('run_gate.py');oldcode=text('original43/run_gate.py');workflow=text('WORKFLOW.yml')
scope={'accepted_inputs':44,'new_modules':1,'new_endpoints':1,'native_stages':3}
limits={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864}
ck('Current scope',pins['new_scope']==c['SCOPE']==scope)
ck('Current resources',pins['limits']==c['LIMITS']==oldpins['limits']==limits)
ck('Current disabled honesty',pins['enabled'] is False and bool(pins['activation_blockers']))
ck('Current control placeholder',data('INDEPENDENT_CONTROL_REVIEW.json')['approval'] is False and data('INDEPENDENT_CONTROL_REVIEW.json')['status']=='PENDING_GENUINE_INDEPENDENT_CONTROLS_REVIEW')
ck('Exact current schema',pins['schema']==c['SCHEMA']=='p196-r64-eight18-tenth-native-v1')
ck('Current8 code inputs',len(c['CODE'])==8 and len(set(c['CODE']))==8)
ck('Current branch',c['BRANCH']==pins['proposed_branch']=='research/f86-eight18-tenth-correlated-native-20261225')
ck('Current exact workflow route',pins['proposed_workflow']=='.github/workflows/research-f86-eight18-tenth-correlated-native-20261225.yml')
ck('Runtime data exact',pins['runtime']==oldpins['runtime'])
ck('Toolchain exact',pins['toolchain']==oldpins['toolchain']=='leanprover/lean4:v4.19.0')
for n in ['runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','runtime_manifest.json']:
 ck('Unchanged '+n,raw(n)==raw('original43/'+n))
for n in c['CODE']:ast.parse(text(n));ck('AST syntax only '+n,True)
for f in ['need','digest','regular','unique_object','read_json','relative','load_helper','expected_row','validate_ten_fifth_authority','validate_original38_authority','validate_accepted_pair']:
 ck('Exact inherited definition '+f,function(code,f)==function(oldcode,f))
for file,current,count in [('CONTROLLER_DELTA.json','run_gate.py',20),('WORKFLOW_DELTA.json','WORKFLOW.yml',12)]:
 d=data(file); trial=text(d['baseline']['file'])
 record_check(file+' baseline',d['baseline']['file'],d['baseline']);record_check(file+' current',current,d['current'])
 ck(file+' group census',len(d['groups'])==count)
 for i,r in enumerate(d['groups']):
  ck(file+' forward count '+str(i),trial.count(r['before'])==r['count'])
  trial=trial.replace(r['before'],r['after'])
 ck(file+' full forward',trial==text(current))
 for i,r in reversed(list(enumerate(d['groups']))):
  ck(file+' inverse count '+str(i),trial.count(r['after'])==r['count'])
  trial=trial.replace(r['after'],r['before'])
 ck(file+' full inverse',trial==text(d['baseline']['file']))
native=code[code.index('        def stage('):code.index('        need(len(record["targets"])')]
oldnative=oldcode[oldcode.index('        def stage('):oldcode.index('        need(len(record["targets"])')]
ck('Full native stage unchanged',native==oldnative)
ck('Full native stage bytes/SHA',len(native.encode())==3921 and sha(native.encode())=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4')
main=function(code,'main');preflight=function(code,'preflight');authority=function(code,'validate_original_authority');binder=function(code,'bind_restored')
ck('Disabled checked before preflight',main.index('if pins.get("enabled") is not True:')<main.index('preflight(packet, pins)'))
ck('Disabled rc2 retained','return 2' in main.split('preflight(packet, pins)',1)[0])
ck('Current restored status fails overall','if result["restored_objects"]["status"] != "passed":\n            result["status"] = "failed"' in main)
ck('Mode and runtime failure propagate','if result["mode_failures"]:\n            result["status"] = "failed"' in main and 'if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"' in main)
ck('Postcheck before native','postcheck()\n        limits = helper.limits' in main)
ck('No current object exists reuse','need(not obj.exists() and not obj.is_symlink()' in native)
ck('Three required stages exact',all('stage(target, "'+n+'"' in native for n in ['compile','official_replay','imported_audit']))
ck('Standard warnings/error/options unchanged','flags = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]' in native)
ck('Prior metadata-only explicit call','original.validate_original_authority(prior, prior_pins, helper, restore)' in authority and 'original.main(' not in code)
ck('Whole44 original boundary checks','len(intake["modules"]) == 44' in binder and 'stat.S_IMODE(source.stat().st_mode) == stat.S_IMODE(obj.stat().st_mode) == 0o444' in binder)
ck('Original35 retained mode/trace/key guard',all(s in binder for s in ['len(names) == 695','stat.S_IMODE(zi.external_attr >> 16) == spec["mode"]','old["original_provider_replay_key"] is None']))
ck('Both original49/18 repository-file cached identities',all(s in binder for s in ['modules[EIGHT49_MODULE]','OuterElevenTenEightFourNineEighteen','spec["git_blob"]','frozen[str(cached)]']))

baseline=json.loads((B/'AUTHENTICATED_ORIGINAL43_METADATA.json').read_bytes())
tree=baseline['packet_tree']; rows=json.loads((B/'ORIGINAL43_BYTE_BINDINGS.json').read_bytes())
actualtree={r['path']:r for r in tree['tree'] if r['type']=='blob'}
ck('Baseline actual complete tree',tree['sha']=='a8aab31ab5ccd7cdf7fd1557eab6271d021d792f' and tree['truncated'] is False and len(actualtree)==1143)
ck('Baseline exact complete set',set(actualtree)=={r['path'] for r in rows}=={n[len('original43/'):] for n in allnames if n.startswith('original43/')})
for r in rows:
 n='original43/'+r['path'];record_check('Original43 '+r['path'],n,r);a=actualtree[r['path']]
 ck('Original43 actual Git '+r['path'],a['sha']==r['git_blob_sha1'] and a['mode']==r['mode'] and a['size']==r['bytes'])
ck('Original43 exact operative pin SHA',ident('original43/gate_pins.json')['sha256']==c['ORIGINAL43_PINS_SHA'])
ck('Original43 exact controller SHA',ident('original43/run_gate.py')['sha256']==c['ORIGINAL43_CONTROLLER_SHA'])
for n,h in oldpins['files'].items():ck('Original pin '+n,sha(raw('original43/'+n))==h)
oldreview=data('original43/INDEPENDENT_CONTROL_REVIEW.json')
ck('Genuine old43 review schema',oldreview['schema']==1 and oldreview['status']=='PASS_EIGHT18_43_SOURCE_CONTROL_REVIEW_INACTIVE')
ck('Genuine old43 review limits/scope',oldreview['approved_scope']==oldpins['new_scope'] and oldreview['approved_limits']==limits)
ck('Genuine old43 review code',oldreview['approved_code_sha256']=={n:oldpins['files'][n] for n in oc['CODE']})
ck('Genuine old43 full immutable map',oldreview['approved_immutable_input_sha256']=={n:v for n,v in oldpins['files'].items() if n!='INDEPENDENT_CONTROL_REVIEW.json'})

accepted=data('accepted_imports.json');old=data('original43/accepted_imports.json');historical=data('current_source/authority/ACCEPTED_INPUTS43.json');component=data('EIGHT18_ACCEPTED_COMPONENT.json')
oldrows=old['imports'];newrow=component['row'];newname=newrow['module']
ck('Exact43old44current census',len(oldrows)==43 and len(accepted['imports'])==44)
ck('All43 rows byte-value identities',accepted['imports']==oldrows+[newrow])
for r in oldrows:ck('Every original row '+r['module'],next(x for x in accepted['imports'] if x['module']==r['module'])==r)
ck('All original provider definitions unchanged',accepted['providers']==old['providers'])
ck('Historical source manifest delta exactly enabled/purpose',historical['enabled'] is False and old['enabled'] is True and {k:v for k,v in historical.items() if k not in ['enabled','purpose']}=={k:v for k,v in old.items() if k not in ['enabled','purpose']})
ck('Resolver manifest schema enabled',accepted['schema']=='p196-r71-global-accepted-provider-manifest-v1' and accepted['enabled'] is True)
ck('No pending/input conflicts',accepted['pending_roots']==accepted['pending_producers']==accepted['context_conflicts']==[])
ck('Direct accepted root ordered singleton',accepted['accepted_roots']==[newname])
changed={'purpose','accepted_roots','imports','authority','eight18_extension_authority'}
ck('All other manifest fields preserved',{k:v for k,v in accepted.items() if k not in changed}=={k:v for k,v in old.items() if k not in changed})
ck('Historical authority unchanged within explicit extension',accepted['authority']=={**old['authority'],'historical43_authority_unchanged':True,'current_extension':'eight18_extension_authority'})
ck('Exact new component authority',accepted['eight18_extension_authority']==component['authority'])
for role in ['source','object']:
 r=newrow[role]
 ck('New18 '+role+' repository provider',r['kind']=='repository_file' and r['repository']=='taco-jpg/p196-algorithm' and r['commit']=='b3d7057aaddc200b66a3c6e5ee5824640ff9df38' and r['original_mode']==420)
 ck('New18 '+role+' already-hosted immutable path',r['path'].startswith('research/checkpoints/f86-eight18-explicit-carry-native-20261225/actual_51891982051_1/original/r64-eight18-native/'))
ck('No invented trace/key',newrow['trace'] is None and newrow['canonical_replay_key'] is None)
resolver=text('restore_imports.py')
ck('Unchanged resolver supports repository_file','repository_file' in resolver and 'git_blob' in resolver)
ck('Original provider mode is bound by current authority','"original_mode": 420' in authority and newrow['source']['original_mode']==newrow['object']['original_mode']==420)

approval=data('eight18_admission/ROOT_ACCEPTANCE.json');custody=data('eight18_admission/OUTCOME.json');rb=data('eight18_admission/SOURCE_READBACK.json');ep=approval['accepted_endpoint']
run=data('eight18_original/r64-eight18-native/evidence/run.json');export=data('eight18_original/r64-eight18-native-export-manifest.json')
ck('Acceptance exact hash',sha(raw('eight18_admission/ROOT_ACCEPTANCE.json'))=='30067df0455ad3284d5df0771c4d9c184ce9cc991adea5f3af5b81c84e247954')
ck('Acceptance actual schema/status',approval['schema']==1 and approval['status']=='ACCEPTED_ORIGINAL_NATIVE_THEOREM')
ck('Acceptance original identity',tuple(approval['original'][k] for k in ['run_id','job_id','attempt','bootstrap','artifact_id'])==(51891982051,160435301881,1,'21598f8ea77ab253b94ebc6cbda191037057faeb',17889253978))
ck('Acceptance root checks',approval['root_checks']['check_count']==33 and approval['root_checks']['failed']==[] and all(r['pass'] is True for r in approval['root_checks']['checks']))
ck('Acceptance full original17/14',ep['original_binders']==17 and ep['original_premises']==14)
ck('Acceptance original unknown fields',approval['original_unknowns_preserved'] is True and ep['trace_sha256'] is None and ep['canonical_replay_key'] is None)
q=approval['authority_preservation'];ck('Acceptance honest absent physical roots',q['physical_import_roots_and_runtime_rehashed_now'] is False and q['unknown_original_compiler_binary_sha256'] is None and q['unknown_original_full_std_inventory'] is None and q['Eight49_original_source_mode'] is None)
ck('Independent custody exact actual schema',custody['schema']==1 and custody['status']=='PASS_EIGHT18_COMPLETE_ORIGINAL_CUSTODY')
ck('Independent custody exact authority binding',sha(raw('eight18_admission/OUTCOME.json'))==approval['independent_custody']['outcome']['sha256'] and approval['independent_custody']['commit']=='b3d7057aaddc200b66a3c6e5ee5824640ff9df38')
v=custody['verification'];ck('Original complete custody census',(v['checks'],v['all_pass'],v['archive_members'],v['export_payloads'],v['bootstrap_complete_bodies'],v['current_git_body_bindings'])==(10120,True,1235,1234,1143,1143))
ck('Original acquisitions exactly once',custody['custody']['root_original_log_acquisitions']==custody['custody']['root_original_artifact_acquisitions']==1 and custody['custody']['reviewer_original_provider_requests']==0)
ck('Full custody readback',sha(raw('eight18_admission/SOURCE_READBACK.json'))==approval['independent_custody']['readback']['sha256'] and rb['publication']['complete_files']==121 and all(r['pass'] is True and r['complete_body_read'] is True for r in rb['publication']['all_complete_remote_body_reads']))
selected=json.loads((B/'SELECTED_ORIGINAL18_BINDINGS.json').read_bytes())
ck('Selected exact9originals',len(selected)==9)
for r in selected:record_check('Selected original '+r['path'],'eight18_original/'+r['path'],r)
ck('Accepted original run exact schema/status',run['schema']=='p196-r64-eight18-native-v1-receipt' and run['status']=='passed')
ck('Accepted original full same receipt',run['scope']==oldpins['new_scope'] and run['runtime']==pins['runtime'] and run['pins_sha256']==sha(raw('original43/gate_pins.json')) and run['source_commit']==approval['original']['bootstrap'])
ck('Accepted original native census',run['native_processes_started']==run['native_launch_attempts']==3 and run['stages']==approval['original']['native_stages'] and run['targets']==approval['original']['targets'])
ck('Accepted original no old work',all(run[k]==0 for k in ['old_source_compilations','old_replays','canonical_key_updates','version_probes']) and run['canonical_activation'] is False)
ck('Accepted original complete43snapshot',run['accepted_import_snapshot']=={path_for(r['module'],'.olean'):r['object']['sha256'] for r in oldrows})
oldgraph={r['module']:r['imports'] for r in oldrows}
ck('Accepted original graph/source authority',run['source_graph']=={**oldgraph,newname:[c['EIGHT49_MODULE']]} and run['original_acceptance_authority']==old['authority'])
ck('Accepted original intake bytes',run['intake_sha256']==sha(raw('eight18_original/r64-eight18-native/evidence/imports/intake.json')))
ck('Accepted original runtime unknowns',run['original_compiler_binary_sha256'] is None and run['original_full_std_inventory'] is None and run['original_unknown_runtime_fields_preserved'] is True)
ax={ep['name']:['propext','Classical.choice','Quot.sound']}
ck('Accepted original exact axioms',ep['endpoint_axioms']==run['targets'][0]['endpoint_axioms']==ax)
ck('Accepted original object rawGit/modes',ep['object']['git_blob_sha1']=='64535552f784bcaa02bab727b9fbb90aeb344a53' and ep['object']['original_zip_mode']==420 and ep['object']['publication_git_mode']=='100644')
for role,directory,suffix in [('source','lean','.lean'),('object','objects','.olean')]:
 n='eight18_original/r64-eight18-native/'+directory+'/'+path_for(newname,suffix);record_check('Accepted original '+role,n,ep[role])
 ck('Accepted original '+role+' exact provider',newrow[role]['bytes']==ep[role]['bytes'] and newrow[role]['sha256']==ep[role]['sha256'] and newrow[role]['git_blob']==ep[role]['git_blob_sha1'])
source=text('eight18_original/r64-eight18-native/lean/'+path_for(newname,'.lean'));audit=text('eight18_original/r64-eight18-native/lean/Audits/OuterElevenTenEightFourNineEighteen.lean')
ck('Accepted original literal source exact',source.split('theorem '+ep['name'].rsplit('.',1)[1],1)[1].split(' := by',1)[0]==ep['source_type'])
ck('Accepted original literal audit exact',audit.split('\nexample',1)[1].split(' :=',1)[0]==ep['full_literal_type'])
ck('Accepted original imports',imports(source)==[c['EIGHT49_MODULE']] and imports(audit)==[newname])
ck('Current row binds full acceptance',newrow['original_acceptance']['root_acceptance']==approval and newrow['original_acceptance']['original_run_record_sha256']==sha(raw('eight18_original/r64-eight18-native/evidence/run.json')))
ck('Original exact export schema/census',export['schema']=='p196-r64-eight18-evidence-export-v1' and export['job_status']=='success' and len(export['members'])==1234)
for r in selected:
 if r['path']=='r64-eight18-native-export-manifest.json':continue
 ck('Original selected export '+r['path'],export['members'][r['path']]=={'bytes':r['bytes'],'sha256':r['sha256']})
for i,stage in enumerate(run['stages']):
 ck('Original stage status '+str(i),stage['stage']==['compile','official_replay','imported_audit'][i] and stage['returncode']==0 and stage['status']=='passed' and stage['module']==newname)
 n='eight18_original/r64-eight18-native/evidence/'+stage['log'];ck('Original stage log '+str(i),sha(raw(n))==stage['log_sha256'])
 pc=stage['postcheck'];ck('Original43 complete postcheck '+str(i),pc['status']=='passed' and pc['accepted_import_count']==pc['actual_link_count']==43 and pc['restored_objects']=={'status':'passed','count':43} and pc['failures']==pc['mode_failures']==[])
 ck('Original same object after stage '+str(i),pc['new_object_hashes']=={path_for(newname,'.olean'):ep['object']['sha256']})
 rt=pc['runtime'];ck('Original exact runtime after stage '+str(i),rt['status']=='passed' and rt['manifest_sha256']==c['RUNTIME_SHA'] and rt['actual_entries']==5151 and rt['expected_records_sha256']==rt['actual_records_sha256']==c['RUNTIME_RECORD_SHA'] and rt['missing']==rt['extra']==rt['changed']==[])
ck('Original latest preservation',run['latest_postcheck']==run['stages'][-1]['postcheck'])

st=json.loads((B/'AUTHENTICATED_SOURCE_TREE.json').read_bytes());strows={r['path']:r for r in st['tree'] if r['type']=='blob'}
ck('Current exact95 source/review actual tree',st['sha']=='a6e0c295477f16237c424f00c5f89ac60a761b05' and st['truncated'] is False and len(strows)==95)
for n,r in strows.items():
 i=ident('current_source/'+n);ck('Source/review actual Git '+n,i['git_blob_sha1']==r['sha'] and i['bytes']==r['size'] and r['mode']=='100644')
review=data('current_source/INDEPENDENT_SOURCE_REVIEW.json');bindings=data('current_source/INDEPENDENT_BODY_BINDINGS.json');public=data('current_source/FULL_PUBLIC_TYPES.json');declaration=data('current_source/ENDPOINTS.json')
ck('Root source review exact bytes/hash',ident('current_source/INDEPENDENT_SOURCE_REVIEW.json')['bytes']==10446 and sha(raw('current_source/INDEPENDENT_SOURCE_REVIEW.json'))=='ddaa3cad94698dc29417cc8d263bc0498e3b523baa33f61cab329b1a3594cc43')
ck('Root source review direct schema',review['schema']==1 and review['status']=='PASS_UNCOMPILED' and review['candidate_commit']=='ca99c1896aedfe1ea893bbfc80fab73f24048517')
target=pins['targets'][0];endpoint=data('ENDPOINTS.json')['endpoints'][0]
ck('Exact one target constants',[(t['module'],t['source_sha256'],t['audit_sha256']) for t in pins['targets']]==list(c['EXACT_TARGETS']) and target['endpoints']==[c['EXACT_ENDPOINTS'][target['module']]])
ck('Exact source authority schema',pins['source_authorities']==c['EXACT_SOURCE_AUTHORITIES'])
for role in ['source','audit']:
 record_check('Current target '+role,target[role+'_file'],review[role]);ck('Current target '+role+' exacthash',target[role+'_sha256']==review[role]['sha256'])
source=text(target['source_file']);audit=text(target['audit_file']);marker='theorem '+target['endpoints'][0].rsplit('.',1)[1]
literal=source.split(marker,1)[1].split(' := by',1)[0].lstrip('\n');alit=audit.split('\nexample',1)[1].split(' :=',1)[0].lstrip('\n')
ck('Current full source17/14 type',literal==review['complete_source_type']==public['full_type']==declaration['full_type']==endpoint['literal_type'])
ck('Current literal audit expanded',alit==review['complete_literal_audit_type']==public['literal_expanded_audit_type']==declaration['literal_expanded_audit_type']==endpoint['audit_literal_type'])
ck('Current full telescope preserved',literal.split(' :\n',1)[0]==public['public_telescope'] and public['original_binders']==17 and public['original_premises']==14)
ck('Current source/audit full copied bytes',raw(target['source_file'])==raw('current_source/draft/OuterElevenTenEightEighteenTenthSupport.lean.txt') and raw(target['audit_file'])==raw('current_source/draft/FullTypeAudit.lean.txt'))
ck('Current literal complete33correlations',source.count(public['support_definitions'])==1 and len(re.findall(r'\((\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)',public['support_definitions']))==33 and re.findall(r'\((\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)',public['support_definitions'])==re.findall(r'\((\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)',alit))
ck('Current single original imports',imports(source)==target['source_imports']==[newname] and imports(audit)==target['audit_imports']==[target['module']])
ck('Exact axiom print',re.findall(r'(?m)^#print axioms\s+(\S+)\s*$',audit)==target['endpoints'])
expected_scope={'module':target['module'],'endpoint':target['endpoints'][0],'original_binders':17,'original_premises':14,'branch_conditions_as_implications':5,'new_public_premises':0,'public_quadruples':33,'accepted_inputs_at_source_freeze':43,'pending_inputs_at_source_freeze':1,'new_modules':1,'new_endpoints':1,'prospective_native_stages':3}
ck('Root actual source scope exact',review['scope']==expected_scope)
ck('Root source checks/qualification',review['verification']=={'status':'PASS_UNCOMPILED_INDEPENDENT_SOURCE_REVIEW','checks':726,'failed':[],'new_model_evaluations':0,'Lean_calls':0,'official_checker_calls':0,'original_provider_requests':0} and review['limitations']['compiled'] is False and review['limitations']['replayed'] is False)
ck('Root source current admission',review['dependency_qualification']['current_actual_acceptance']['commit']=='6227c257f5ffbfbd92660e735a7a4580e35deb9e' and review['dependency_qualification']['current_actual_acceptance']['sha256']==sha(raw('eight18_admission/ROOT_ACCEPTANCE.json')))
ck('Source original87 body-map schema',bindings['schema']==1 and bindings['candidate']==review['candidate_commit'] and len(bindings['files'])==87)
for r in bindings['files']:
 record_check('Source original87 '+r['path'],'current_source/'+r['path'],r)
 ck('Source original87 actual authority '+r['path'],r['passed'] is True and r['actual_git']==r['git_blob_sha1'] and r['actual_size']==r['bytes'] and r['actual_mode']==r['mode']=='100644')

closure=data('EXACT_SOURCE_CLOSURE.json');graph={r['module']:r['imports'] for r in accepted['imports']};full={**graph,target['module']:target['source_imports']};sg=data('current_source/EXACT_SOURCE_CLOSURE.json')
ck('Graph exact44accepted plus1',len(graph)==44 and len(full)==45 and closure['accepted_graph']==graph and closure['graph']==full and closure['target_graph']=={target['module']:target['source_imports']})
ck('Source historical same fullgraph',{n['module']:n['imports'] for n in sg['nodes']}==full)
ck('Exact81 project and5Std edges',sum(d.startswith('P196.') for ds in full.values() for d in ds)==81 and sum(d=='Std' for ds in full.values() for d in ds)==5)
reached=set();active=set()
def visit(n):
 if n=='Std':return
 if n not in full or n in active:raise ValueError('missing/cyclic '+n)
 if n in reached:return
 active.add(n)
 for d in full[n]:visit(d)
 active.remove(n);reached.add(n)
visit(target['module']);ck('No missing/unused/cyclic input',reached==set(full))
handoff=data('ACCEPTED44_HANDOFF.json');ck('Exact current handoff manifest',handoff['original43_manifest_sha256']==sha(raw('original43/accepted_imports.json')) and handoff['accepted44_manifest_sha256']==sha(raw('accepted_imports.json')) and handoff['new_consumer_accepted'] is False)
ck('Historical source stayspending',handoff['historical_pending_source_status_unchanged'] is True and sg['status']=='EXACT_SOURCE_CLOSURE_ACCEPTED43_PLUS_ONE_PENDING')
ck('No stale current source locator',pins['new_source_commit']==review['candidate_commit'] and pins['new_source_review_commit']=='f380347a21b9aac379ae881c4a04e29c5d327c2e')

claim=data('ACTUAL_NATIVE_CLAIM.json')['task']
ck('Current genuine claim exact',claim=={'taskId':'p196-r64-eight18-tenth-native-44-1-1','agentNumber':64,'owner':'bowen','fence':1,'status':'active','resultEventId':None,'updatedAt':1798260112963,'expiresAt':1798261012963})
ck('Fence exact positive equality guard',all(t in preflight for t in ['claim["fence"] == pins.get("native_task_fence")','claim.get("owner") == "bowen"','claim.get("agentNumber") == 64','claim["expiresAt"] - claim["updatedAt"] == 900000']))
ck('Workflow exact route repeated',all(t in workflow for t in ['branches: [research/f86-eight18-tenth-correlated-native-20261225]','refs/heads/research/f86-eight18-tenth-correlated-native-20261225',"live=Path('.github/workflows/research-f86-eight18-tenth-correlated-native-20261225.yml')"]))
ck('Workflow root packet path','research/checkpoints/f86-eight18-tenth-correlated-native-20261225' in workflow)
ck('Workflow max90min/processsame','timeout-minutes: 90' in workflow and 'LEAN_NUM_THREADS: "1"' in workflow)
ck('Workflow first attempt/rootpermissions',all(t in workflow for t in ['github.run_attempt == 1','persist-credentials: false','contents: read','actions: read']))
ck('Workflow metadata-preflight mandatory before hydration',workflow.index(' --check')<workflow.index('Restore the exact previously exported runtime')<workflow.index('Verify exactly one new Eight18 tenth-correlated'))
ck('Workflow exact oldruntime provider','actions/artifacts/17786433755/zip' in workflow)
ck('Workflow seal before projection',workflow.index("with zipfile.ZipFile(out,'w'")<workflow.index('# Read-only byte projection'))
ck('Workflow projection no nativeclaims',"'native_acceptance_claimed':False" in workflow and "'projected_partial_objects_are_not_accepted':True" in workflow)
projection=data('ORIGINAL_BYTE_PROJECTION.json');ck('Projection current workflow descriptor',projection['workflow']=={'file':'WORKFLOW.yml',**{k:v for k,v in ident('WORKFLOW.yml').items() if k!='path'}})
for role in ['source','audit']:record_check('Projection '+role,target[role+'_file'],projection[role])
ck('Exactly9 projected paths',len(projection['expected_paths'])==9 and all('"'+n+'"' in workflow for n in projection['expected_paths']))
ck('Exact source/audit projection sizes/hash',all(str(target[r+'_bytes']) in workflow and target[r+'_sha256'] in workflow for r in ['source','audit']))

req=data('CONTROL_REVIEW_REQUIREMENTS.json');ck('Required real control status',req['required_status']=='PASS_EIGHT18_TENTH44_SOURCE_CONTROL_REVIEW_INACTIVE' and req['required_status'] in preflight)
ck('Eight code hash current map',req['approved_code_sha256']=={n:sha(raw(n)) for n in c['CODE']})
ck('Control scope/limits exact',req['approved_scope']==scope and req['approved_limits']==limits)
ck('Control workflow/handoff exact',req['approved_workflow_sha256']==sha(raw('WORKFLOW.yml')) and req['approved_input_handoff_sha256']==sha(raw('ACCEPTED44_HANDOFF.json')))
ck('Control descriptor exactlytwofields',set(pins['control_review'])=={'file','sha256'} and pins['control_review']=={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':sha(raw('INDEPENDENT_CONTROL_REVIEW.json'))})
ck('Current operative closureexact',pins['closure']=={'file':'accepted_imports.json','sha256':sha(raw('accepted_imports.json')),'expected_import_count':44})
d=data('CONFIG_DELTA.json');trial={k:v for k,v in oldpins.items() if k!='files'}
for r in d['groups']:
 ck('Config before '+r['field'],(r['field'] in trial)==r['before_present'] and trial.get(r['field'])==r['before'])
 if r['after_present']:trial[r['field']]=r['after']
 else:trial.pop(r['field'],None)
ck('Config whole forward',trial=={k:v for k,v in pins.items() if k!='files'})
for r in reversed(d['groups']):
 if r['before_present']:trial[r['field']]=r['before']
 else:trial.pop(r['field'],None)
ck('Config whole inverse',trial=={k:v for k,v in oldpins.items() if k!='files'})
ck('Complete current pin set',set(pins['files'])==set(allnames)-{'gate_pins.json'})
for n,h in pins['files'].items():ck('Current immutable hash '+n,sha(raw(n))==h)
for mapname,key,excluded in [('BODY_BINDINGS.json','rows',{'BODY_BINDINGS.json','SOURCE_MANIFEST.json','gate_pins.json'}),('SOURCE_MANIFEST.json','files',{'SOURCE_MANIFEST.json','gate_pins.json'})]:
 rows=data(mapname)[key];ck(mapname+' complete scope',{r['path'] for r in rows}==set(allnames)-excluded and len(rows)==len(set(allnames)-excluded))
 for r in rows:ck(mapname+' complete row '+r['path'],r==ident(r['path']))
report={'schema':1,'status':'PASS_AUTHOR_STATIC_DATA_INSPECTION' if all(r['pass'] for r in checks) else 'FAILED_AUTHOR_STATIC_DATA_INSPECTION',
 'qualification':'Own author data checker only. No project controller/helper/metadata--check/Lean/checker/model/native/provider/ref operation executed. This does not grant independent controls approval.',
 'scope':scope,'check_count':len(checks),'checks':checks,'failed':[r for r in checks if not r['pass']],
 'files':len(allnames),'bytes':sum(len(raw(n)) for n in allnames),'pins':len(pins['files']),'immutable_approval_rows':len(pins['files'])-1,
 'code_hashes':len(c['CODE']),'native_body':{'bytes':len(native.encode()),'sha256':sha(native.encode())},
 'controller_groups':20,'workflow_groups':12,'config_groups':len(d['groups']),
 'old_original_inputs_reexecuted':0,'old_models_reexecuted':0,'current_controller_executed':False,'current_native_acceptance':False}
(B/'AUTHOR_STATIC_VERIFICATION.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='checks'},indent=2))
sys.exit(0 if not report['failed'] else 1)
