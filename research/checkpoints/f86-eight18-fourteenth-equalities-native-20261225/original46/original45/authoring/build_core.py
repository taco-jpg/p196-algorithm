import pathlib,json,hashlib,ast,copy,re
ROOT=pathlib.Path('/home/agent/uniform_eight18_tenth44_gate_0001')
P=ROOT/'packet'; OLD=P/'original43'
OLD_HEAD='21598f8ea77ab253b94ebc6cbda191037057faeb'
PACKET_ROOT='research/checkpoints/f86-eight18-tenth-correlated-native-20261225'
BRANCH='research/f86-eight18-tenth-correlated-native-20261225'
MODULE='P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTenthSupport'
ENDPOINT=MODULE+'.actual196_0001000_ten_eight_eighteen_tenth_support'
PRIOR='P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineEighteen'
EIGHT49='P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext'
SOURCE_COMMIT='ca99c1896aedfe1ea893bbfc80fab73f24048517'
REVIEW_COMMIT='f380347a21b9aac379ae881c4a04e29c5d327c2e'
ADMISSION='6227c257f5ffbfbd92660e735a7a4580e35deb9e'
CUSTODY='b3d7057aaddc200b66a3c6e5ee5824640ff9df38'
CUSTODY_ROOT='research/checkpoints/f86-eight18-explicit-carry-native-20261225/actual_51891982051_1'
TASK='p196-r64-eight18-tenth-native-44-1-1'
SCHEMA='p196-r64-eight18-tenth-native-v1'
STATUS='PASS_EIGHT18_TENTH44_SOURCE_CONTROL_REVIEW_INACTIVE'
SCOPE={'accepted_inputs':44,'new_modules':1,'new_endpoints':1,'native_stages':3}
def read(name):return json.loads((P/name).read_text())
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def record(name):
 b=(P/name).read_bytes();return {'file':name,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(name,o):
 dst=P/name;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_text(json.dumps(o,indent=2,ensure_ascii=False)+'\n')
def write_text(name,s):
 dst=P/name;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_text(s)
old_pins=read('original43/gate_pins.json')
old_manifest=read('original43/accepted_imports.json')
source_review=read('current_source/INDEPENDENT_SOURCE_REVIEW.json')
source_closure=read('current_source/EXACT_SOURCE_CLOSURE.json')
public=read('current_source/FULL_PUBLIC_TYPES.json')
source_file='sources/OuterElevenTenEightEighteenTenthSupport.lean.txt'
audit_file='audits/OuterElevenTenEightEighteenTenthSupport.lean.txt'
source,audit=record(source_file),record(audit_file)
review=record('current_source/INDEPENDENT_SOURCE_REVIEW.json')
authority={MODULE:{'file':review['file'],'bytes':review['bytes'],'sha256':review['sha256'],'review_commit':REVIEW_COMMIT,'candidate_commit':SOURCE_COMMIT}}
acceptance=read('eight18_admission/ROOT_ACCEPTANCE.json')
run=read('eight18_original/r64-eight18-native/evidence/run.json')
accepted=acceptance['accepted_endpoint']
row={'module':PRIOR,'imports':[EIGHT49]}
for role,sub,suffix in [('source','lean','.lean'),('object','objects','.olean')]:
 row[role]={'kind':'repository_file','repository':'taco-jpg/p196-algorithm','commit':CUSTODY,'path':CUSTODY_ROOT+'/original/r64-eight18-native/'+sub+'/'+PRIOR.replace('.','/')+suffix,'bytes':accepted[role]['bytes'],'sha256':accepted[role]['sha256'],'git_blob':accepted[role]['git_blob_sha1'],'original_mode':420}
row.update(trace=None,canonical_replay_key=None,original_acceptance={
 'cohort':'ROOT64_ORIGINAL_EIGHT18','root_acceptance_commit':ADMISSION,'root_acceptance':acceptance,
 'original_run_record_sha256':digest(P/'eight18_original/r64-eight18-native/evidence/run.json'),
 'original_source_mode':420,'original_object_mode':420,'original_trace_sha256':None,'original_canonical_replay_key':None,
 'source_object_mode_basis':'Exact selected original retained inner-ZIP regular member attributes, each mode420.',
 'new_native_execution':False,'new_ledger_membership':False,'original_unknowns_preserved':True})
component={'schema':1,'status':'GENUINE_ACCEPTED18_ORIGINAL_REUSE_ONLY','acceptance_commit':ADMISSION,'custody_commit':CUSTODY,'row':row,'authority':{
 'acceptance_commit':ADMISSION,'acceptance_file':'eight18_admission/ROOT_ACCEPTANCE.json','acceptance_sha256':digest(P/'eight18_admission/ROOT_ACCEPTANCE.json'),
 'custody_commit':CUSTODY,'custody_root':CUSTODY_ROOT,'original_run':51891982051,'original_job':160435301881,'original_attempt':1,
 'raw_object_git':accepted['object']['git_blob_sha1'],'original43_manifest_sha256':digest(OLD/'accepted_imports.json'),
 'source_object_original_mode':420,'trace':None,'canonical_replay_key':None,'original_input_unknowns_preserved':True,'current_local_original_object_rehosting':0},
 'source_freeze_status_preserved':'Eight18 was native-success with full custody pending at ca99 source freeze. Current admission is the separate exact6227 receipt; all historical bytes remain unchanged.'}
write('EIGHT18_ACCEPTED_COMPONENT.json',component)
manifest=copy.deepcopy(old_manifest)
manifest['purpose']='Exact original43 accepted rows plus the genuine original Eight18 source/object, with unchanged providers and no prior proof execution.'
manifest['accepted_roots']=[PRIOR];manifest['imports'].append(row)
manifest['authority'].update(historical43_authority_unchanged=True,current_extension='eight18_extension_authority')
manifest['eight18_extension_authority']=component['authority'];write('accepted_imports.json',manifest)
graph={r['module']:r['imports'] for r in manifest['imports']}
target_graph={MODULE:[PRIOR]};full_graph={**graph,**target_graph}
assert len(graph)==44 and full_graph=={n['module']:n['imports'] for n in source_closure['nodes']}
assert sum(d.startswith('P196.') for ds in full_graph.values() for d in ds)==81
closure={'schema':1,'status':'GENUINE_ACCEPTED44_CLOSED_SOURCE_GRAPH','accepted_inputs':44,'pending_inputs':0,'new_modules':1,'endpoints':1,'native_stages':3,'total_nodes':45,'project_edges':81,'standard_edges':5,'direct_imports':[PRIOR],'accepted_graph':graph,'target_graph':target_graph,'graph':full_graph,
 'historical_source_graph_file':'current_source/EXACT_SOURCE_CLOSURE.json','historical_pending_records_unchanged':True,'current_admission_commit':ADMISSION}
write('EXACT_SOURCE_CLOSURE.json',closure)
handoff={'schema':1,'status':'GENUINE_ACCEPTED44_INPUT_BINDING','original43_manifest_sha256':digest(OLD/'accepted_imports.json'),
 'accepted44_manifest_sha256':digest(P/'accepted_imports.json'),'source_candidate_commit':SOURCE_COMMIT,'source_review_commit':REVIEW_COMMIT,
 'original43_records_and_providers_unchanged':True,'historical_pending_source_status_unchanged':True,'new_consumer_accepted':False,
 'original43':{'bootstrap':OLD_HEAD,'root':'research/checkpoints/f86-eight18-explicit-carry-native-20261225','packet_tree':'a8aab31ab5ccd7cdf7fd1557eab6271d021d792f','files':1143},
 'new_accepted_input':component,'physical_restoration_by_author':False,'old_native_executions':0,'native_scope':SCOPE}
write('ACCEPTED44_HANDOFF.json',handoff)
endpoint={'module':MODULE,'endpoint':ENDPOINT,'literal_type':public['full_type'],'audit_literal_type':public['literal_expanded_audit_type'],
 'original_binders':17,'original_premises':14,'branch_conditions_as_implications':5,'public_quadruples':33,'predicate_definitions':public['support_definitions'],
 'literal_type_sha256':hashlib.sha256(public['full_type'].encode()).hexdigest(),'audit_literal_type_sha256':hashlib.sha256(public['literal_expanded_audit_type'].encode()).hexdigest()}
write('ENDPOINTS.json',{'schema':1,'endpoints':[endpoint],'scope':SCOPE,'unchanged_source_review':REVIEW_COMMIT})
old_code=(OLD/'run_gate.py').read_text();code=old_code;changes=[]
def change(label,before,after):
 global code
 assert before!=after and code.count(before)==1,(label,code.count(before))
 code=code.replace(before,after,1);changes.append({'label':label,'before':before,'after':after,'count':1})
def assign(name,value):
 node=next(n for n in ast.parse(code).body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id==name for t in n.targets))
 lines=code.splitlines(keepends=True);before=''.join(lines[node.lineno-1:node.end_lineno]);change('literal '+name,before,name+' = '+repr(value)+'\n')
change('current module description','"""One same-history Eight18 consumer; forty-three accepted inputs are restored without execution."""','"""One original17/14 Eight18 tenth-correlated consumer; forty-four accepted inputs are restored without execution."""')
assign('SCHEMA',SCHEMA);assign('EXACT_TARGETS',((MODULE,source['sha256'],audit['sha256']),));assign('EXACT_ENDPOINTS',{MODULE:ENDPOINT});assign('EXACT_SOURCE_AUTHORITIES',authority)
assign('TASK',TASK);assign('BRANCH',BRANCH);assign('SCOPE',SCOPE)
CODE=('run_gate.py','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','original43/run_gate.py','original43/original42/run_gate.py','original43/original42/original41/run_gate.py','original43/original42/original41/prior/original40/run_gate.py')
assert all((P/n).is_file() for n in CODE if n!='run_gate.py')
assign('CODE',CODE)
anchor='RUNTIME_RECORD_SHA = "8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"\n'
change('exact original43 data authority literals',anchor,anchor+'ORIGINAL43_CONTROLLER_SHA = '+repr(digest(OLD/'run_gate.py'))+'\nORIGINAL43_PINS_SHA = '+repr(digest(OLD/'gate_pins.json'))+'\nEIGHT49_MODULE = '+repr(EIGHT49)+'\n')
start=code.index('def validate_original_authority(');end=code.index('def preflight(',start)
change('accepted44 admission and exact unchanged original43 validator reuse',code[start:end],(ROOT/'authority_function.txt').read_text().rstrip()+'\n\n\n')
start=code.index('    required = set(CODE) | {');end=code.index('    frozen = ',start)
required=['WORKFLOW.yml','ACTUAL_NATIVE_CLAIM.json','accepted_imports.json','runtime_manifest.json','EXACT_SOURCE_CLOSURE.json','ACCEPTED44_HANDOFF.json','EIGHT18_ACCEPTED_COMPONENT.json','ENDPOINTS.json','CONTROL_REVIEW_REQUIREMENTS.json','INDEPENDENT_CONTROL_REVIEW.json','original43/gate_pins.json','current_source/INDEPENDENT_SOURCE_REVIEW.json','current_source/INDEPENDENT_BODY_BINDINGS.json','current_source/FULL_PUBLIC_TYPES.json','current_source/ENDPOINTS.json','current_source/EXACT_SOURCE_CLOSURE.json','current_source/authority/ACCEPTED_INPUTS43.json','eight18_admission/ROOT_ACCEPTANCE.json','eight18_admission/OUTCOME.json','eight18_admission/SOURCE_READBACK.json']
replacement='    required = set(CODE) | set('+repr(sorted(required))+')\n    prior_pins_path = packet / "original43/gate_pins.json"\n    need(regular(prior_pins_path) and digest(prior_pins_path) == ORIGINAL43_PINS_SHA,\n         "Exact original43 metadata pins absent")\n    required.update("original43/" + name for name in read_json(prior_pins_path)["files"])\n    required.update(row["file"] for row in EXACT_SOURCE_AUTHORITIES.values())\n    need(required.issubset(files), "Missing frozen immutable authorities")\n'
change('current required complete authority paths',code[start:end],replacement)
change('independent current control status','review.get("status") == "PASS_EIGHT18_43_SOURCE_CONTROL_REVIEW_INACTIVE"','review.get("status") == '+repr(STATUS))
change('current input handoff approval','files["ACCEPTED43_HANDOFF.json"]','files["ACCEPTED44_HANDOFF.json"]')
change('operative accepted44 closure count','"expected_import_count": 43','"expected_import_count": 44')
start=code.index('    for target, endpoint in zip(targets, endpoints):');end=code.index('    handoff, manifest, modules, graph = validate_original_authority(',start)
change('genuine root source-review fields and expanded full literal33 audit',code[start:end],(ROOT/'source_validation.txt').read_text().rstrip()+'\n')
change('actual44 restoration census','and len(intake["modules"]) == 43, "Forty-three original inputs were not restored")','and len(intake["modules"]) == 44, "Forty-four original accepted inputs were not restored")')
start=code.index('    added = modules["P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext"]')
end=code.index('    for path in evidence_root.rglob("*"):',start)
block=code[start:end];rest=block.split('\n',1)[1]
after='    for added in (modules[EIGHT49_MODULE], modules['+repr(PRIOR)+']):\n'+''.join('    '+line if line.strip() else line for line in rest.splitlines(keepends=True))
after=after.replace('Exact accepted49 original repository-file cache differs: ','Exact original accepted repository-file cache differs: ').replace('Original accepted49 Git identity differs: ','Original accepted repository-file Git identity differs: ')
change('same original repository-file validation for both accepted49 and accepted18',block,after)
change('receipt accepted18 census','accepted_eight49_count=1,\n','accepted_eight49_count=1, accepted_eight18_count=1,\n')
change('new exact acceptance description','Only one full-type same-history Eight18 tail consumer; forty-three accepted inputs unchanged, no canonical ledger/key or main publication.','Only one full-type same-history Eight18 tenth-correlated consumer; forty-four accepted inputs unchanged, no canonical ledger/key or main publication.')
ast.parse(code)
native_start='        def stage(target, stage_name, command, new_object=None):'
native_end='        need(len(record["targets"]) == 1'
def native(s):return s[s.index(native_start):s.index(native_end,s.index(native_start))]
assert native(code)==native(old_code) and len(native(code).encode())==3921
assert hashlib.sha256(native(code).encode()).hexdigest()=='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4'
inverse=code
for c in reversed(changes):
 assert inverse.count(c['after'])==1,c['label'];inverse=inverse.replace(c['after'],c['before'],1)
assert inverse==old_code
write_text('run_gate.py',code)
write('CONTROLLER_DELTA.json',{'schema':1,'baseline':record('original43/run_gate.py'),'current':record('run_gate.py'),'groups':changes,'whole_forward_exact':True,'whole_inverse_exact':True,'native_stage_bytes':3921,'native_stage_sha256':'cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4','current_project_code_executed':False})
old_workflow=(OLD/'WORKFLOW.yml').read_text();workflow=old_workflow;wchanges=[]
def wchange(label,before,after):
 global workflow
 count=workflow.count(before);assert count>0 and before!=after,(label,count)
 workflow=workflow.replace(before,after);wchanges.append({'label':label,'before':before,'after':after,'count':count})
wchange('fresh owned route/name/group/packet/live workflow','f86-eight18-explicit-carry-native','f86-eight18-tenth-correlated-native')
for prefix in ('"', "'", '/'):
 wchange('separate actual evidence and physical work paths '+prefix,prefix+'r64-eight18-',prefix+'r64-eight18-tenth-')
wchange('current schema','p196-r64-eight18-native-v1',SCHEMA)
wchange('bootstrap44 description','forty-three-input','forty-four-input')
wchange('current scope description','Eight18 tail','Eight18 tenth-correlated')
wchange('new exact endpoint source/audit/object/log names','OuterElevenTenEightFourNineEighteen','OuterElevenTenEightEighteenTenthSupport')
wchange('projected source identity','{"bytes":30052,"sha256":"20aab6b2f3c064eb0cd3c6c5a3cc799b6caa8c8131d64ea4b735d834820ae0df"}','{"bytes":'+str(source['bytes'])+',"sha256":"'+source['sha256']+'"}')
wchange('projected complete audit identity','{"bytes":3070,"sha256":"96e05ca88e33941d585dcb5b0e4cfe64a48e2b8a0bf62c9920621a21043e61cf"}','{"bytes":'+str(audit['bytes'])+',"sha256":"'+audit['sha256']+'"}')
wchange('original-evidence export schema','p196-r64-eight18-evidence-export-v1','p196-r64-eight18-tenth-evidence-export-v1')
wchange('separate artifact name','\n          name: f86-eight18-','\n          name: f86-eight18-tenth-')
inverse=workflow
for c in reversed(wchanges):
 assert inverse.count(c['after'])==c['count'],c['label'];inverse=inverse.replace(c['after'],c['before'])
assert inverse==old_workflow
write_text('WORKFLOW.yml',workflow)
write('WORKFLOW_DELTA.json',{'schema':1,'baseline':record('original43/WORKFLOW.yml'),'current':record('WORKFLOW.yml'),'groups':wchanges,'whole_forward_exact':True,'whole_inverse_exact':True,'native_commands_unchanged':True,'runtime_provider_unchanged':True,'projection_after_preservation_unchanged':True,'90_minute_outer_and_process_limits_unchanged':True})
pins=copy.deepcopy(old_pins)
pins.update(schema=SCHEMA,enabled=False,new_scope=SCOPE,closure={'file':'accepted_imports.json','sha256':digest(P/'accepted_imports.json'),'expected_import_count':44},
 targets=[{'module':MODULE,'source_file':source_file,'source_sha256':source['sha256'],'source_bytes':source['bytes'],
 'audit_file':audit_file,'audit_sha256':audit['sha256'],'audit_bytes':audit['bytes'],'source_imports':[PRIOR],'audit_imports':[MODULE],'endpoints':[ENDPOINT],'audit_print_names':{ENDPOINT:ENDPOINT}}],
 source_authorities=authority,native_task_fence=1,activation_blockers=['PENDING_GENUINE_INDEPENDENT_CURRENT_CONTROLS_REVIEW','ROOT_FRESH_LIVE_AUTHORITY_AND_ACTIVATION_REQUIRED'],
 proposed_branch=BRANCH,proposed_workflow='.github/workflows/research-f86-eight18-tenth-correlated-native-20261225.yml',
 current_dependency_admission={'commit':ADMISSION,'file':'eight18_admission/ROOT_ACCEPTANCE.json','bytes':25768,'sha256':digest(P/'eight18_admission/ROOT_ACCEPTANCE.json')},
 exact_new_endpoint_contract={'original_binders':17,'original_premises':14,'branch_conditions_as_implications':5,'public_quadruples':33},
 historical_original43_config={'commit':OLD_HEAD,'file':'original43/gate_pins.json','bytes':(OLD/'gate_pins.json').stat().st_size,'sha256':digest(OLD/'gate_pins.json')})
write('INDEPENDENT_CONTROL_REVIEW.json',{'schema':1,'status':'PENDING_GENUINE_INDEPENDENT_CONTROLS_REVIEW','approval':False,'scope':SCOPE,'qualification':'This author placeholder is not approval. A genuine complete independent receipt is mandatory before root finalization.'})
pins['control_review']={'file':'INDEPENDENT_CONTROL_REVIEW.json','sha256':digest(P/'INDEPENDENT_CONTROL_REVIEW.json')}
pins['files']={}
write('gate_pins.json',pins)
config=[]
for k in sorted(set(pins)|set(old_pins)):
 if k in ['files','control_review']:continue
 if pins.get(k)!=old_pins.get(k):
  config.append({'field':k,'before_present':k in old_pins,'before':old_pins.get(k),'after_present':k in pins,'after':pins.get(k)})
write('CONFIG_DELTA.json',{'schema':1,'baseline':record('original43/gate_pins.json'),'groups':config,'dependent_fields':['files','control_review.sha256'],'preserved_runtime_and_limits':pins['runtime']==old_pins['runtime'] and pins['limits']==old_pins['limits'],'historical_fields_retained_at':'original43/gate_pins.json','current_approval_pending':True})
write('CODE_REUSE.json',{'schema':1,'native_stage_unchanged':True,'native_stage_bytes':3921,'native_stage_sha256':'cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4','helpers':{n:record(n) for n in ['runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','runtime_manifest.json']},'prior_metadata_validator_paths':list(CODE[4:]),'old_proof_stage_calls':0,'source_compilation_targets':[MODULE]})
summary={'status':'STATIC_CORE_CONSTRUCTION_COMPLETE','controller_groups':len(changes),'workflow_groups':len(wchanges),'config_groups':len(config),'controller':record('run_gate.py'),'workflow':record('WORKFLOW.yml'),'accepted44':record('accepted_imports.json'),'scope':SCOPE,'source_review':REVIEW_COMMIT,'root_admission':ADMISSION,'native_body_sha256':'cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4','project_code_executed':False}
(ROOT/'BUILD_CORE_RESULT.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary))
