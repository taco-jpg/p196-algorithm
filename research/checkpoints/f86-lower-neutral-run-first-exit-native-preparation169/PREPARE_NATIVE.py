from pathlib import Path
from decimal import Decimal
import ast, copy, hashlib, json, os, re

ROOT=Path(__file__).resolve().parent
SOURCE=ROOT/'source';OBJECTS=ROOT/'objects';PACKET=ROOT/'packet'
BASE=Path('/workspace/scratch/root468-lower-head-resolved169/native')
INPUT_BASE=Path('/workspace/scratch/root468-lower-return-scalar-cases168/native')
ADAPT=Path('/workspace/scratch/uniform-existing-neutral-run-import-adaptation-0001')
REVIEW=Path('/workspace/scratch/root468-lower-first-exit-source-review169')
CHECKED=Path('/workspace/scratch/uniform-lower-head-checked169-publication-0001')
CLAIM=Path('/workspace/scratch/root468-lower-ports-current-claim169.json')
COMMIT='af6ce8dbc8074e0455e6579456b75ba4029dfbc5'
READBACK='67f41d82eca3c8cc84359d85ed5b0e07ba58e03b'
SOURCE_ROOT='research/checkpoints/f86-existing-neutral-run-import-adaptation-source'
PEER_COMMIT='cf9148d12db4016d14885a8ee3d8c13bfd43d73f'
PEER_READBACK='71faa36af9430f76d4d023f5f9e72ee3a963430c'

def pin(path):
 p=Path(path);n=p.stat().st_size;h=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for chunk in iter(lambda:f.read(1048576),b''):h.update(chunk);g.update(chunk)
 return {'bytes':n,'sha256':h.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def textpin(text):
 b=text.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(path,value):
 p=Path(path);p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(value,indent=2)+'\n')
def exact_copy(old,new):
 p=Path(new);p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(Path(old).read_bytes());return pin(p)

assert not (ROOT/'ACTIVATION_CONSUMED.json').exists()
assert not (ROOT/'LEAN_VERIFICATION.json').exists()
assert not (ROOT/'PRELAUNCH_AUTHORITY.json').exists()
assert not (ROOT/'PRELAUNCH_PUBLICATION.json').exists()
for p in [SOURCE,OBJECTS,PACKET]:p.mkdir(parents=True,exist_ok=True)
baseline=(BASE/'verify_three_stages.py').read_text()
runner=baseline;operations=[]
def replace(label,old,new):
 global runner
 assert runner.count(old)==1,(label,runner.count(old))
 runner=runner.replace(old,new,1);operations.append({'label':label,'old':old,'new':new,'occurrences':1})

replace('exact62 existing inputs and four source files',
 "assert len(inputs['objects'])==63 and len(inputs['runtime_and_standard'])==1476",
 "assert len(inputs['objects'])==62 and len(inputs['runtime_and_standard'])==1476 and len(inputs['sources'])==4")
replace('precheck count report',
 "return {'input_objects':63,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True}",
 "return {'input_objects':62,'standard_objects':1471,'runtime_components':5,'source_files':4,'exact':True}")
replace('source and immutable review authority',
 "assert authority['source_commit']==inputs['source_commit']=='72c344c9828bfd197202fef751443fc28bc52950'",
 """assert authority['source_commit']==inputs['source_commit']=='af6ce8dbc8074e0455e6579456b75ba4029dfbc5'
assert authority['source_readback']==inputs['source_readback']=='67f41d82eca3c8cc84359d85ed5b0e07ba58e03b'
assert inputs['source_root']=='research/checkpoints/f86-existing-neutral-run-import-adaptation-source'
assert inputs['source_readback_root']==inputs['source_root']+'-readback'
assert authority['approved_preparation_commit']==publication['approved_preparation_commit']
assert re.fullmatch(r'[0-9a-f]{40}',authority['approved_preparation_commit'])
assert authority['source_review_commit']=='cf9148d12db4016d14885a8ee3d8c13bfd43d73f'
assert authority['source_review_readback']=='71faa36af9430f76d4d023f5f9e72ee3a963430c'
source_review=json.loads((root/'SOURCE_REVIEW.json').read_text())
assert source_review['status']=='PASS_INDEPENDENT_SOURCE_REVIEW_UNCOMPILED'
assert source_review['candidate']==inputs['source_commit'] and source_review['readback']==inputs['source_readback']
assert source_review['source_changes_requested']==0 and source_review['compiled'] is False
control_review=json.loads((root/'ROOT_CURRENT_CONTROL_REVIEW.json').read_text())
assert control_review['approved_preparation_commit']==authority['approved_preparation_commit']
assert control_review['status']=='PASS_ROOT_CURRENT_CONTROL_REVIEW'""")
replace('six new native processes',"assert authority['new_processes_allowed']==3 and authority['limits']==limits",
 "assert authority['new_processes_allowed']==6 and authority['limits']==limits")
replace('complete published current review bindings',
 "for field,name in [('runner','verify_three_stages.py'),('inputs','INPUT_BINDINGS.json'),\n                    ('authority','PRELAUNCH_AUTHORITY.json'),('history','PRIOR_ATTEMPT_HISTORY.json')]:",
 "for field,name in [('runner','verify_six_stages.py'),('inputs','INPUT_BINDINGS.json'),\n                    ('authority','PRELAUNCH_AUTHORITY.json'),('history','PRIOR_ATTEMPT_HISTORY.json'),\n                    ('source_review','SOURCE_REVIEW.json'),('source_review_binding','SOURCE_REVIEW_BINDING.json'),\n                    ('root_control_review','ROOT_CURRENT_CONTROL_REVIEW.json')]:")
old_targets="""module=inputs['module'];assert module=='LowerNineMatchedExitHeadResolved'
assert inputs['explicit_imports']==['LowerNineMatchedExitReturn']
assert inputs['explicit_project_imports']==inputs['explicit_imports']
assert not (objects/(module+'.olean')).exists()"""
new_targets="""targets=inputs['targets']
assert [x['module'] for x in targets]==['ExistingNeutralBandRunSupplier','LowerFirstExitCarryPorts']
assert inputs['explicit_imports']=={
    'ExistingNeutralBandRunSupplier':['P196.Foundations.LychrelDigitSums'],
    'LowerFirstExitCarryPorts':['LowerNineFiniteMatchedExit','ExistingNeutralBandRunSupplier']}
assert inputs['explicit_project_imports']==inputs['explicit_imports']
assert not {'LowerNineMatchedExitReturn','LowerNineMatchedExitHeadResolved'} & {x['module'] for x in inputs['objects']}
assert inputs['search_path']=={
    'LEAN_PATH':str(objects)+':'+str(runtime/'lean4/lib/lean'),
    'PATH':str(runtime/'lean4/bin')+':/usr/bin:/bin',
    'LD_LIBRARY_PATH':str(runtime/'lean4/lib/lean')}
for target in targets:
    module=target['module']
    assert not (objects/(module+'.olean')).exists()
    assert target['imports']==inputs['explicit_imports'][module]
    source_text=(source/inputs['sources'][target['source_key']]['relative_path']).read_text()
    audit_text=(source/inputs['sources'][target['audit_key']]['relative_path']).read_text()
    assert re.findall(r'^import (.+)$',source_text,re.M)==target['imports']
    assert re.findall(r'^import (.+)$',audit_text,re.M)==[module]
    source_queries=re.findall(r'^#print axioms (.+)$',source_text,re.M)
    assert [target['query_namespace']+x for x in source_queries]==target['source_queries']
    assert re.findall(r'^#print axioms (.+)$',audit_text,re.M)==target['audit_queries']"""
replace('two exact targets and dependency order',old_targets,new_targets)
replace('current complete lower ledger',
 "assert prior==Decimal('302.58634452699588') and prior_native==Decimal('202.07229618299588') and history['cost_reset'] is False",
 "assert prior==Decimal('358.00835215599588') and prior_native==Decimal('235.68781026199588') and history['cost_reset'] is False")
replace('two-component report identity',
 "report={'schema':1,'status':'RUNNING','source_commit':inputs['source_commit'],'source_readback':inputs['source_readback'],",
 "report={'schema':1,'status':'RUNNING','source_commit':inputs['source_commit'],'source_readback':inputs['source_readback'],\n    'source_root':inputs['source_root'],'source_readback_root':inputs['source_readback_root'],'target_count':2,'planned_stages':6,")
old_stages="""names=['same_u26_nine_one_fourteen_lower_matched_exit_head_resolved']
source_names=['P196.Research.LowerNineMatchedExitHeadResolved.'+x for x in names]
audit_names=['literal_'+x for x in names]
stages=[
 ('01_compile',module,'compile',[str(lean),*flags,'-o',str(objects/(module+'.olean')),inputs['sources']['source']['relative_path']],source_names),
 ('02_official_replay',module,'official_replay',[str(checker),module],[]),
 ('03_literal_audit',module,'literal_audit',[str(lean),*flags,inputs['sources']['audit']['relative_path']],audit_names)]"""
new_stages="""stages=[]
for index,target in enumerate(targets):
    module=target['module'];offset=index*3
    stages.extend([
      (str(offset+1).zfill(2)+'_compile',module,'compile',
       [str(lean),*flags,'-o',str(objects/(module+'.olean')),inputs['sources'][target['source_key']]['relative_path']],target['source_queries']),
      (str(offset+2).zfill(2)+'_official_replay',module,'official_replay',[str(checker),module],[]),
      (str(offset+3).zfill(2)+'_literal_audit',module,'literal_audit',
       [str(lean),*flags,inputs['sources'][target['audit_key']]['relative_path']],target['audit_queries'])])
assert len(stages)==6"""
replace('carrier then consumer compile replay literal audit',old_stages,new_stages)
ast.parse(runner)
inverse=runner
for operation in reversed(operations):
 assert inverse.count(operation['new'])==1,operation['label']
 inverse=inverse.replace(operation['new'],operation['old'],1)
assert inverse==baseline
assert runner[runner.index('current_charge=Decimal(0)'):]==baseline[baseline.index('current_charge=Decimal(0)'):]
(ROOT/'verify_six_stages.py').write_text(runner)
delta={'schema':1,'baseline':{'path':str(BASE/'verify_three_stages.py'),'binding':pin(BASE/'verify_three_stages.py'),
    'checked_head_commit':'8f21865bb81616401cb321b36a04555e6b220937','checked_head_readback':'ad2bc48e700cf2ef35305ab1443359a904c11d52'},
    'current':pin(ROOT/'verify_six_stages.py'),'operations':operations,'whole_forward_inverse':True,
    'stage_execution_accounting_and_exception_cleanup_tail_byte_exact':True,'native_execution':0}
write(ROOT/'RUNNER_EXACT_DELTA.json',delta)
prior_inputs=json.loads((INPUT_BASE/'INPUT_BINDINGS.json').read_text())
assert len(prior_inputs['objects'])==62 and len(prior_inputs['runtime_and_standard'])==1476
assert not {'LowerNineMatchedExitReturn','LowerNineMatchedExitHeadResolved'} & {x['module'] for x in prior_inputs['objects']}
object_rows=[];transfers=[]
for old in prior_inputs['objects']:
 src=Path(old['path']);dst=OBJECTS/old['relative_path'];dst.parent.mkdir(parents=True,exist_ok=True)
 assert pin(src)==old['binding'] and src.stat().st_mode&0o777==old['permissions']
 if not dst.exists():os.link(src,dst)
 assert pin(dst)==old['binding'] and dst.stat().st_mode&0o777==old['permissions']
 row=copy.deepcopy(old);row['path']=str(dst);row['restoration_source']=str(src)
 row['method']='exact_checked_dependency_hardlink'
 object_rows.append(row);transfers.append({'module':old['module'],'old':old,'new':row,'same_device_and_inode':src.stat().st_dev==dst.stat().st_dev and src.stat().st_ino==dst.stat().st_ino})
sources={};specs=[('carrier_source','ExistingNeutralBandRunSupplier.lean'),('carrier_audit','ExistingNeutralBandRunSupplierAudit.lean'),
 ('consumer_source','proposed_consumer/LowerFirstExitCarryPorts.lean'),('consumer_audit','proposed_consumer/LowerFirstExitCarryPortsAudit.lean')]
for key,relative in specs:
 name=Path(relative).name;src=ADAPT/'packet'/relative;dst=SOURCE/name;binding=exact_copy(src,dst)
 sources[key]={'path':str(dst),'relative_path':name,'binding':binding,'permissions':dst.stat().st_mode&0o777,'immutable_candidate_path':relative}
targets=[]
for module,prefix,namespace in [('ExistingNeutralBandRunSupplier','carrier',''),('LowerFirstExitCarryPorts','consumer','P196.Research.LowerFirstExitCarryPorts.')]:
 st=(SOURCE/sources[prefix+'_source']['relative_path']).read_text();at=(SOURCE/sources[prefix+'_audit']['relative_path']).read_text()
 targets.append({'module':module,'source_key':prefix+'_source','audit_key':prefix+'_audit','query_namespace':namespace,
  'imports':re.findall(r'^import (.+)$',st,re.M),
  'source_queries':[namespace+x for x in re.findall(r'^#print axioms (.+)$',st,re.M)],
  'audit_queries':re.findall(r'^#print axioms (.+)$',at,re.M)})
runtime=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
for row in prior_inputs['runtime_and_standard']:
 assert pin(row['path'])=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']}
 assert Path(row['path']).stat().st_mode&0o777==row['permissions']
inputs={'schema':1,'status':'DISABLED_CARRIER_FIRST_EXIT_SIX_STAGE_PREPARATION','source_commit':COMMIT,'source_root':SOURCE_ROOT,
 'source_readback':READBACK,'source_readback_root':SOURCE_ROOT+'-readback','targets':targets,'object_count':62,'objects':object_rows,
 'sources':sources,'runtime_and_standard':prior_inputs['runtime_and_standard'],'runtime_binding_source':prior_inputs['runtime_binding_source'],
 'search_path':{'LEAN_PATH':str(OBJECTS)+':'+str(runtime/'lean4/lib/lean'),'PATH':str(runtime/'lean4/bin')+':/usr/bin:/bin','LD_LIBRARY_PATH':str(runtime/'lean4/lib/lean')},
 'whole5145_runtime_equivalence_claimed':False,'native_processes_started':0,
 'explicit_imports':{t['module']:t['imports'] for t in targets},'explicit_project_imports':{t['module']:t['imports'] for t in targets},
 'inherited_62_input_map':{'path':str(INPUT_BASE/'INPUT_BINDINGS.json'),'binding':pin(INPUT_BASE/'INPUT_BINDINGS.json')},
 'unused_head_or_return_objects_added':False}
write(ROOT/'INPUT_BINDINGS.json',inputs)
write(ROOT/'INPUT_RESTORATION.json',{'schema':1,'objects':transfers,'all62_exact_hardlinks':all(t['same_device_and_inode'] for t in transfers),
 'runtime1476_rows_unchanged':inputs['runtime_and_standard']==prior_inputs['runtime_and_standard'],'native_processes':0})
head_report=json.loads((BASE/'LEAN_VERIFICATION.json').read_text());history=copy.deepcopy(head_report['history'])
history['prior_native_attempts']+=1;history['prior_full_history_lower_bound_seconds']=head_report['full_history_cost_lower_bound_seconds']
history['prior_comparable_native_seconds']=head_report['comparable_native_history_seconds']
history['last_checked_head']={'commit':'8f21865bb81616401cb321b36a04555e6b220937','readback':'ad2bc48e700cf2ef35305ab1443359a904c11d52',
 'session':72766,'report_binding':pin(BASE/'LEAN_VERIFICATION.json'),'full_wrapper_seconds':head_report['current_full_wrapper_seconds'],
 'comparable_native_seconds':head_report['current_comparable_native_seconds'],'object':head_report['generated_objects']['LowerNineMatchedExitHeadResolved']}
history['scope']='Lower carry-ports history; next proposed sequence is exact existing carrier then first-exit consumer, six stages.'
history['original153_separate_ledger']={'ceiling_seconds':'1200','consumed_seconds':'1177.128410577997596','residual_seconds':'22.871589422002404','new_charge_seconds':'0','new_authority':False}
assert history['prior_full_history_lower_bound_seconds']=='358.00835215599588'
assert history['prior_comparable_native_seconds']=='235.68781026199588' and history['cost_reset'] is False
write(ROOT/'PRIOR_ATTEMPT_HISTORY.json',history)
claim=json.loads(CLAIM.read_text());assert claim['task']['agentNumber']==468 and claim['task']['fence']==1 and claim['task']['status']=='active'
exact_copy(CLAIM,ROOT/'ACTUAL_NATIVE_CLAIM.json')
exact_copy(REVIEW/'packet/INDEPENDENT_SOURCE_REVIEW.json',ROOT/'SOURCE_REVIEW.json')
peer=json.loads((ROOT/'SOURCE_REVIEW.json').read_text());assert peer['candidate']==COMMIT and peer['readback']==READBACK
review_binding={'schema':1,'commit':PEER_COMMIT,'root':'research/checkpoints/f86-lower-first-exit-carry-ports-root-source-review169',
 'readback_commit':PEER_READBACK,'readback_root':'research/checkpoints/f86-lower-first-exit-carry-ports-root-source-review169-readback',
 'main':pin(ROOT/'SOURCE_REVIEW.json'),'readback':pin(REVIEW/'readback/SOURCE_READBACK.json'),
 'source_approval_status':peer['status'],'control_review_pending':True,'native_authority_pending':True}
write(ROOT/'SOURCE_REVIEW_BINDING.json',review_binding)
limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':0}
template={'schema':1,'native_enabled':False,'agent':468,'fence':1,'task':claim['task'],'source_commit':COMMIT,'source_readback':READBACK,
 'approved_preparation_commit':None,'source_review_commit':PEER_COMMIT,'source_review_readback':PEER_READBACK,
 'new_processes_allowed':6,'limits':limits,'root_review_complete':False,
 'qualification':'Disabled template only. Root must supply current same-task/fence authority and publish/read back enabled controls before execution.'}
write(ROOT/'PRELAUNCH_AUTHORITY.template.json',template)
write(ROOT/'ACTIVATION_REQUIREMENTS.json',{'schema':1,'status':'DISABLED_NO_NATIVE_AUTHORITY',
 'authority_file_absent':True,'publication_file_absent':True,'consume_once_file':'ACTIVATION_CONSUMED.json',
 'root_control_review_file':'ROOT_CURRENT_CONTROL_REVIEW.json','required_control_review_status':'PASS_ROOT_CURRENT_CONTROL_REVIEW',
 'source_approval':review_binding,'claim_snapshot_file':'ACTUAL_NATIVE_CLAIM.json',
 'current_live_lease_check_owner':'Root468','claim_refresh':'Root may renew the same task/owner/fence in actual authority; historical snapshot remains exact.',
 'acyclic_binding':'Authority and Root control review approve the existing disabled preparation commit. External post-publication descriptor identifies the later enabled commit; ACTIVATION_CONSUMED records that later commit.',
 'publication_hash_fields':['runner','inputs','authority','history','source_review','source_review_binding','root_control_review'],
 'stop_first_failure':True,'planned_stages':6,'limits':limits,'native_execution':0})
write(ROOT/'PREPARATION_SCOPE.json',{'schema':1,'status':'DISABLED_REVIEW_REQUIRED','source_candidate':COMMIT,'source_readback':READBACK,
 'targets':[t['module'] for t in targets],'accepted_input_objects':62,'generated_objects_expected':2,'native_stages_proposed':6,
 'source_files':4,'standard_objects':1471,'runtime_components':5,'source_review_commit':PEER_COMMIT,'control_review':None,
 'source_only_parent_math_preserved':True,'same51_consumer_and_full_literal_audit':True,
 'long_exit_45950_source_outside_this_execution':True,'head_and_return_objects_not_added':True,
 'existing_supplier_declarations_verbatim':13,'new_foundational_mathematics_claimed':False,
 'native_processes_started':0,'accepted_parent_stages_rerun':0,'new_original_acquisitions':0,
 'prior_full_history_lower_bound_seconds':'358.00835215599588','prior_comparable_native_seconds':'235.68781026199588',
 'historical_first_wrapper_overhead':'UNKNOWN','historical_timeout_cause':'UNESTABLISHED','cost_reset':False,
 'original153_ledger_separate_unchanged':True,'P196':'UNDECIDED'})
for name in ['verify_six_stages.py','RUNNER_EXACT_DELTA.json','INPUT_BINDINGS.json','INPUT_RESTORATION.json','PRIOR_ATTEMPT_HISTORY.json',
 'ACTUAL_NATIVE_CLAIM.json','SOURCE_REVIEW.json','SOURCE_REVIEW_BINDING.json','PRELAUNCH_AUTHORITY.template.json','ACTIVATION_REQUIREMENTS.json','PREPARATION_SCOPE.json','PREPARE_NATIVE.py']:
 exact_copy(ROOT/name,PACKET/name)
for row in sources.values():exact_copy(row['path'],PACKET/'source'/row['relative_path'])
refs={'BASELINE_LOWER_RUNNER.py':BASE/'verify_three_stages.py','BASELINE_INPUT_BINDINGS.json':INPUT_BASE/'INPUT_BINDINGS.json',
 'HEAD_LEAN_VERIFICATION.json':BASE/'LEAN_VERIFICATION.json','HEAD_CHECKED_COMPONENT.json':CHECKED/'packet/CHECKED_COMPONENT.json',
 'HEAD_CHECKED_PUBLICATION.json':CHECKED/'PUBLICATION_COMPLETE.json',
 'SOURCE_REVIEW_PUBLICATION.json':REVIEW/'PUBLICATION_COMPLETE.json','SOURCE_REVIEW_READBACK_PUBLICATION.json':REVIEW/'READBACK_COMPLETE.json',
 'SOURCE_REVIEW_READBACK.json':REVIEW/'readback/SOURCE_READBACK.json','ADAPTATION_PUBLICATION.json':ADAPT/'PUBLICATION_COMPLETE.json',
 'ADAPTATION_READBACK.json':ADAPT/'readback/SOURCE_READBACK.json','EXACT_DECLARATION_EXTRACTION.json':ADAPT/'packet/EXACT_DECLARATION_EXTRACTION.json',
 'CONSUMER_IMPORT_DELTA.json':ADAPT/'packet/CONSUMER_IMPORT_DELTA.json','FOUNDATION_COMPATIBILITY.json':ADAPT/'packet/FOUNDATION_COMPATIBILITY.json'}
for name,path in refs.items():exact_copy(path,PACKET/'reference'/name)
write(PACKET/'PREPARATION_MANIFEST.json',{'schema':1,'status':'DISABLED_CURRENT_BYTES','files':[{'path':p.relative_to(PACKET).as_posix(),**pin(p)} for p in sorted(PACKET.rglob('*')) if p.is_file()],
 'actual_authority_or_publication_files_created':False,'native_execution':0})
print(json.dumps({'status':'DISABLED_PREPARATION_MATERIALIZED','objects':len(object_rows),'runtime_rows':len(inputs['runtime_and_standard']),
 'sources':len(sources),'targets':[t['module'] for t in targets],'runner':pin(ROOT/'verify_six_stages.py'),'exact_inverse_groups':len(operations),'native_processes':0}))
