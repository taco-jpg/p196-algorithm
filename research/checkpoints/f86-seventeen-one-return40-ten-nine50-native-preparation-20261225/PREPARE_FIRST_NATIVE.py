from pathlib import Path
from decimal import Decimal
import copy,errno,hashlib,json,os,re,shutil

ROOT=Path(__file__).resolve().parent
BASE=Path('/workspace/scratch/audit-five-rows49-mod-normalization-retry-native-0001')
SOURCE=Path('/workspace/scratch/audit-seventeen-one-return40-ten-nine50-0001')
REVIEW=Path('/workspace/scratch/root468-ten-nine50-independent-source-review164.json')
MODULE='SeventeenOneU26OneReturn40TenNine50'
GENERIC='ThreeTwelveTenSamePredecessorReturn'
PARENT='SeventeenOneU26OneReturn40FiveRows49'
COMMIT='e613d518c54f16246ad2d4babf8413f3ce97f08d'
READBACK='f13679a1860a7d47ba63c0c22cd67753c7632ad6'
SOURCE_ROOT='research/checkpoints/f86-seventeen-one-u26-one-return40-ten-nine50-source-20261225'
PRIOR='686.7597504779926'
records=[]
def ck(name,value,detail=None):
    records.append(dict(name=name,passed=bool(value),detail=detail));assert value,name
def fp(b):
    if isinstance(b,str):b=b.encode()
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def pin(p):
    p=Path(p);n=p.stat().st_size;h=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):h.update(b);g.update(b)
    return dict(bytes=n,sha256=h.hexdigest(),git_blob_sha1=g.hexdigest(),mode='100644')
def load(p):return json.loads(Path(p).read_text())
def put(name,body):
    p=ROOT/name;p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():assert p.read_text()==body,name
    else:p.write_text(body)
def js(name,value):put(name,json.dumps(value,indent=2)+'\n')
def copy_text(src,name):
    src=Path(src);body=src.read_text();put(name,body)
    return dict(path=name,original_path=str(src),binding=fp(body))

ROOT.mkdir(parents=True,exist_ok=True)
base=load(BASE/'INPUT_BINDINGS.json');run=load(BASE/'LEAN_VERIFICATION.json');closed=load(BASE/'CHECKED_PUBLICATION_COMPLETE.json')
ck('exact_checked_parent',closed['candidate']['commit']=='d836e22dede62b96bebd0f9772ce95de2d343a08' and closed['readback']['commit']=='02e0d03e696b17b67ea7231964e112bdb2302dc4')
ck('closed_parent_three_stages',run['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and run['native_processes_started']==3 and len(run['stages'])==3)
ck('prior_cost_no_reset',run['all_column50_seconds']==PRIOR and Decimal(run['prior_consumed_seconds'])+Decimal(run['current_charge_seconds'])==Decimal(PRIOR))
ck('parent_input_map_current',pin(BASE/'INPUT_BINDINGS.json')==run['input_bindings'] and len(base['objects'])==94)
objpin={k:closed['object'][k] for k in ['bytes','sha256','git_blob_sha1','mode']}
for s in run['stages']:
    ck('saved_current_parent_stage:'+s['stage'],s['returncode']==0 and s['timed_out'] is False and s['object']==objpin and pin(BASE/s['log'])==s['log_binding'] and pin(BASE/s['resource_file'])==s['resource_binding'] and s['input_postcheck']==run['input_precheck'])
    copy_text(BASE/s['log'],'supplier/parent_stages/'+s['log']);copy_text(BASE/s['resource_file'],'supplier/parent_stages/'+s['resource_file'])
sdone=load(SOURCE/'PUBLICATION_COMPLETE.json')
ck('frozen_source_candidate',sdone['candidate']['commit']==COMMIT and sdone['readback']['commit']==READBACK)
expected={
 'generic_source':('generic/'+GENERIC+'.lean',11974,'3e1296c6f4a76a811a58ff44c0d449c8ca4a3ec5a98bedd5bb56084102801085'),
 'generic_audit':('generic/'+GENERIC+'Audit.lean',1877,'b6cb3061923cb3fa284c75a5559f243149a88a1663056672431cfa9c10ed62d9'),
 'source':(MODULE+'.lean',22567,'69d1738c3932c9ebcdb98b4172fa1cd90c095377e625e35661de779803479a45'),
 'audit':(MODULE+'Audit.lean',20791,'19da9f63918ff6c4a1bbc5cc5d76b0ce88b5c852b41b2daa51779686080309fd')}
sources={}
for role,(rel,n,sha) in expected.items():
    src=SOURCE/'packet'/rel;got=pin(src);ck('exact_source:'+role,got['bytes']==n and got['sha256']==sha)
    dst=ROOT/'source'/src.name;dst.parent.mkdir(parents=True,exist_ok=True)
    if dst.exists():ck('existing_source:'+role,pin(dst)==got)
    else:shutil.copyfile(src,dst);dst.chmod(0o444)
    sources[role]=dict(path=str(dst),relative_path=dst.name,binding=got,permissions=dst.stat().st_mode&0o777)
for src in sorted((SOURCE/'packet').rglob('*')):
    if src.is_file():copy_text(src,'source_candidate/'+str(src.relative_to(SOURCE/'packet')))
copy_text(SOURCE/'PUBLICATION_COMPLETE.json','source_candidate/PUBLICATION_COMPLETE.json')
copy_text(SOURCE/'readback/SOURCE_READBACK.json','source_candidate/SOURCE_READBACK.json')
copy_text(REVIEW,'ROOT_SOURCE_REVIEW.json')
source_review=load(REVIEW);ck('exact_existing_root_source_review',source_review['status']=='PASS_ROOT_INDEPENDENT_SOURCE_REVIEW_NATIVE_UNRUN' and source_review['source_commit']==COMMIT and source_review['readback']==READBACK)
before_parent=(SOURCE/'packet/parent'/f'{PARENT}.lean').read_text();current_parent=(BASE/'source'/f'{PARENT}.lean').read_text()
marker='theorem same_u26_one_return40_five_rows49'
ck('entire_public_parent_declaration_exact',before_parent.count(marker)==1 and current_parent.count(marker)==1 and before_parent[before_parent.index(marker):]==current_parent[current_parent.index(marker):])
ck('parent_literal_audit_exact',(SOURCE/'packet/parent'/f'{PARENT}Audit.lean').read_bytes()==(BASE/'source'/f'{PARENT}Audit.lean').read_bytes())
incoming=copy.deepcopy(base['objects']);parent_obj=BASE/'objects'/f'{PARENT}.olean'
incoming.append(dict(module=PARENT,path=str(parent_obj),binding=objpin,permissions=parent_obj.stat().st_mode&0o777,original_path=str(parent_obj),restoration='checked_parent_result',receipt_origins=[dict(module=PARENT,path=str(parent_obj),binding=objpin,origin='checked_corrected_five_rows49_result',receipt='supplier/PARENT_LEAN_VERIFICATION.json')]))
objects=[];restorations=[]
for x in incoming:
    src=Path(x['path']);before=pin(src);dst=ROOT/'objects'/(x['module'].replace('.','/')+'.olean');dst.parent.mkdir(parents=True,exist_ok=True)
    if dst.exists():method='retained_exact_owned_restoration'
    else:
        try:os.link(src,dst);method='hardlink_exact_parent_overlay'
        except OSError as e:
            if e.errno!=errno.EXDEV:raise
            shutil.copy2(src,dst);method='EXDEV_exact_copy'
    same=src.stat().st_dev==dst.stat().st_dev and src.stat().st_ino==dst.stat().st_ino
    after=before if same else pin(dst)
    ck('physical_object:'+x['module'],before==x['binding'] and after==x['binding'] and dst.stat().st_mode&0o777==x['permissions'])
    y=copy.deepcopy(x);y.update(path=str(dst),parent_overlay_path=str(src),restoration=method);objects.append(y)
    restorations.append(dict(module=x['module'],source=str(src),destination=str(dst),binding=x['binding'],method=method,same_inode=same))
ck('95_unique_objects_98_receipt_origins',len(objects)==95 and len({x['module'] for x in objects})==95 and sum(len(x['receipt_origins']) for x in objects)==98)
ck('94_old_rows_retained',all(objects[i]['binding']==x['binding'] and objects[i]['receipt_origins']==x['receipt_origins'] for i,x in enumerate(base['objects'])))
for name in [GENERIC,MODULE]:ck('new_object_absent:'+name,not (ROOT/'objects'/f'{name}.olean').exists())
imports={role:re.findall(r'(?m)^import (.+)$',(ROOT/'source'/sources[role]['relative_path']).read_text()) for role in sources}
ck('exact_four_import_lists',imports=={'generic_source':['P196.Foundations.LychrelDigitSums'],'generic_audit':[GENERIC],'source':[PARENT,GENERIC],'audit':[MODULE]})
search=dict(base['search_path']);search['LEAN_PATH']=str(ROOT/'objects')+':'+str(Path(base['runtime_root'])/'lean4/lib/lean')
inputs=dict(schema=1,status='DISABLED_TWO_NEW_COMPONENTS_PENDING_ROOT_CONTROL_REVIEW',source_commit=COMMIT,source_readback=READBACK,source_root=SOURCE_ROOT,module=MODULE,component_order=[GENERIC,MODULE],runtime_root=base['runtime_root'],sources=sources,objects=objects,runtime_and_standard=base['runtime_and_standard'],runtime_map_reused_from=dict(candidate=closed['candidate'],readback=closed['readback'],input_bindings=pin(BASE/'INPUT_BINDINGS.json'),successful_three_stage_postchecks=True,standard_objects=1471,runtime_components=5),explicit_imports=imports['source'],explicit_project_imports=imports['source'],component_imports=imports,transitive_foundation='P196.Foundations.LychrelDigitSums',search_path=search,other_environment=base['other_environment'],new_native_processes=0,accepted_supplier_reruns=0,global_pool_change=False,P196='UNDECIDED')
js('INPUT_BINDINGS.json',inputs)
ck('exact_runtime_map_reused',inputs['runtime_and_standard']==base['runtime_and_standard'] and len(inputs['runtime_and_standard'])==1476)
old=(BASE/'verify_three_stages_fence4.py').read_text();new=old;groups=[]
old_stages="""names=['same_one_ten_predecessor_high111_impossible','same_u26_one_return40_five_rows49']
source_names=['P196.Research.SeventeenOneU26OneReturn40FiveRows49.'+x for x in names]
audit_names=['literal_'+x for x in names]
stages=[
 ('01_compile',module,'compile',[str(lean),*flags,'-o',str(objects/(module+'.olean')),inputs['sources']['source']['relative_path']],source_names),
 ('02_official_replay',module,'official_replay',[str(checker),module],[]),
 ('03_literal_audit',module,'literal_audit',[str(lean),*flags,inputs['sources']['audit']['relative_path']],audit_names)]"""
new_stages="""component_specs=[
 ('ThreeTwelveTenSamePredecessorReturn','generic_source','generic_audit','same_three_twelve_low011_high000_return'),
 ('SeventeenOneU26OneReturn40TenNine50','source','audit','same_u26_one_return40_ten_nine50')]
assert inputs['component_order']==[x[0] for x in component_specs]
stages=[]
for index,(name,source_key,audit_key,endpoint) in enumerate(component_specs):
    first=index*3+1
    stages.extend([
      (f'{first:02d}_compile',name,'compile',[str(lean),*flags,'-o',str(objects/(name+'.olean')),inputs['sources'][source_key]['relative_path']],['P196.Research.'+name+'.'+endpoint]),
      (f'{first+1:02d}_official_replay',name,'official_replay',[str(checker),name],[]),
      (f'{first+2:02d}_literal_audit',name,'literal_audit',[str(lean),*flags,inputs['sources'][audit_key]['relative_path']],['literal_'+endpoint])])"""
changes=[
 ('object_count',"assert len(inputs['objects'])==94 and","assert len(inputs['objects'])==95 and"),
 ('reported_object_count',"return {'input_objects':94,","return {'input_objects':95,"),
 ('four_source_files',"'source_files':2,'exact':True","'source_files':4,'exact':True"),
 ('current_source_commit',"==inputs['source_commit']=='d7b77f8d0a84453aafc9350f3d8caec39c1e9f1a'","==inputs['source_commit']=='"+COMMIT+"'"),
 ('six_new_processes',"authority['new_processes_allowed']==3","authority['new_processes_allowed']==6"),
 ('self_binding_filename',"('runner','verify_three_stages_fence4.py')","('runner','verify_six_stages.py')"),
 ('actual_module',"module=inputs['module'];assert module=='"+PARENT+"'","module=inputs['module'];assert module=='"+MODULE+"'"),
 ('exact_actual_imports',"assert inputs['explicit_imports']==['SeventeenOneU26OneReturn40SixHigh100Exclusion']","assert inputs['explicit_imports']==['"+PARENT+"','"+GENERIC+"']"),
 ('two_fresh_objects',"assert not (objects/(module+'.olean')).exists()","for fresh_module in ['"+GENERIC+"','"+MODULE+"']:\n    assert not (objects/(fresh_module+'.olean')).exists()"),
 ('preserved_current_cost',"assert prior==Decimal('626.9355831249926')","assert prior==Decimal('"+PRIOR+"')"),
 ('two_sequential_three_stage_components',old_stages,new_stages)]
for name,before,after in changes:
    ck('unique_runner_edit:'+name,new.count(before)==1);new=new.replace(before,after);groups.append(dict(name=name,before=before,after=after,occurrences=1))
inverse=new
for g in reversed(groups):
    ck('unique_runner_inverse:'+g['name'],inverse.count(g['after'])==1);inverse=inverse.replace(g['after'],g['before'])
ck('full_runner_inverse',inverse==old)
put('verify_six_stages.py',new);copy_text(BASE/'verify_three_stages_fence4.py','reference/CHECKED_FIVE_ROWS49_RUNNER.py')
js('RUNNER_DELTA.json',dict(schema=1,baseline_checked=closed['candidate'],baseline_runner=fp(old),current_runner=fp(new),groups=groups,complete_inverse=True,resources_unchanged=True,execution_fence=4,component_order=[GENERIC,MODULE],planned_new_processes=6,accepted_supplier_reruns=0))
copy_text(BASE/'INPUT_BINDINGS.json','reference/PARENT_INPUT_BINDINGS.json')
copy_text(BASE/'LEAN_VERIFICATION.json','supplier/PARENT_LEAN_VERIFICATION.json')
copy_text(BASE/'CHECKED_PUBLICATION_COMPLETE.json','supplier/PARENT_CHECKED_PUBLICATION_COMPLETE.json')
copy_text(BASE/'checked_readback/SOURCE_READBACK.json','supplier/PARENT_CHECKED_READBACK.json')
copy_text(BASE/'checked_packet/CURRENT_CHECKED_SCOPE.json','supplier/PARENT_CURRENT_CHECKED_SCOPE.json')
copy_text(BASE/'source'/f'{PARENT}.lean','supplier/'+PARENT+'.lean')
copy_text(BASE/'source'/f'{PARENT}Audit.lean','supplier/'+PARENT+'Audit.lean')
copy_text(BASE/'source_candidate/SOURCE_DELTA.json','supplier/PARENT_SOURCE_CORRECTION.json')
old_history=copy_text(BASE/'PRIOR_ATTEMPT_HISTORY.json','history/PARENT_PRIOR_ATTEMPT_HISTORY.json')
js('PRIOR_ATTEMPT_HISTORY.json',dict(schema=1,prior_consumed_seconds=PRIOR,cost_reset=False,prior_history=old_history,successful_parent=closed,successful_parent_charge_seconds=run['current_charge_seconds'],prior_before_parent_retry=run['prior_consumed_seconds'],all_previous_failed_attempts_retained=True,new_native_processes=0))
task=load(BASE/'PRELAUNCH_AUTHORITY.json')['task'];ck('actual_fence4_preparation_snapshot',task['agentNumber']==468 and task['fence']==4 and task['status']=='active' and task['owner']=='bowen')
js('ACTUAL_NATIVE_CLAIM.json',task)
limits=dict(memory_bytes=8589934592,cpu_seconds=60,wall_seconds=60,stack_bytes=67108864,log_bytes=67108864,cpus=1,cpu=3)
js('DISABLED_AUTHORITY.json',dict(schema=1,status='DISABLED_PROPOSAL_NOT_EXECUTION_AUTHORITY',native_enabled=False,agent=468,fence=4,task=task,source_commit=COMMIT,source_readback=READBACK,root_review_complete=False,new_processes_allowed=6,component_order=[GENERIC,MODULE],limits=limits,prior_consumed_seconds=PRIOR,approved_attempts=0,accepted_supplier_reruns=0,P196='UNDECIDED'))
js('CURRENT_DEPENDENCY_RESOLUTION.json',dict(schema=1,status='CHECKED_CORRECTED_PARENT_EXACT_CURRENT_SOURCES_UNCOMPILED',source=sdone['candidate'],source_readback=sdone['readback'],root_source_review=pin(REVIEW),checked_parent=closed['candidate'],checked_parent_readback=closed['readback'],checked_parent_object=objpin,unique_objects=95,receipt_origins=98,old94_receipt_rows_retained=True,parent_public_declaration_exact=True,parent_literal_audit_exact=True,frozen_parent_source='The e613 packet retains its original d00 source snapshot. The actual import restores corrected d7 source object whose complete public declaration and literal audit are byte-identical; only the already reviewed two private/generic tactic sites differ.',frozen_root_source_review='The earlier Root source review records the parent as then uncompiled. The exact d836/02e0 closed sequence now supplies it; both new e613 modules are still uncompiled.',inherited_qualifications=['ThreeTwelveFutureFrame saved three-stage success and DATA-only postprocess completion remain unchanged.','Duplicate receipt origins and one-LF/source-materialization qualifications remain in inherited maps.','Earlier authority and failed-cost records remain historical; a new exact Root grant and complete acyclic prelaunch are required.'],native_processes=0,canonical_pool_admission=False,P196='UNDECIDED'))
js('INPUT_RESTORATION_PLAN.json',dict(schema=1,status='PASS_DATA_ONLY_EXACT_RESTORATION',unique_modules=95,receipt_origins=98,objects=restorations,native_processes=0,accepted_supplier_stages_rerun=0))
js('PREPARATION_SCOPE.json',dict(schema=1,status='COMPLETE_DISABLED_TWO_COMPONENT_PREPARATION',source_commit=COMMIT,source_readback=READBACK,source_root=SOURCE_ROOT,component_order=[GENERIC,MODULE],source_files={k:x['binding'] for k,x in sources.items()},runner=fp(new),runner_inverse_groups=len(groups),objects=95,receipt_origins=98,standard_objects=1471,runtime_components=5,limits=limits,prior_consumed_seconds=PRIOR,new_processes_proposed=6,root_source_review=pin(REVIEW),current_control_review=None,execution_authority=None,prelaunch_publication=None,native_processes=0,no_source_edits=True,canonical_pool_admission=False,P196='UNDECIDED'))
for role,name in [('generic_source','same_three_twelve_low011_high000_return'),('generic_audit','literal_same_three_twelve_low011_high000_return'),('source','same_u26_one_return40_ten_nine50'),('audit','literal_same_u26_one_return40_ten_nine50')]:
    ck('single_exact_query:'+role,re.findall(r'(?m)^#print axioms (.+)$',(ROOT/'source'/sources[role]['relative_path']).read_text())==[name])
ck('no_activation_or_result',all(not (ROOT/n).exists() for n in ['PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json','ACTIVATION_CONSUMED.json','LEAN_VERIFICATION.json']))
js('PREPARATION_DATA_REPORT.json',dict(schema=1,status='PASS_BOUNDED_CURRENT_PREPARATION_DATA',total=len(records),passed=len(records),failed=0,records=records,historical_suites_rerun=False,native_processes=0))
rows=[dict(path=str(p.relative_to(ROOT)),**pin(p)) for p in sorted(ROOT.rglob('*')) if p.is_file() and 'objects' not in p.relative_to(ROOT).parts and p.name not in ['PREPARATION_PACKET_MANIFEST.json','PUBLICATION_EXPORT.json']]
js('PREPARATION_PACKET_MANIFEST.json',dict(schema=1,rows=rows,object_binaries_bound_in_inputs=True))
print(json.dumps(dict(status='PASS_DISABLED',records=len(records),objects=95,receipt_origins=98,runner=fp(new),inputs=pin(ROOT/'INPUT_BINDINGS.json'),files_without_manifest=len(rows),native_processes=0,prior=PRIOR)))
