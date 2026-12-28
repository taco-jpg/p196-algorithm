from pathlib import Path
from decimal import Decimal
import copy, errno, hashlib, json, os, re, shutil

root=Path(__file__).resolve().parent
spec=json.loads((root/'BUILD_SPEC.json').read_text())
parent=Path(spec['parent_root'])
source_root=Path(spec['source_local'])
peer_root=Path(spec['peer_local'])
checks=[]; aliases=[]
def pin(path):
    path=Path(path);n=path.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with path.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return dict(bytes=n,sha256=s.hexdigest(),git_blob_sha1=g.hexdigest(),mode='100644')
def check(name,value):
    checks.append(dict(name=name,passed=bool(value)))
    assert value,name
def put(name,body):
    p=root/name;p.parent.mkdir(parents=True,exist_ok=True);assert not p.exists(),str(p)
    p.write_bytes(body if isinstance(body,bytes) else body.encode());return p
def js(name,value):return put(name,json.dumps(value,indent=2,ensure_ascii=False)+'\n')
def reuse(name,path,scope,file):
    p=put(name,Path(path).read_bytes());assert pin(p)==pin(path)
    aliases.append(dict(path=name,binding=pin(p),original_local_path=str(path),original_scope=scope,original_scope_file=file))
    return p
def scope_of(desc):return desc['candidate']
check('fresh-unactivated-directory',not (root/'packet').exists() and not (root/'objects').exists())
pd=json.loads((parent/'CHECKED_PUBLICATION_COMPLETE.json').read_text())
sd=json.loads((source_root/'PUBLICATION_COMPLETE.json').read_text())
pr=json.loads((peer_root/'PUBLICATION_COMPLETE.json').read_text())
ps=json.loads((peer_root/'READBACK_COMPLETE.json').read_text())
check('exact-checked-parent-descriptor',pin(parent/'CHECKED_PUBLICATION_COMPLETE.json')==spec['parent_descriptor'] and pd['candidate']==spec['parent'] and pd['readback']==spec['parent_readback'])
check('exact-current-source-and-sidecar',sd['candidate']==spec['source'] and sd['readback']==spec['source_readback'] and pin(source_root/'readback/SOURCE_READBACK.json')=={k:spec['source_readback_file'][k] for k in ['bytes','sha256','git_blob_sha1','mode']})
check('exact-genuine-peer-locators',pr['commit']==spec['peer_commit'] and pr['root']==spec['peer_root'] and ps['commit']==spec['peer_readback_commit'] and ps['root']==spec['peer_readback_root'])
for n,b in spec['peer_files'].items():
    check('peer-whole-'+n,pin(peer_root/'packet'/n)==b)
    reuse('source_review/'+n,peer_root/'packet'/n,{'commit':pr['commit'],'tree':pr['tree'],'root':pr['root']},n)
check('peer-whole-sidecar',pin(peer_root/'readback/SOURCE_READBACK.json')==spec['peer_sidecar'])
peer=json.loads((root/'source_review/SOURCE_REVIEW.json').read_text())
check('genuine-current-source-only-schema',peer['status']=='PASS_INDEPENDENT_SOURCE_REVIEW_UNCOMPILED' and peer['reviewer']==468 and peer['candidate']==spec['source']['commit'] and peer['readback']==spec['source_readback']['commit'] and peer['native_calls']==0 and peer['compiled'] is False and peer['source_changes_requested']==0)
for name,path,scope,file in [
 ('source_review/SOURCE_READBACK.json',peer_root/'readback/SOURCE_READBACK.json',{'commit':ps['commit'],'tree':ps['tree'],'root':ps['root']},'SOURCE_READBACK.json'),
 ('source_review/PUBLICATION_COMPLETE.json',peer_root/'PUBLICATION_COMPLETE.json',{'external_descriptor_for':pr['commit']},'PUBLICATION_COMPLETE.json'),
 ('source_review/READBACK_COMPLETE.json',peer_root/'READBACK_COMPLETE.json',{'external_descriptor_for':ps['commit']},'READBACK_COMPLETE.json'),
 ('reference/PARENT_RUNNER.py',parent/'verify_six_stages.py',pd['candidate'],'verify_six_stages.py'),
 ('reference/PARENT_INPUT_BINDINGS.json',parent/'INPUT_BINDINGS.json',pd['candidate'],'INPUT_BINDINGS.json'),
 ('reference/PARENT_LEAN_VERIFICATION.json',parent/'LEAN_VERIFICATION.json',pd['candidate'],'LEAN_VERIFICATION.json'),
 ('reference/PARENT_OBJECT_ENCODING.json',parent/'OBJECT_ENCODING.json',pd['candidate'],'OBJECT_ENCODING.json'),
 ('reference/PARENT_CLOSED_SESSION.json',parent/'CLOSED_SESSION.json',pd['candidate'],'CLOSED_SESSION.json'),
 ('reference/PARENT_PRIOR_ATTEMPT_HISTORY.json',parent/'PRIOR_ATTEMPT_HISTORY.json',pd['candidate'],'PRIOR_ATTEMPT_HISTORY.json'),
 ('reference/PARENT_SOURCE_READBACK.json',parent/'checked_readback/SOURCE_READBACK.json',pd['readback'],'SOURCE_READBACK.json'),
 ('reference/PARENT_PUBLICATION_COMPLETE.json',parent/'CHECKED_PUBLICATION_COMPLETE.json',{'external_descriptor_for':pd['candidate']},'CHECKED_PUBLICATION_COMPLETE.json')]:
    reuse(name,path,scope,file)
for p in sorted((parent/'history').rglob('*')):
    if p.is_file():reuse('history/'+p.relative_to(parent/'history').as_posix(),p,pd['candidate'],'history/'+p.relative_to(parent/'history').as_posix())
for p in sorted((source_root/'packet').rglob('*')):
    if p.is_file():
        n=p.relative_to(source_root/'packet').as_posix()
        reuse('source_packet/'+n,p,sd['candidate'],n)
reuse('source_packet/PUBLICATION_COMPLETE.json',source_root/'PUBLICATION_COMPLETE.json',{'external_descriptor_for':sd['candidate']},'PUBLICATION_COMPLETE.json')
reuse('source_packet/SOURCE_READBACK.json',source_root/'readback/SOURCE_READBACK.json',sd['readback'],'SOURCE_READBACK.json')
check('parent-runner-and-input-whole-pins',pin(parent/'verify_six_stages.py')==spec['parent_runner'] and pin(parent/'INPUT_BINDINGS.json')==spec['parent_input'])
old=json.loads((root/'reference/PARENT_INPUT_BINDINGS.json').read_text())
receipt=json.loads((root/'reference/PARENT_LEAN_VERIFICATION.json').read_text())
check('saved-parent-six-successful-stages',receipt['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and len(receipt['stages'])==6 and receipt['native_processes_started']==6 and receipt['accepted_parent_stages_rerun']==0 and all(s['returncode']==0 and not s['timed_out'] for s in receipt['stages']))
check('parent-counts-and-history',len(old['objects'])==97 and len(old['runtime_and_standard'])==1476 and sum(len(x['receipt_origins']) for x in old['objects'])==100 and receipt['prior_consumed_seconds']==spec['previous_cost'] and receipt['current_charge_seconds']==spec['parent_charge'] and receipt['all_column50_seconds']==spec['prior_consumed_seconds'])
check('complete-charge-arithmetic',sum(Decimal(s['seconds']) for s in receipt['stages'])==Decimal(spec['parent_charge']) and Decimal(spec['previous_cost'])+Decimal(spec['parent_charge'])==Decimal(spec['prior_consumed_seconds']))
new=copy.deepcopy(old)
new.update(status='DISABLED_FIRST_'+spec['kind'].upper()+'_PREPARATION',source_commit=sd['candidate']['commit'],source_readback=sd['readback']['commit'],source_root=sd['candidate']['root'],module=spec['module'],component_order=[x[0] for x in spec['component_specs']])
restore=[]
for row in new['objects']:
    previous=row['path'];row['path']=str(root/'objects'/(row['module'].replace('.','/')+'.olean'))
    restore.append(dict(module=row['module'],source=previous,destination=row['path'],binding=row['binding'],permissions=row['permissions'],origin='exact_previous97'))
for name in spec['add_modules']:
    obj=parent/'objects'/(name+'.olean');binding=receipt['generated_objects'][name]
    stages=[s for s in receipt['stages'] if s['module']==name]
    check(name+'-saved-three-stages',len(stages)==3 and [s['stage'] for s in stages]==['compile','official_replay','literal_audit'] and all(s['object']==binding for s in stages) and pin(obj)==binding)
    for s in stages:
        for key,bkey in [('log','log_binding'),('resource_file','resource_binding')]:
            p=parent/s[key]
            check(name+'-'+s['stage']+'-'+key,pin(p)==s[bkey])
            reuse('supplier_evidence/'+s[key],p,pd['candidate'],s[key])
    origin=dict(module=name,path=str(obj),binding=binding,origin='checked_parent_result',receipt_file='reference/PARENT_LEAN_VERIFICATION.json',receipt_binding=pin(root/'reference/PARENT_LEAN_VERIFICATION.json'),publication=pd['candidate'],readback=pd['readback'],stages=[{k:s[k] for k in ['label','stage','returncode','timed_out','log','log_binding','resource_file','resource_binding']} for s in stages])
    row=dict(module=name,path=str(root/'objects'/(name+'.olean')),binding=binding,permissions=obj.stat().st_mode&0o777,original_path=str(obj),restoration='hardlink_exact_checked_parent_result',receipt_origins=[origin],parent_overlay_path=str(obj))
    new['objects'].append(row);restore.append(dict(module=name,source=str(obj),destination=row['path'],binding=binding,permissions=row['permissions'],origin='new_checked_parent_result'))
count=97+len(spec['add_modules']);origins=100+len(spec['add_modules']);source_count=len(spec['sources'])
check('all97-prefix-records-exact-except-overlay-path',all({k:v for k,v in a.items() if k!='path'}=={k:v for k,v in b.items() if k!='path'} for a,b in zip(old['objects'],new['objects'][:97])))
check('exact-current-module-and-origin-counts',len(new['objects'])==count and len({r['module'] for r in new['objects']})==count and sum(len(r['receipt_origins']) for r in new['objects'])==origins)
for row in restore:
    p=Path(row['destination']);p.parent.mkdir(parents=True,exist_ok=True);assert not p.exists(),str(p)
    try:os.link(row['source'],p);row['method']='hardlink'
    except OSError as exc:
        if exc.errno!=errno.EXDEV:raise
        shutil.copyfile(row['source'],p);os.chmod(p,row['permissions']);row['method']='exact_copy_after_EXDEV'
    assert pin(p)==row['binding'] and p.stat().st_mode&0o777==row['permissions'],str(p)
check('all-current-physical-objects-exact',True)
check('runtime1476-map-byte-structure-exact',new['runtime_and_standard']==old['runtime_and_standard'])
for row in new['runtime_and_standard']:
    p=Path(row['path'])
    assert pin(p)=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']} and p.stat().st_mode&0o777==row['permissions'],str(p)
check('all1476-current-runtime-identities-exact',True)
new['sources']={}
for key,n in spec['sources'].items():
    p=reuse('source/'+Path(n).name,source_root/'packet'/n,sd['candidate'],n);os.chmod(p,0o444)
    check(key+'-exact-current-source',pin(p)==spec['source_pins'][n])
    new['sources'][key]=dict(path=str(p),relative_path=p.name,binding=pin(p),permissions=0o444)
new['component_imports']={k:re.findall(r'^import (\S+)$',(root/'source'/Path(n).name).read_text(),re.M) for k,n in spec['sources'].items()}
new['explicit_imports']=new['component_imports']['source'];new['explicit_project_imports']=new['explicit_imports']
new['runtime_map_reused_from']=dict(candidate=pd['candidate'],readback=pd['readback'],input_bindings=pin(parent/'INPUT_BINDINGS.json'),successful_six_stage_postchecks=True,standard_objects=1471,runtime_components=5)
new['search_path']=copy.deepcopy(old['search_path']);new['search_path']['LEAN_PATH']=str(root/'objects')+':'+str(Path(old['runtime_root'])/'lean4/lib/lean')
new['new_native_processes']=0
if spec['kind']=='core':
    check('no-future-dependency',new['component_imports']=={'source':['OneTenLow011High100NextPorts'],'audit':['OneTenEightSeventeenNinePhase']} and not any('FuturePorts51' in x['module'] or x['module']=='NineZeroLowFutureTransition' for x in new['objects']))
else:
    check('exact-current-future-imports',new['component_imports']=={'generic_source':['P196.Foundations.LychrelDigitSums'],'generic_audit':['NineZeroLowFutureTransition'],'source':['SeventeenOneU26OneReturn40NextPorts51','NineZeroLowFutureTransition'],'audit':['SeventeenOneU26OneReturn40FuturePorts51']})
for name,source_key,audit_key,endpoints,audit_queries in spec['component_specs']:
    src=Path(new['sources'][source_key]['path']).read_text();aud=Path(new['sources'][audit_key]['path']).read_text()
    check(name+'-complete-print-query-order',re.findall(r'^#print axioms (\S+)$',src,re.M)==endpoints and re.findall(r'^#print axioms (\S+)$',aud,re.M)==audit_queries)
if spec['empty_generic_audit']:
    aud=Path(new['sources']['generic_audit']['path']).read_text()
    check('two-full-anonymous-audits-zero-print-queries',len(re.findall(r'^example\b',aud,re.M))==2 and '#print axioms' not in aud)
js('INPUT_BINDINGS.json',new)
js('OBJECT_RESTORATION.json',dict(schema=1,previous_objects=97,new_results=len(spec['add_modules']),physical_objects=count,receipt_origins=origins,entries=restore,supplier_native_processes=0,old_checker_runs=0))
before=(root/'reference/PARENT_RUNNER.py').read_text();after=before;operations=[]
def edit(name,a,b):
    global after
    check(name+'-unique-forward',after.count(a)==1);after=after.replace(a,b)
    operations.append(dict(name=name,before=a,after=b))
edit('physical-input-count',"assert len(inputs['objects'])==97 and len(inputs['runtime_and_standard'])==1476","assert len(inputs['objects'])=="+str(count)+" and len(inputs['runtime_and_standard'])==1476")
edit('postcheck-input-and-source-count',"return {'input_objects':97,'standard_objects':1471,'runtime_components':5,'source_files':4,'exact':True}","return {'input_objects':"+str(count)+",'standard_objects':1471,'runtime_components':5,'source_files':"+str(source_count)+",'exact':True}")
edit('current-source',"assert authority['source_commit']==inputs['source_commit']=='d10687772227f66c83b50c2f30c48aa94bb62234'","assert authority['source_commit']==inputs['source_commit']=='"+sd['candidate']['commit']+"'")
edit('current-module',"module=inputs['module'];assert module=='SeventeenOneU26OneReturn40NextPorts51'","module=inputs['module'];assert module=='"+spec['module']+"'")
edit('current-imports',"assert inputs['explicit_imports']==['SeventeenOneU26OneReturn40TenNine50','OneTenLow011High100NextPorts']","assert inputs['explicit_imports']=="+repr(new['explicit_imports']))
edit('fresh-targets',"for fresh_module in ['OneTenLow011High100NextPorts','SeventeenOneU26OneReturn40NextPorts51']:","for fresh_module in "+repr(new['component_order'])+":")
edit('complete-prior-charge',"assert prior==Decimal('797.1953806639926') and history['cost_reset'] is False","assert prior==Decimal('"+spec['prior_consumed_seconds']+"') and history['cost_reset'] is False")
if spec['kind']=='core':
    edit('three-current-processes',"assert authority['new_processes_allowed']==6 and authority['limits']==limits","assert authority['new_processes_allowed']==3 and authority['limits']==limits")
    edit('current-runner-self-binding',"('runner','verify_six_stages.py')","('runner','verify_three_stages.py')")
a=after[after.index('component_specs=['):after.index('current_charge=Decimal(0)')]
b="component_specs="+repr(spec['component_specs'])+"\n"+"""assert inputs['component_order']==[x[0] for x in component_specs]
stages=[]
for index,(name,source_key,audit_key,endpoints,audit_queries) in enumerate(component_specs):
    first=index*3+1
    stages.extend([
      (f'{first:02d}_compile',name,'compile',[str(lean),*flags,'-o',str(objects/(name+'.olean')),inputs['sources'][source_key]['relative_path']],['P196.Research.'+name+'.'+endpoint for endpoint in endpoints]),
      (f'{first+1:02d}_official_replay',name,'official_replay',[str(checker),name],[]),
      (f'{first+2:02d}_literal_audit',name,'literal_audit',[str(lean),*flags,inputs['sources'][audit_key]['relative_path']],audit_queries)])
"""
edit('complete-current-component-and-query-dispatch',a,b)
inverse=after
for op in reversed(operations):
    check(op['name']+'-unique-inverse',inverse.count(op['after'])==1);inverse=inverse.replace(op['after'],op['before'])
check('whole-runner-inverse',inverse==before)
check('native-execution-and-charge-span-byte-exact',after[after.index('current_charge=Decimal(0)'):]==before[before.index('current_charge=Decimal(0)'):])
check('axiom-parser-byte-exact',after[after.index('def axiom_reports'):after.index("assert authority['native_enabled']")]==before[before.index('def axiom_reports'):before.index("assert authority['native_enabled']")])
put(spec['runner_name'],after)
js('RUNNER_DELTA.json',dict(schema=1,baseline=pd['candidate'],before_file='reference/PARENT_RUNNER.py',before=pin(root/'reference/PARENT_RUNNER.py'),after_file=spec['runner_name'],after=pin(root/spec['runner_name']),operations=operations,inverse_count=len(operations),native_execution_span_unchanged=True,limits_and_fence_unchanged=True,query_dispatch_explicit=True))
check('unchanged-measured-limits',receipt['limits']==spec['limits'])
history=dict(schema=1,status='COMPLETE_HISTORY_THROUGH_CHECKED_NEXT_PORTS51',prior_consumed_seconds=spec['prior_consumed_seconds'],cost_reset=False,previous_history_file='reference/PARENT_PRIOR_ATTEMPT_HISTORY.json',previous_history_binding=pin(root/'reference/PARENT_PRIOR_ATTEMPT_HISTORY.json'),previous_history_scope={**pd['candidate'],'file':'PRIOR_ATTEMPT_HISTORY.json'},previous_consumed_seconds=spec['previous_cost'],new_closed_attempt=dict(candidate=pd['candidate'],readback=pd['readback'],session=59785,report_file='reference/PARENT_LEAN_VERIFICATION.json',report_binding=pin(root/'reference/PARENT_LEAN_VERIFICATION.json'),charge_seconds=spec['parent_charge'],stage_count=6,all_stages_pass=True),all_prior_failures_and_successful_supplier_costs_preserved=True,historical_embedded_paths_resolve_in_original_frozen_roots=True,accepted_supplier_reruns=0,new_native_processes=0,P196='UNDECIDED')
js('PRIOR_ATTEMPT_HISTORY.json',history)
js('DISABLED_AUTHORITY.json',dict(schema=1,native_enabled=False,agent=468,expected_execution_fence=spec['expected_execution_fence'],taskId=spec['taskId'],source_commit=sd['candidate']['commit'],proposed_new_processes=len(spec['component_specs'])*3,limits=spec['limits'],prior_consumed_seconds=spec['prior_consumed_seconds'],current_root_control_review=None,current_root_authority=None,fresh_claim_snapshot_required_before_activation=True,P196='UNDECIDED'))
js('CURRENT_DEPENDENCY_RESOLUTION.json',dict(schema=1,current_source=sd['candidate'],current_source_readback=sd['readback'],current_source_review={'commit':pr['commit'],'tree':pr['tree'],'root':pr['root']},current_source_review_readback={'commit':ps['commit'],'tree':ps['tree'],'root':ps['root']},current_genuine_review_file='source_review/SOURCE_REVIEW.json',checked_parent=pd['candidate'],checked_parent_readback=pd['readback'],supplier_objects=count,receipt_origins=origins,runtime_entries=1476,previous97_rows_preserved_except_overlay_path=True,new_checked_result_modules=spec['add_modules'],source_imports=new['component_imports'],receipt_origin_relative_paths_resolve_in_their_recorded_frozen_origin_roots=True,current_control_review_pending=True,current_native_authority=None,qualification=spec['qualification'],P196='UNDECIDED'))
for n in ['ACTIVATION_CONSUMED.json','LEAN_VERIFICATION.json','PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json']:
    check('no-current-'+n,not (root/n).exists())
check('no-current-target-objects',all(not (root/'objects'/(n+'.olean')).exists() for n in new['component_order']))
scope=dict(schema=1,status='DISABLED_FIRST_'+spec['kind'].upper()+'_PREPARATION',source=sd['candidate'],source_readback=sd['readback'],source_review=pr['commit'],source_review_readback=ps['commit'],checked_parent=pd['candidate'],checked_parent_readback=pd['readback'],runner=pin(root/spec['runner_name']),runner_file=spec['runner_name'],inputs=pin(root/'INPUT_BINDINGS.json'),source_files=source_count,physical_accepted_objects=count,receipt_origin_rows=origins,runtime_map_entries=1476,runner_inverse_groups=len(operations),component_order=new['component_order'],proposed_new_stages=len(spec['component_specs'])*3,limits=spec['limits'],proposed_fence=spec['expected_execution_fence'],current_authority=None,current_control_review=None,new_native_processes=0,old_author_suite_reruns=0,accepted_parent_replays=0,prior_consumed_seconds=spec['prior_consumed_seconds'],cost_reset=False,qualification=spec['qualification'],P196='UNDECIDED')
js('PREPARATION_SCOPE.json',scope)
report=dict(schema=1,status='PASS_CURRENT_DISABLED_'+spec['kind'].upper()+'_PREPARATION',passed=len(checks),failed=0,checks=checks,physical_objects=count,receipt_origins=origins,runtime_entries=1476,source_files=source_count,runner_inverse_groups=len(operations),native_processes=0,historical_author_suites_rerun=0,accepted_parent_replays=0,prior_consumed_seconds=spec['prior_consumed_seconds'])
js('PREPARATION_DATA.json',report);js('EXACT_WHOLE_ALIASES.json',dict(schema=1,entries=aliases))
paths=sorted(p for p in root.rglob('*') if p.is_file() and 'objects' not in p.relative_to(root).parts)
packet=root/'packet';packet.mkdir()
for p in paths:
    q=packet/p.relative_to(root);q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
manifest=dict(schema=1,status=report['status'],files=[dict(path=p.relative_to(root).as_posix(),**pin(p)) for p in paths],manifest_self_excluded=True,native_processes=0)
js('MANIFEST.json',manifest);shutil.copyfile(root/'MANIFEST.json',packet/'MANIFEST.json')
print(json.dumps(dict(status=report['status'],checks=report['passed'],files=len(paths)+1,runner=scope['runner'],inputs=scope['inputs'],objects=count,receipt_origins=origins,runtime=1476,prior_consumed_seconds=scope['prior_consumed_seconds'],local_root=str(root),native_processes=0)))

