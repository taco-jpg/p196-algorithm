"""Construct text-only remaining17 R3. No generated control or native execution."""
from pathlib import Path
import ast
import copy
import difflib
import hashlib
import json
import re
import shutil
from build_controls import build as build_controls

HERE=Path(__file__).resolve().parent
CACHE=HERE.parent
DIAG=CACHE/'frozen17_repair_diagnostic'
BASE=CACHE/'frozen18_r2_controller/READY_PACKET.json'
BASE_CANDIDATE='379327613bf0bbda4755a0a59c64dfb415cddb8d'
PRIMARY='e9c3d7d9fa189165a308da7ac338a78fbd10252c'
OWNER='7909d478aad02b15f79b18e3882adbdd68020ffc'
ARCHIVE='9935280138333b117c6479e099c149cf07e838ae'
INCOMING='P196.Direct196Nongrowth.ElevenSixFourteenIncomingEleventh'
H='history/original-379327'
F='history/original-e9c3'
R='repairs/remaining17-r3'
checks=[]

def pin(raw):
    b=raw.encode() if isinstance(raw,str) else raw
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
      'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def simple(raw):return {k:v for k,v in pin(raw).items() if k!='git_blob'}
def dump(o):return json.dumps(o,indent=2,ensure_ascii=False)+'\n'
def check(name,condition,detail=None):
    if not condition:raise AssertionError(name)
    row={'name':name,'status':'PASS'}
    if detail is not None:row['detail']=detail
    checks.append(row)
def read(path):return path.read_text()
def tree_hash(raws):
    node={}
    for path,raw in raws.items():
        cur=node;parts=path.split('/')
        for p in parts[:-1]:cur=cur.setdefault(p,{})
        cur[parts[-1]]=pin(raw)['git_blob']
    trees={}
    def walk(cur,prefix):
        body=b''
        for key in sorted(cur,key=lambda n:n.encode()+(b'/' if isinstance(cur[n],dict) else b'')):
            isdir=isinstance(cur[key],dict)
            h=walk(cur[key],prefix+key+'/') if isdir else cur[key]
            body+=(b'40000' if isdir else b'100644')+b' '+key.encode()+b'\0'+bytes.fromhex(h)
        h=hashlib.sha1(b'tree '+str(len(body)).encode()+b'\0'+body).hexdigest()
        trees[prefix.rstrip('/')]=h;return h
    return walk(node,''),trees
def function_spans(text):
    lines=text.splitlines(True)
    return {n.name:''.join(lines[n.lineno-1:n.end_lineno]) for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
def old_headers(text):
    result={}
    for m in re.finditer(r'^(?:private )?theorem (\w+)',text,re.M):
        body=re.search(r':=\s*by\b',text[m.start():])
        assert body is not None,m.group(1)
        at=m.start()+body.start();result[m.group(1)]=text[m.start():at]
    return result

base_raw=read(BASE)
check('Complete original R2 packet exact',pin(base_raw)['bytes']==24763359 and pin(base_raw)['sha256']=='49e3ad1ca33cb310ff346c0681b7ace47016e8da5b73e2581f1699944abffac6')
base=json.loads(base_raw);old=base['files'];files=dict(old)
check('Original 530 payload files',len(old)==530==base['payload_file_count'])
for path,raw in old.items():check('Original raw identity '+path,pin(raw)==base['payload_file_pins'][path])
base_tree,_=tree_hash(old)
check('Original full530 subtree',base_tree==base['payload_subtree']=='1720dffeac30ec830c7ba8fe837c6b48e28a2da6')
check('Fresh original branch head',json.loads(read(HERE/'FINAL_SOURCE_BINDINGS.json'))['branch_response']['object']['sha']==PRIMARY)
check('Original head run completed',[(x['id'],x['status']) for x in json.loads(read(HERE/'FINAL_SOURCE_BINDINGS.json'))['run_response']['workflow_runs']]==[(51872870420,'completed')])
def put(path,raw):
    if path in old and raw!=old[path]:files[H+'/'+path]=old[path]
    files[path]=raw
def put_json(path,o):put(path,dump(o))

plan=json.loads(read(HERE/'BASELINE_RESTORATION_PLAN.json'))
bindings_doc=json.loads(read(HERE/'FINAL_SOURCE_BINDINGS.json'))
bindings={x['module']:x for x in bindings_doc['source_bindings']}
old_spec=json.loads(old['input.json']);spec=copy.deepcopy(old_spec)
old_rows=old_spec['modules'];rows=copy.deepcopy(old_rows[1:])
check('Only accepted original index0 removed from new order',old_rows[0]['module']==INCOMING and [x['module'] for x in rows]==plan['remaining_module_order'])
check('Remaining original counts17/full23',[len(x['endpoints']) for x in rows]==[2,1,2,1,3,1,2,1,1,1,1,1,1,1,1,2,1])
progress_raw=read(DIAG/'RUN_PROGRESS.json');progress=json.loads(progress_raw)
check('All17 local diagnostics complete',progress['status']=='PASS_ALL17_LOCAL_DIAGNOSTICS_CANONICAL_RETRY_PENDING' and progress['accepted_imports']==36 and progress['new_targets']==17 and progress['full_types']==23)
check('Old native still zero',progress['old_compilations']==progress['old_replays']==0 and progress['runtime_full_manifest_verified'] is False)

review_sources={
 0:'future_eighth_r1_review/support_source_repair_review.json',
 1:'direct_downstream_three_review/direct_source_repair_review.json',
 2:'direct_downstream_three_review/direct_source_repair_review.json',
 4:'direct_downstream_three_review/direct_source_repair_review.json',
 5:'q_sixteen_tail_attachment_r3_review/support_source_repair_review.json',
 7:'verification_route/downstream_four_repairs_review/QSixteenFiveContinuationR1/verification_source_repair_review.json',
 8:'verification_route/downstream_four_repairs_review/QSixteenFiveTwoExclusionR2/verification_source_repair_review.json',
 9:'verification_route/downstream_four_repairs_review/QSixteenFiveFourTwelveR2/verification_source_repair_review.json',
 10:'verification_route/downstream_four_repairs_review/IncomingFiveFourThirteenR2/verification_source_repair_review.json',
 11:'verification_route/downstream_next_three_repairs_review/ElevenSixFourteenQSixteenFiveFourNineThirteenR2/verification_source_repair_review.json',
 12:'verification_route/downstream_next_three_repairs_review/ElevenSixFourteenQSixteenFiveWidthR1/verification_source_repair_review.json',
 13:'verification_route/downstream_next_three_repairs_review/ElevenSixFourteenIncomingFiveFourNineThirteenR1/verification_source_repair_review.json',
 14:'frozen17_repairs_14_15_review/support_source_repair_review.json',
 15:'frozen17_repairs_14_15_review/support_source_repair_review.json',
 16:'width31_r4_review/support_source_repair_review.json'}
expected_reviews={
 0:'aedfd226c587351c6f2f83d691ca53cf350ed679',1:'e9c9b9c7ce8fad6af8be05e93520389dfc929582',2:'e9c9b9c7ce8fad6af8be05e93520389dfc929582',4:'e9c9b9c7ce8fad6af8be05e93520389dfc929582',
 5:'c2d00ea2c8e232dd58a3092054c73a92748a91b2',7:'15a8d1cb1305a92c96437bf427f29176e029abda',8:'b34c5584aabe8bcac7a2431254942f24b25c91b3',9:'22f625dae4d2897b192611a7c0c4c427e38a69ba',10:'f059c360ea5233e7a989f0d368d077339009d1ae',11:'5bf08a3b61596fb431da83cb038eaeb24471d707',12:'0fa5b7766b56f06a0d76f15f09ef1161ee985be5',13:'2216162697369bd37664f8a41d76d007e999f77d',14:'2bff54f2499e3c83b42696c0667bc3738f7f8741',15:'2bff54f2499e3c83b42696c0667bc3738f7f8741',16:'3f952cb73e01cd72b1ffc30ec32ce36d5e53db2f'}
manifest=json.loads(old['batch-inventory/MODULE_MANIFEST.json'])
old_manifest=copy.deepcopy(manifest)
manifest['modules']=copy.deepcopy(manifest['modules'][1:])
source_revisions=[];new_review_descriptors=[]
for i,(row,prior,mr) in enumerate(zip(rows,old_rows[1:],manifest['modules'])):
    module=row['module'];short=module.rsplit('.',1)[1]
    source=read(DIAG/'work/P196/Direct196Nongrowth'/(short+'.lean'))
    audit=old[row['audit_path']]
    rec=progress['module_records'][module]
    check(f'Final source matches local pass {i}',pin(source)['sha256']==rec['source_sha256'])
    check(f'Original audit matches local pass {i}',pin(audit)['sha256']==rec['audit_sha256'])
    check(f'All three successful records {i}',[x['stage'] for x in rec['records']]==['compile','replay','audit'] and all(x['exit_code']==0 for x in rec['records']))
    check(f'Local diagnostic object same across stages {i}',len({x['object_sha256'] for x in rec['records']})==1)
    check(f'Original declared imports {i}',re.findall(r'^import ([\w.]+)',source,re.M)==row['imports'])
    original=old[row['source']['path']]
    sh=old_headers(source)
    for name,header in old_headers(original).items():check(f'Unchanged original header {i}/{name}',sh.get(name)==header)
    rendered=row['audit_header']+'\n'.join(row['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in row['endpoints'])
    canonical=row['audit_header']+'\n\n'.join(x.rstrip('\n') for x in row['type_examples'])+'\n\n'+'\n'.join('#print axioms '+n for n in row['endpoints'])+'\n'
    check(f'Full native audit renderer {i}',rendered==audit)
    check(f'Full canonical audit renderer {i}',canonical==audit)
    mr['original_batch_index']=i+1;mr['index']=i
    # Original numbered paths are deliberately retained; only active order is renumbered.
    mr['historical_numbered_paths_retained']=True
    if module not in bindings:
        check(f'Unchanged final target source {i}',source==original and i in [3,6])
        continue
    bound=bindings[module]
    check(f'Immutable final source readback {i}',bound['full_raw_read_verified'] and all(bound[k]==pin(source)[k] for k in ['bytes','sha256','git_blob']))
    review=read(CACHE/review_sources[i]);review_obj=json.loads(review)
    check(f'Exact independent current repair review {i}',pin(review)['git_blob']==expected_reviews[i])
    check(f'Review names exact source and audit {i}',pin(source)['sha256'] in review and pin(audit)['sha256'] in review and module in review)
    check(f'Current independent verdict is PASS {i}',str(review_obj.get('status',review_obj.get('verdict',''))).startswith('PASS'))
    local_m='modules/'+f'{i+1:02d}-'+short
    inventory_m='batch-inventory/'+local_m
    review_rel=local_m+'/reviews/99-remaining17-r3-independent-repair-review.json'
    desc={'path':'batch-inventory/'+review_rel,**pin(review),'verbatim':True,
      'remote_git_blob':pin(review)['git_blob'],'remote_url':'https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/'+pin(review)['git_blob'],
      'reviewer':review_obj.get('reviewer'),'review_scope':'Exact final statement-preserving source repair; canonical execution remains separate.',
      'checks':review_obj.get('static_check_count',review_obj.get('check_count')),
      'mathematical_findings':review_obj.get('mathematical_finding_count',review_obj.get('manual_finding_count'))}
    put(desc['path'],review)
    row['source']={**row['source'],'original_commit':bound['owner'],'original_path':bound['path'],**pin(source)}
    sr=row['source_review']
    sr['prior_current_source']={'source':prior['source'],'source_review':H+'/source-review.json','source_body':H+'/'+prior['source']['path']}
    sr.update(source_commit=bound['owner'],source=pin(source),current_revision_review=desc,
      native_status='OWNER_LOCAL_FULL_TYPE_DIAGNOSTIC_PASS_CANONICAL_CURRENT_GATE_UNEXECUTED',
      performance_status='OWNER_LOCAL_PASS_PARTIAL_RUNTIME_MANIFEST_CANONICAL_UNVERIFIED',
      revision_scope='Original public and private theorem statements and complete audit preserved; reviewed proof-script repair only.')
    sr['independent_reviews'].append(desc)
    put(row['source']['path'],source)
    put(inventory_m+'/sources/'+short+'.lean.txt',source)
    old_meta_raw=old[inventory_m+'/ENDPOINTS.json'];old_meta=json.loads(old_meta_raw)
    current_meta=copy.deepcopy(old_meta)
    current_meta.update({k:copy.deepcopy(row[k]) for k in ['module','imports','endpoints','type_examples','audit_header','audit_layout']})
    current_meta.update(source=pin(source),audit=pin(audit),status='REVIEWED_REPAIR_LOCAL_PASS_CANONICAL_UNEXECUTED',
      source_owner=bound['owner'],source_original_path=bound['path'],
      original_owner_metadata={'path':H+'/'+inventory_m+'/ENDPOINTS.json',**pin(old_meta_raw)},
      metadata_method='Preserve all exact original full types; add independently bound final source and unchanged audit pins.')
    for key in ['module','imports','endpoints','type_examples','audit_header','audit_layout']:
        check(f'Current type metadata identical {i}/{key}',current_meta[key]==prior[key] and (key not in old_meta or current_meta[key]==old_meta[key]))
    put_json(inventory_m+'/ENDPOINTS.json',current_meta)
    mr.update(source_owner=bound['owner'],source_directory=bound['path'].rsplit('/',1)[0],source_original_path=bound['path'],
      metadata_original_path=None,metadata_current_payload_path=inventory_m+'/ENDPOINTS.json',
      metadata_method='Current-payload exact-type metadata; original owner metadata retained verbatim in history.',
      locator_evidence='Complete immutable source readback and exact current independent repair review; unchanged audit retains its original owner.',
      source_status='REVIEWED_FINAL_REPAIR_LOCAL_PASS_CANONICAL_UNEXECUTED')
    mr['files']['source'].update(pin(source));mr['files']['metadata'].update(pin(files[inventory_m+'/ENDPOINTS.json']))
    mr['independent_source_reviews'].append({**desc,'path':review_rel})
    new_review_descriptors.append({'module':module,**desc})
    revision={'new_index':i,'original_index':i+1,'module':module,'owner':bound['owner'],'owner_path':bound['path'],
      'original_source':prior['source'],'source':pin(source),'audit':pin(audit),'review':desc,
      'source_diff':R+'/'+short+'/SOURCE.diff','original_full_type_fields_preserved':True}
    put(revision['source_diff'],''.join(difflib.unified_diff(original.splitlines(True),source.splitlines(True),fromfile='original/'+short,tofile='final/'+short)))
    source_revisions.append(revision)
    put(R+'/'+short+'/LOCAL_DIAGNOSTIC_RECORD.json',dump(rec))
    for stage in rec['records']:
        log_path=Path(stage['log_path']) if 'log_path' in stage else CACHE/'future_eighth_repair'/('r1-'+stage['stage']+'.log')
        check(f'Only reused Eighth lacks explicit log path {i}/{stage["stage"]}','log_path' in stage or i==0)
        log=read(log_path)
        check(f'Original local diagnostic log exact {i}/{stage["stage"]}',pin(log)['sha256']==stage['log_sha256'] and pin(log)['bytes']==stage['log_bytes'])
        put(R+'/'+short+'/'+stage['stage']+'.log',log)

check('Exactly15 final repaired sources bound',len(source_revisions)==15)
for i,(row,prior) in enumerate(zip(rows,old_rows[1:])):
    for key in ['module','imports','endpoints','type_examples','audit_header','audit_layout','audit','audit_path','mathematical_group']:
        check(f'Unchanged final interface {i}/{key}',row[key]==prior[key])
    check(f'All original audits remain verbatim {i}',files[row['audit_path']]==old[prior['audit_path']])

ledger_raw=read(HERE/'recovery/ORIGINAL_R2_LEDGER.json');ledger=json.loads(ledger_raw)
failed_raw=read(HERE/'recovery/FAILED_TARGET_FULL11.json');failed=json.loads(failed_raw)
check('Exact accepted prefix and failed-batch ledger',pin(ledger_raw)['bytes']==127731 and pin(ledger_raw)['sha256']=='5f320d7cc685767665a41f4f72020701537e51d66fbaacd0348834700874f2a5')
check('Exact failed target full11 bundle',pin(failed_raw)['bytes']==697167 and pin(failed_raw)['sha256']=='2567c41ecd53ad13097bd55277e15e71c3446190d1576d3280de8c2fa53aed85')
selected=ledger['accepted_imports'][0]
check('Verbatim genuine accepted prefix selection',selected==plan['accepted_prefix_verbatim'] and selected['module']==INCOMING and len(ledger['accepted_imports'])==1)
check('Original18/full26/old35 remains restoration context',selected['original_batch_index']==0 if 'original_batch_index' in selected else selected.get('expected_original_batch_index')==0)
check('Expected primary failed carrier',failed['carrier']==PRIMARY and failed['candidate']==BASE_CANDIDATE)
check('Original full11 file count',len(failed['files'])==11)
put(F+'/original_intake_ledger.json',ledger_raw);put(F+'/FAILED_TARGET_FULL11.json',failed_raw)
failure_descriptors=[]
for path,item in failed['files'].items():
    body=item['content'];p=pin(body)
    check('Exact original full11 '+path,all(p[k]==item[k] for k in ['bytes','sha256','git_blob']))
    put(F+'/full11/'+path,body);failure_descriptors.append({'original_path':path,'path':F+'/full11/'+path,**p})
put_json(F+'/ORIGINAL_OUTCOME.json',{'candidate':BASE_CANDIDATE,'carrier':PRIMARY,'archive':ARCHIVE,
 'scope':ledger['scope'],'actual_workflow_outcome':ledger['actual_workflow_outcome'],'actual_gate_status':ledger['actual_gate_status'],
 'verified_accepted_module_count':ledger['verified_accepted_module_count'],'verified_accepted_endpoint_count':ledger['verified_accepted_endpoint_count'],
 'failed_target':ledger['failed_target'],'unrun_modules':ledger['unrun_modules'],'files':failure_descriptors,
 'original_native_processes':ledger['original_native_processes'],'old_native_processes':ledger['old_native_processes']})
put('original-intakes/ElevenSixFourteenIncomingEleventh.json',ledger_raw)

controls,control_recipe=build_controls(rows)
for path,raw in controls.items():put(path,raw)
scope=control_recipe['scope']
check('Final exact scope17/full23/new51/old36/closure53',all(scope[k]==v for k,v in plan['scope'].items()))
check('Control substitutions9/14/6/2',[len(x['steps']) for x in control_recipe['recipes']]==[9,14,6,2])
put_json(R+'/CONTROL_TEXT_RECIPES.json',control_recipe)
put(R+'/construction/build_controls.py',read(HERE/'build_controls.py'))
put(R+'/construction/build_ready.py',read(Path(__file__)))
put(R+'/construction/BASELINE_RESTORATION_PLAN.json',read(HERE/'BASELINE_RESTORATION_PLAN.json'))
put(R+'/FINAL_SOURCE_BINDINGS.json',read(HERE/'FINAL_SOURCE_BINDINGS.json'))
put_json(R+'/SOURCE_REVISIONS.json',source_revisions)
put(R+'/OWNER_LOCAL_RUN_PROGRESS.json',progress_raw)
adapter_path='adapters/restore_incoming_eleventh_batch_acceptance.py.txt'
adapter=read(HERE/adapter_path)
check('Frozen copy-only adapter exact',pin(adapter)['bytes']==18217 and pin(adapter)['sha256']=='d9e1e990bab6680db4b1746be7298577c6ecfffeda9b42083cc25872f9081c2c')
put(adapter_path,adapter)
put(R+'/construction/accepted_center_batch_model.py.txt',read(HERE/'adapters/accepted_center_batch_model.py.txt'))
put(R+'/INCOMING_PREFIX_ADAPTER_RECIPE.json',read(HERE/'adapters/INCOMING_PREFIX_ADAPTER_RECIPE.json'))
prep_review=read(CACHE/'verification_route/remaining17_preparation_review/verification_preparation_review.json')
prep_program=read(CACHE/'verification_route/remaining17_preparation_review/review_preparation.py')
check('Exact independent preparation-only review',pin(prep_review)['bytes']==41509 and pin(prep_review)['sha256']=='fe5c430db6f454ea8d9b0cf1adca90e2ea2324120fc808da76b94818c615f0d7' and pin(prep_review)['git_blob']=='9be9f71d9f08fe5ef80031476d9b84a7c2afc508')
check('Exact independent preparation review program',pin(prep_program)['git_blob']=='d916ede6b64f2ec517532a2411f4c53c688b2801')
prior_review={'path':R+'/prior-reviews/verification_preparation_review.json',**pin(prep_review),
 'scope':'Preparation-only PASS324 plus11 findings; this does not certify the final controller or candidate.',
 'remote_git_blob':pin(prep_review)['git_blob']}
put(prior_review['path'],prep_review)
put(R+'/prior-reviews/review_preparation.py.txt',prep_program)
union=json.loads(old['dependency_union.json'])
expected_union=plan['exact_expected_prepared_dependencies']
check('Original35 map is the accepted prefix original context',union['expected_prepared_dependencies']==selected['original_dependencies'])
check('Only genuine accepted IncomingEleventh added to old union',len(expected_union)==36 and {k:v for k,v in expected_union.items() if k!=INCOMING}==union['expected_prepared_dependencies'])
ledger_descriptor={'commit':ARCHIVE,
 'path':'research/checkpoints/serotine91-original-intakes-20261224/q16-reviewed-closure-r2-37932761.json',
 **pin(ledger_raw),'preserved_path':'original-intakes/ElevenSixFourteenIncomingEleventh.json'}
boundary={'module':INCOMING,'original_context_count':35,'carrier':PRIMARY,'run':str(selected['workflow_run']),
 'ledger_owner':ARCHIVE,'ledger_original_path':ledger_descriptor['path'],
 'ledger_bytes':pin(ledger_raw)['bytes'],'ledger_sha256':pin(ledger_raw)['sha256'],
 'preserved_ledger':{'path':ledger_descriptor['preserved_path'],**pin(ledger_raw)},
 'accepted_import':selected,'required_restoration_mode':selected['required_restoration_mode'],
 'original_batch_index':0,'original_batch_target_count':18,'original_batch_endpoint_count':26,
 'original_batch_status':'FAILED','accepted_original_prefix_count':1}
union['expected_prepared_dependencies']=expected_union
union['genuine_boundaries'].append(boundary)
union['restoration_order'].append({'selection':'incoming_eleventh_acceptances',
 'function':'restore_incoming_eleventh_batch_acceptance','module':INCOMING,
 'genuine_carrier':PRIMARY,'original_candidate':BASE_CANDIDATE,'original_context_count':35,
 'full_type_count':3,'original_batch_index':0,'original_batch_module_count':18,
 'original_batch_full_type_count':26,'original_batch_status':'FAILED',
 'accepted_prefix_count':1,'required_restoration_mode':selected['required_restoration_mode']})
union.update(old_module_count=36,old_native_processes=0,prior_contexts_retained_exactly=True,no_new_target_receipt_inferred=True)
put_json('dependency_union.json',union)
failure_summary={'candidate':BASE_CANDIDATE,'carrier':PRIMARY,'archive':ARCHIVE,
 'ledger':ledger_descriptor,'full11':{'path':F+'/FAILED_TARGET_FULL11.json',**pin(failed_raw)},
 'original_batch_status':ledger['actual_gate_status'],'original_module_count':18,
 'original_full_type_count':26,'original_old_count':35,'accepted_module_count':1,
 'accepted_endpoint_count':3,'failed_original_index':1,'accepted_prefix_module':INCOMING,
 'original_native_processes':ledger['original_native_processes'],'old_native_processes':0,
 'failed_target':ledger['failed_target'],'unrun_modules':ledger['unrun_modules']}
retry={'schema':'p196-r91-remaining17-r3-original-prefix-restoration-v1',
 'required_primary_parent':PRIMARY,'baseline_candidate':BASE_CANDIDATE,
 'prior_retry_preserved':H+'/input.json','original_failure':failure_summary,
 'source_owner':OWNER,'final_source_owners':sorted({x['owner'] for x in source_revisions}),
 'source_revisions':source_revisions,'accepted_prefix_verbatim':selected,
 'accepted_prefix_new_native_executions':0,'original18_context_preserved':True,
 'remaining_original_order_preserved':True,'all23_original_full_types_and_audits_preserved':True,
 'owner_local_diagnostics':'ALL17_PASS_WITH_PARTIAL_RUNTIME_MANIFEST',
 'canonical_current_revision_native_executions':0,'scope':scope,
 'preparation_only_review':prior_review,'final_independent_controller_review':'REQUIRED'}
global_sr=json.loads(old['source-review.json'])
global_sr.update(status='PASS_ALL_SEVENTEEN_INDEPENDENT_SOURCE_API_FULL_TYPE_REVIEWS',
 module_count=17,public_endpoint_count=23,modules=[copy.deepcopy(r['source_review']) for r in rows],
 revision='REMAINING17_R3_RESTORE_GENUINE_INCOMING_ELEVENTH',historical_original_target_count=18,
 historical_original_acceptance_count=1,current_source_revision_owner=OWNER,
 current_source_revision_owners=sorted({x['owner'] for x in source_revisions}),
 canonical_new_targets_accepted=0,source_status='REVIEWED_FROZEN_SOURCES_LOCAL_DIAGNOSTICS_ARE_NOT_CANONICAL_ACCEPTANCE',
 accepted_original_prefix={'module':INCOMING,'descriptor':selected,'ledger':ledger_descriptor},
 original_review_manifest={'path':H+'/source-review.json',**pin(old['source-review.json'])})
spec['modules']=rows;spec['scope']=scope;spec['source_review']=global_sr
spec['incoming_eleventh_acceptances']=[selected]
spec['new_endpoint_groups']={k:v for k,v in old_spec['new_endpoint_groups'].items() if not any(n.startswith(INCOMING+'.') for n in v)}
spec['same_scope_retry']=retry
check('Exact17 current endpoint groups',len(spec['new_endpoint_groups'])==17 and [v for v in spec['new_endpoint_groups'].values()]==[r['endpoints'] for r in rows])
check('Executable input has no pending placeholder','PENDING' not in repr(spec))
put_json('input.json',spec);put_json('source-review.json',global_sr);put_json('workflow_scope.json',scope)

review_manifest=json.loads(old['batch-inventory/SOURCE_REVIEW_MANIFEST.json'])
old_review_count=review_manifest['count']
for desc in new_review_descriptors:
 local_desc=copy.deepcopy(desc);local_desc['path']=local_desc['path'].removeprefix('batch-inventory/')
 review_manifest['reviews'].append(local_desc)
review_manifest.update(count=len(review_manifest['reviews']),historical_previous_review_count=old_review_count,
 current_revision_review_count=len(new_review_descriptors),retained_accepted_prefix_reviews=True,
 current_new_module_count=17,current_full_type_count=23)
put_json('batch-inventory/SOURCE_REVIEW_MANIFEST.json',review_manifest)
inventory_scope=copy.deepcopy(old_manifest['scope'])
inventory_scope.update(new_module_count=17,new_endpoint_count=23,
 per_module_endpoint_counts=[len(r['endpoints']) for r in rows],new_native_processes=51,
 known_genuine_old_count=36,pending_old_count=0,planned_old_module_count=36,
 old_native_processes=0,planned_project_import_closure_count=53,
 width31_root_independent_review='FINAL_R4_SUPPORT_PASS117_PLUS16_SOURCE_ONLY',
 accepted_incoming_eleventh_restored=True,original18_context_preserved=True)
manifest.update(status='FROZEN_SEVENTEEN_REVIEWED_TARGETS_WITH_GENUINE_ACCEPTED_PREFIX',
 scope=inventory_scope,source_review_count=review_manifest['count'],
 revision='REMAINING17_R3_FINAL_REPAIRS_AND_ORIGINAL_PREFIX_RESTORATION',
 accepted_original_prefix={'module':INCOMING,'source':selected['source'],'object':selected['object'],
 'ledger':ledger_descriptor,'original_batch_index':0,'new_native_executions':0})
put_json('batch-inventory/MODULE_MANIFEST.json',manifest)
put_json('batch-inventory/BATCH_SCOPE.json',inventory_scope)
owner_endpoints=json.loads(old['owner-endpoints.json'])
owner_endpoints['modules']=copy.deepcopy(owner_endpoints['modules'][1:])
for row in owner_endpoints['modules']:row.update(pin(files[row['exact_copy']]))
put_json('owner-endpoints.json',owner_endpoints)
owner_prov=json.loads(old['owner-provenance.json'])
owner_prov['same_scope_retry']={'revision':'REMAINING17_R3','source_owner':OWNER,
 'source_revisions':R+'/SOURCE_REVISIONS.json','original_candidate':BASE_CANDIDATE,
 'original_failure_carrier':PRIMARY,'archived_original_current_files':H+'/',
 'source_revision_files':R+'/','original_full11_custody':F+'/',
 'previous_retry_provenance':H+'/owner-provenance.json','original18_context_retained':True,
 'genuine_accepted_prefix':ledger_descriptor,'remaining17_full23_preserved':True,'current_scope':scope}
put_json('owner-provenance.json',owner_prov)
overlay=json.loads(old['batch-inventory/STATE_OVERLAY.json'])
overlay.update(batch_r2_outcome=failure_summary,
 incoming_eleventh_canonical_acceptance={'accepted_import':selected,'ledger':ledger_descriptor,
 'restoration_only':True,'new_native_executions':0},
 remaining17_r3={'scope':scope,'sources':source_revisions,
 'local_diagnostics':'PASS_ALL17_WITH_PARTIAL_RUNTIME_MANIFEST',
 'canonical_accepted_new_targets':0,'independent_controller_review':'REQUIRED','activation_owner':'root'},
 prior_accepted_counts_are_historical=True)
put_json('batch-inventory/STATE_OVERLAY.json',overlay)
blockers=[{'code':'FINAL_R3_INDEPENDENT_CONTROLLER_REVIEW_REQUIRED',
 'detail':'Exact final17 sources, full23 audits, genuine original index0 restoration, manifests and immutable candidate must receive final independent review before Root activation.'}]
risk=[{'code':'BATCH_JOB_BUDGET',
 'detail':'The unchanged job timeout is 210 minutes. The unchanged per-stage cap is 1200 seconds; fifty-one stage ceilings total 1020 minutes before overhead. This is a ceiling sum, not an expected runtime.'}]
readiness=json.loads(old['batch-inventory/READINESS.json'])
readiness.update(ready=False,candidate=None,workflow_installed=False,blockers=blockers,operational_risks=risk,
 current_revision='REMAINING17_R3',original_failure=failure_summary,
 actual_native_executions=0,old_native_executions=0,ref_mutations=0,
 accepted_original_prefix_count=1,original18_context_preserved=True)
put_json('batch-inventory/READINESS.json',readiness)
batch_ready=json.loads(old['BATCH_READINESS.json'])
batch_ready.update(status='R3_FROZEN_FOR_FINAL_INDEPENDENT_CONTROLLER_REVIEW',
 all_external_original_descriptors_genuine=True,new_targets_accepted=0,source_reviews_complete=True,
 controller_review='REQUIRED_FOR_THIS_EXACT_FINAL_REVISION',candidate=None,workflow_installed=False,
 scope=scope,revision={'source_owner':OWNER,'original_failure':PRIMARY,
 'accepted_original_prefix_count':1,'remaining_new_targets':17,'repaired_sources':15,
 'unchanged_sources':2,'canonical_performance_verified':False,
 'owner_local_diagnostic_pass':True,'owner_local_full_runtime_manifest_verified':False})
put_json('BATCH_READINESS.json',batch_ready)
capability=json.loads(old['BATCH_CAPABILITY_ASSESSMENT.json'])
capability['ordered_driver_loop'].update(module_count=17,total_new_stages=51)
capability['restoration'].update(baseline_original_count=35,additive_original_targets=1,exact_union=36,
 original_failed_batch_context={'new_modules':18,'full_types':26,'old_dependencies':35},
 original_accepted_prefix_index=0,accepted_prefix_reexecution=False)
capability.update(all_stage_ceiling_sum_minutes=1020,original_scope_retained_in_custody=True)
put_json('BATCH_CAPABILITY_ASSESSMENT.json',capability)

changed_sections={'modules','new_endpoint_groups','scope','source_review','same_scope_retry'}
unchanged_sections=[k for k in old_spec if k not in changed_sections]
for key in unchanged_sections:check('Unchanged complete original input section '+key,spec[key]==old_spec[key])
check('Only five old input sections changed',{k for k in old_spec if spec[k]!=old_spec[k]}==changed_sections)
check('Only one new exact acceptance selection',set(spec)-set(old_spec)=={'incoming_eleventh_acceptances'} and spec['incoming_eleventh_acceptances']==[selected])
check('Three current source-review copies synchronized',spec['source_review']==global_sr and global_sr['modules']==[r['source_review'] for r in rows])
check('Global review lists17/full23',len(global_sr['modules'])==17 and sum(r['public_endpoint_count'] for r in global_sr['modules'])==23)
known=set(expected_union)
for i,row in enumerate(rows):
 check(f'Exact topological imported project closure at {i}',set(row['imports'])<=known)
 check(f'No target already restored at {i}',row['module'] not in known)
 known.add(row['module'])
check('Exact53 distinct old-plus-new modules',len(known)==53)
check('Accepted incoming has no new stage row',INCOMING not in [r['module'] for r in rows])
function_records=[];ast_count=0
allowed_changed={'prepare_packet.py':['prepare'],'q16_reviewed_closure_gate.py':['main'],'publish_evidence.py':['main']}
for path in ['prepare_packet.py',base['driver'],'publish_evidence.py','successor_gate.py','consumer_runtime_hydrate.py','lean_source.py']:
 a,b=function_spans(old[path]),function_spans(files[path]);ast_count+=2
 check('Every old function retained '+path,set(a)<=set(b))
 changed=[k for k in a if a[k]!=b[k]];added_functions=[k for k in b if k not in a]
 check('Only recorded old function changes '+path,changed==allowed_changed.get(path,[]))
 check('Only one new restorer '+path,added_functions==(['restore_incoming_eleventh_batch_acceptance'] if path=='prepare_packet.py' else []))
 unchanged=[]
 for name in a:
  if a[name]==b[name]:
   check('Unchanged function '+path+':'+name,True);unchanged.append({'name':name,**pin(a[name])})
 function_records.append({'path':path,'original_function_count':len(a),'unchanged':unchanged,'changed':changed,'added':added_functions})
unchanged_function_count=sum(len(r['unchanged']) for r in function_records)
for path in old:
 if path.endswith('.py') and path not in controls:check('Other inherited Python file unchanged '+path,files[path]==old[path])
native_start='            before = h.NATIVE_PROCESSES';native_end='            result = {'
driver=files[base['driver']];start=driver.index(native_start);native=driver[start:driver.index(native_end,start)]
check('Exact1015 native span',pin(native)==base['driver_native_call_block'])
check('Exact2118 run_stage body',pin(function_spans(files['successor_gate.py'])['run_stage'])==base['actual_execution_helper'])
check('Runtime and lexical helpers remain byte-exact',all(files[p]==old[p] for p in ['successor_gate.py','consumer_runtime_hydrate.py','lean_source.py']))
check('Original workflow runtime permission and timeout suffix retained',files['workflow.template.yml'].replace('Prepare seventeen frozen sources with thirty-six copied accepted imports','Prepare eighteen frozen sources with thirty-five copied accepted imports').replace('Ordered compilation same-object replay and twenty-three explicit type audits','Ordered compilation same-object replay and twenty-six explicit type audits')==old['workflow.template.yml'])

delta={'schema':'p196-r91-remaining17-r3-controller-delta-v1',
 'baseline_candidate':BASE_CANDIDATE,'baseline_packet':{**pin(base_raw),'payload_file_count':530,'payload_subtree':base_tree},
 'required_primary_parent':PRIMARY,'source_revision_owner':OWNER,
 'exact_reversible_control_recipes':control_recipe['recipes'],
 'copy_only_adapter_recipe':R+'/INCOMING_PREFIX_ADAPTER_RECIPE.json',
 'original_delta_verbatim':{'path':H+'/controller_delta.json',**pin(old['controller_delta.json'])},
 'unchanged_function_spans':function_records,'unchanged_input_sections':unchanged_sections,
 'changed_input_sections':sorted(changed_sections),'added_input_sections':['incoming_eleventh_acceptances'],
 'all_seventeen_original_type_examples_and_audits_exact':True,
 'source_proof_changes_by_controller_author':0,'bound_source_revisions':source_revisions,
 'original_failed_batch':failure_summary,'scope':scope,'original35_context_exact':True,
 'selected_accepted_prefix_verbatim':selected,
 'unchanged_driver_native_call_block':base['driver_native_call_block'],
 'unchanged_actual_run_stage':base['actual_execution_helper'],
 'preparation_only_independent_review':prior_review,
 'old_native_executions':0,'new_native_executions':0,'generated_controller_executions':0,
 'python_ast_parser_executions':ast_count,'ref_mutations':0}
put_json('controller_delta.json',delta)
put_json(R+'/construction/CONSTRUCTION_CHECK_FIXES.json',{
 'status':'CONSTRUCTOR_ONLY_FORMAT_AND_PATH_CORRECTIONS',
 'corrections':[
  'Original owner metadata often omits imports. Preserve its complete fields and compare current imports with the exact original input row; compare each owner field when present.',
  'The original theorem header parser required a leading space before := by and overran one declaration with a line-leading assignment. Parse := followed by whitespace and by, preserving actual theorem headers exactly.',
  'The accepted adapter model and derivation recipe are under the local adapters directory.',
  'The reused FutureEighth local records omit log_path. Bind the three exact existing r1 compile/replay/audit logs explicitly.'
 ],'generated_controller_executions':0,'proof_executions':0,'source_edits':0})
put('README.md','# Remaining17 R3: retain the accepted original prefix\n\n'
 'This inactive controller copies genuine IncomingEleventh from original batch index zero, preserving its failed eighteen-module, twenty-six-type, thirty-five-import context and complete original acceptance. It then compiles, replays and audits only the seventeen remaining modules in their original order. The current scope is seventeen new modules, twenty-three full imported types, fifty-one new proof stages, thirty-six copied old modules and a total project closure of fifty-three.\n\n'
 'The primary parent must be original carrier '+PRIMARY+'. Its failed FutureEighth full11 and complete batch ledger remain under '+F+'/. All 530 baseline file bodies, earlier failures, original eighteen-module inventory and prior independent reviews remain byte-exact, either at their current paths or in history. Earlier failed targets retain their failed outcomes.\n\n'
 'Fifteen final source repairs have exact immutable owner bindings and independent source reviews; two source bodies are unchanged. Every original theorem header and complete audit remains exact. Root local diagnostics passed all seventeen using copied accepted dependencies, with an explicitly incomplete local runtime-manifest check. These diagnostics do not establish canonical acceptance.\n\n'
 'The existing execution code, runtime identities, source guard, eight-GiB per-stage memory cap, 1200-second per-stage limit, single-thread settings and 210-minute workflow timeout are unchanged. The job budget remains the original budget; 51 stage ceilings sum to 1020 minutes and are not an expected runtime estimate.\n\n'
 'The recorded preparation-only review does not certify this final packet. Final independent controller and immutable-candidate review are required, followed by Root-owned fresh activation guards. This author executed no generated controller, compiler, checker, original reintake or ref mutation.\n')

inventory_checks=list(checks)
put_json('batch-inventory/IDENTITY_CHECKS.json',{
 'schema':'p196-r91-remaining17-r3-inventory-identities-v1','check_count':len(inventory_checks),'checks':inventory_checks,
 'method':'Exact immutable source/readback and retained JSON/text identities, inverse literal transformations and AST parsing only.',
 'historical_original_checks':{'path':H+'/batch-inventory/IDENTITY_CHECKS.json',**pin(old['batch-inventory/IDENTITY_CHECKS.json'])},
 'proof_execution':0,'original_intake_repeated':0})
inventory_paths=sorted(p for p in files if p.startswith('batch-inventory/') and p!='batch-inventory/BATCH_FILES.json')
summary=json.loads(old['batch-inventory/MANIFEST_SUMMARY.json'])
summary.update(status='R3_INVENTORY_FROZEN_REMAINING17_WITH_ORIGINAL_PREFIX',scope=inventory_scope,
 checks=len(inventory_checks),materialized_file_count=len(inventory_paths),missing=[],blockers=blockers,
 operational_risks=risk,root=str(HERE),actual_storage='Complete immutable-ready raw packet; no duplicate payload tree materialized',
 source_owner=OWNER,original_failure_carrier=PRIMARY)
put_json('batch-inventory/MANIFEST_SUMMARY.json',summary)
batch_files={'files':{p.removeprefix('batch-inventory/'):pin(files[p]) for p in inventory_paths},'count':len(inventory_paths)}
put_json('batch-inventory/BATCH_FILES.json',batch_files)
for rel,desc in batch_files['files'].items():check('Current inventory pin '+rel,pin(files['batch-inventory/'+rel])==desc)
preservation_map={'schema':'p196-r91-remaining17-r3-baseline-body-custody-v1',
 'baseline_candidate':BASE_CANDIDATE,'baseline_packet':pin(base_raw),'baseline_payload_subtree':base_tree,
 'files':{p:{'retained_path':H+'/'+p if files[p]!=raw else p,**pin(raw)} for p,raw in old.items()}}
for path in ['static_checks.json','payload_manifest.json']:
 files[H+'/'+path]=old[path];preservation_map['files'][path]['retained_path']=H+'/'+path
for path,desc in preservation_map['files'].items():check('Every original530 body retained '+path,files[desc['retained_path']]==old[path])
put_json('R2_BASELINE_BYTE_MAP.json',preservation_map)
static_report={'schema':'p196-r91-remaining17-r3-static-author-checks-v1','status':'PASS_STATIC_AUTHOR_CHECKS',
 'check_count':len(checks),'checks':checks,'scope':scope,'source_revisions':source_revisions,
 'retained_original_payload_count':530,'current_inventory_file_count':batch_files['count'],
 'unchanged_inherited_function_count':unchanged_function_count,'control_recipe_counts':[9,14,6,2],
 'source_proof_changes':0,'original_intakes_repeated':0,'generated_controller_executions':0,
 'python_ast_parser_executions':ast_count,'native_executions':0,'old_native_executions':0,'ref_mutations':0,
 'preparation_only_independent_review':prior_review,'final_independent_controller_review':'REQUIRED'}
put_json('static_checks.json',static_report)
payload_manifest={'schema':json.loads(old['payload_manifest.json'])['schema'],
 'files':{p:simple(raw) for p,raw in sorted(files.items()) if p!='payload_manifest.json'}}
put_json('payload_manifest.json',payload_manifest)
manifest_sha=pin(files['payload_manifest.json'])['sha256']
workflow=files['workflow.template.yml'].replace('__PAYLOAD_MANIFEST_SHA256__',manifest_sha)
assert '__PAYLOAD_MANIFEST_SHA256__' not in workflow
assert all(simple(files[p])==d for p,d in payload_manifest['files'].items())
assert all(files[d['retained_path']]==old[p] for p,d in preservation_map['files'].items())
final_tree,final_trees=tree_hash(files)
changed=sorted(p for p in old if files[p]!=old[p]);added=sorted(set(files)-set(old))
packet={'schema':'p196-r91-q16-reviewed-closure-remaining17-r3-controller-packet-v1',
 'status':'FINAL_SOURCES_FROZEN_INDEPENDENT_CONTROLLER_REVIEW_REQUIRED','candidate':None,
 'required_primary_parent':PRIMARY,'additional_parents':[OWNER,ARCHIVE],
 'baseline_candidate':BASE_CANDIDATE,'baseline_packet':{**pin(base_raw),'payload_file_count':530,'payload_subtree':base_tree},
 'directory':base['directory'],'branch':base['branch'],'driver':base['driver'],
 'files':files,'payload_file_count':len(files),'payload_subtree':final_tree,
 'payload_file_pins':{p:pin(raw) for p,raw in sorted(files.items())},'tree_pins':final_trees,
 'workflow_path':base['workflow_path'],'workflow':workflow,'workflow_pin':pin(workflow),
 'new_workflow_revision_installed':False,'existing_failed_parent_workflow_preserved':True,
 'input_pin':pin(files['input.json']),'manifest_pin':pin(files['payload_manifest.json']),
 'scope':scope,'source_revision_owner':OWNER,'source_revisions':source_revisions,
 'source_owner_raw_readbacks':bindings_doc,'original_failed_batch':failure_summary,
 'accepted_original_prefix_verbatim':selected,'preparation_only_independent_review':prior_review,
 'unchanged_inherited_function_count':unchanged_function_count,'unchanged_input_sections':unchanged_sections,
 'full23_original_types_and_audits_unchanged':True,'original18_context_preserved':True,
 'baseline_current_changed_paths':changed,'added_paths':added,
 'driver_native_call_block':base['driver_native_call_block'],'actual_execution_helper':base['actual_execution_helper'],
 'static_author_check_count':len(checks),'independent_controller_review':'REQUIRED',
 'canonical_source_performance_verified':False,'owner_local_diagnostic_pass':True,
 'owner_local_full_runtime_manifest_verified':False,'python_ast_parser_executions':ast_count,
 'generated_controller_executions':0,'original_receipt_reintakes':0,'native_executions':0,
 'old_native_executions':0,'ref_mutations':0,'activation_owner':'root'}
packet_raw=dump(packet);packet_pin=pin(packet_raw)
freeze={'packet':packet_pin,'payload_subtree':final_tree,'payload_file_count':len(files),
 'changed_paths':changed,'added_paths':added,'input':packet['input_pin'],'manifest':packet['manifest_pin'],
 'workflow':packet['workflow_pin'],'scope':scope,'static_author_checks':len(checks),
 'required_primary_parent':PRIMARY,'additional_parents':packet['additional_parents'],
 'source_revision_owner':OWNER,'native_executions':0,'ref_mutations':0,'generated_controller_executions':0,
 'payload_materialized':False,'storage_method':'One complete raw JSON packet; no duplicate payload tree'}
required=packet_pin['bytes']+len(dump(static_report).encode())+len(dump(freeze).encode())+len(workflow.encode())+1024*1024
free=shutil.disk_usage(HERE).free
assert free>required,('Insufficient space for exact final packet',free,required)
(HERE/'READY_PACKET.json').write_text(packet_raw)
(HERE/'FREEZE.json').write_text(dump(freeze))
(HERE/'STATIC_CHECKS.json').write_text(dump(static_report))
(HERE/'workflow.yml').write_text(workflow)
assert pin((HERE/'READY_PACKET.json').read_bytes())==packet_pin
assert pin((HERE/'workflow.yml').read_bytes())==packet['workflow_pin']
print(dump({'status':'FINAL_FROZEN_FOR_INDEPENDENT_REVIEW','packet':packet_pin,'payload_files':len(files),
 'payload_subtree':final_tree,'changed_paths':len(changed),'added_paths':len(added),'checks':len(checks),
 'input':packet['input_pin'],'manifest':packet['manifest_pin'],'workflow':packet['workflow_pin'],
 'scope':scope,'native_executions':0,'ref_mutations':0,'remaining_free_bytes':shutil.disk_usage(HERE).free}))
