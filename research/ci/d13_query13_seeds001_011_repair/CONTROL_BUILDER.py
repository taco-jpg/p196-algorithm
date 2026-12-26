#!/usr/bin/env python3
"""Prepare inert native controls from exact returned sources and accepted records."""
from pathlib import Path
import ast, copy, hashlib, json, re

ROOT=Path('/tmp/d13-frontier-seeds001-011-native')
BASE=ROOT/'baseline'; OUT=ROOT/'native'
PKG='research/ci/d13_query13_seeds001_011_repair'
OLDPKG='research/ci/d13_query13_block000_ground_lookups'
BRANCH='research/d13-query13-seeds001-011-repair-ci'
OLD_BRANCH='research/d13-query13-block000-ground-lookups-ci'
PREFIX='d13-query13-seeds001-011-repair-'
OLD_PREFIX='d13-query13-block000-ground-lookups-'
REPORT='reports/research/Query13Seeds001011Repair/'
OLD_REPORT='reports/research/Query13Block000GroundLookups/'
LANE='seeds001_011'
PARENT='b63d496f71bea3aa3aa9a25b92edd17933fad47d'
PARENT_TREE='27d5f741ba4a273deb151689eb6f052f36db2a4f'
CONTEXT_SHA='f6d39ae66eb70f1422ce5c6f220ec86d3706841d55e9089ca576b73a6f8e7603'
OLD_CONTEXT_SHA='9647e1520f1cc77ef9cdcb8adf600d868245d1c39d8488ca7de13e8d480956e5'
CHECKS=[]; STAGED={}; PUBLIC={}

def check(name,value):
    CHECKS.append({'name':name,'pass':bool(value)})
    assert value,name
def enc(value): return (json.dumps(value,indent=2,ensure_ascii=False)+'\n').encode()
def ident(data):
    if isinstance(data,str):data=data.encode()
    return {'blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),
            'sha256':hashlib.sha256(data).hexdigest(),'bytes':len(data)}
def put(name,data,public=True,role='new_metadata',path=None):
    if isinstance(data,(dict,list)):data=enc(data)
    if isinstance(data,str):data=data.encode()
    local=OUT/name;local.parent.mkdir(parents=True,exist_ok=True)
    if local.exists():check('unchanged_existing:'+name,local.read_bytes()==data)
    else:local.write_bytes(data)
    p=path or PKG+'/'+name
    row={'path':p,**ident(data),'mode':'100644','role':role,'local':str(local)}
    if p in STAGED:check('staged_duplicate:'+p,STAGED[p]['blob']==row['blob'])
    STAGED[p]=row
    if public:PUBLIC[p]={'sha256':row['sha256'],'bytes':row['bytes']}
    return {k:row[k] for k in ('path','blob','sha256','bytes')}
def alias(pin,role='original_accepted_material'):
    assert set(('path','blob','sha256','bytes'))<=set(pin),pin
    p=pin['path'];row={k:pin[k] for k in ('path','blob','sha256','bytes')}
    row.update(mode='100644',role=role)
    if p in STAGED:check('alias_consistent:'+p,STAGED[p]['blob']==row['blob'])
    else:STAGED[p]=row
    PUBLIC[p]={'sha256':pin['sha256'],'bytes':pin['bytes']}
    return {k:row[k] for k in ('path','blob','sha256','bytes')}
def load(name):return json.loads((ROOT/name).read_text())

class Edit:
    def __init__(self,name,source):self.name=name;self.before=source;self.text=source;self.ops=[]
    def replace(self,label,old,new,count=None):
        assert old!=new and old
        positions=[];pos=0
        while True:
            i=self.text.find(old,pos)
            if i<0:break
            positions.append(i);pos=i+len(old)
        assert positions and (count is None or len(positions)==count),(self.name,label,len(positions),count)
        before=self.text;after=before.replace(old,new)
        self.ops.append({'label':label,'old_text':old,'new_text':new,'positions_before':positions,
            'positions_after':[p+i*(len(new)-len(old)) for i,p in enumerate(positions)],
            'occurrences':len(positions),'before':ident(before),'after':ident(after)})
        self.text=after
    def assignment(self,name,value):
        matches=[n for n in ast.parse(self.text).body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id==name for t in n.targets)]
        assert len(matches)==1,name
        old=ast.get_source_segment(self.text,matches[0])
        self.replace(name,old,name+' = '+json.dumps(value,separators=(',',':')),1)
    def finish(self):
        x=self.text
        for op in reversed(self.ops):
            for p in reversed(op['positions_after']):
                assert x[p:p+len(op['new_text'])]==op['new_text']
                x=x[:p]+op['old_text']+x[p+len(op['new_text']):]
            assert ident(x)==op['before']
        check(self.name+':exact_inverse',x==self.before)
        return {'file':self.name,'before':ident(self.before),'after':ident(self.text),
            'coordinate_system':'Unicode code-point positions in each sequential edit input/output',
            'operations':self.ops,'forward_exact':True,'inverse_exact':True}

old_c=load('baseline/source_pins_block000.json');old_ctx=load('baseline/CONTEXT540.json')
ctx=load('inputs/CONTEXT541.json');gen=load('inputs/GENERATION_RESULT.json')
manifest=load('inputs/MANIFEST.json');guard=load('inputs/RETURNED_GUARD.json')
original_group=load('inputs/BLOCK000_ACCEPTED_OUTPUT_GROUP.json')
check('actual_context_identity',ident((ROOT/'inputs/CONTEXT541.json').read_bytes())=={
    'blob':'d9450195ce2a4cf64cff43f98f067d134d043bd0','sha256':CONTEXT_SHA,'bytes':3306712})
check('actual541_counts',len(ctx['modules'])==541 and len(ctx['files'])==1262)
for name,row in old_ctx['modules'].items():check('old_module:'+name,ctx['modules'][name]==row)
for name,row in old_ctx['files'].items():check('old_file:'+name,ctx['files'][name]==row)
check('runtime_unchanged',ctx['runtime']==old_ctx['runtime'])
block000='P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock000'
check('only_block000_added',set(ctx['modules'])-set(old_ctx['modules'])=={block000})
check('block000_group',original_group['modules']==[block000] and original_group['original_dependency_count']==540)
check('block000_original_receipt',original_group['original_receipt_commit']==PARENT and original_group['original_master_status']=='passed')
check('formatter_returned_once',guard['status']=='RETURNED' and guard['returned']==guard['body_entries']==guard['driver_entries']==guard['invocations']==1)
check('original_result_identity',ident((ROOT/'inputs/GENERATION_RESULT.json').read_bytes())['sha256']==guard['result_identity']['sha256'])
check('new_blocks_exact',gen['selected_original_blocks']==list(range(1,12)) and len(gen['modules'])==11)

context_pin=put('CONTEXT541.json',(ROOT/'inputs/CONTEXT541.json').read_bytes(),role='actual_accepted_context')
old_group_pin=put('accepted/block000/ORIGINAL_GROUP.json',(ROOT/'inputs/BLOCK000_ACCEPTED_OUTPUT_GROUP.json').read_bytes(),role='original_group_unchanged')
group=copy.deepcopy(original_group);check('original_evidence_mapping',isinstance(group['evidence'],dict))
original_evidence=copy.deepcopy(group['evidence']);group['evidence']=list(group['evidence'].values())
group_pin=put('accepted/block000/GROUP_ADAPTER.json',group,role='one_field_schema_adapter')
restored=copy.deepcopy(group);restored['evidence']=original_evidence
check('one_field_adapter_inverse',restored==original_group)
group_delta=put('GROUP_ADAPTER_DELTA.json',{'schema':'p196-evidence-list-one-field-adapter.v1',
    'original':old_group_pin,'adapted':group_pin,'field':['evidence'],'before':original_evidence,'after':group['evidence'],
    'all_other_fields_unchanged':True,'inverse_exact':True,
    'scope':'Representation-only ordered evidence list; every original pin and the original group remain exact.'})
for pin in group['records'].values():alias(pin)
for pair in group['pairs'].values():
    alias(pair['source']);alias(pair['encoded_object'],'existing_encoded_object_alias_only_not_read')
for pin in group['evidence']:alias(pin)
block_intake_pin=put('accepted/block000/INTAKE.json',(ROOT/'inputs/BLOCK000_INTAKE.json').read_bytes(),role='original_intake_unchanged')
block_byte_pin=put('accepted/block000/BYTE_INTAKE.json',(ROOT/'inputs/BLOCK000_BYTE_INTAKE.json').read_bytes(),role='original_byte_receipt_unchanged')
block_entry_pin=put('accepted/block000/ACCEPTED_ENTRY.json',(ROOT/'inputs/BLOCK000_ACCEPTED_ENTRY.json').read_bytes(),role='original_entry_unchanged')
for key,name in [('full_intake','INTAKE.json'),('byte_intake','BYTE_INTAKE.json')]:
    check('original_block000_'+key,ident((ROOT/'inputs'/('BLOCK000_'+name)).read_bytes())==original_group[key])
source_manifest_pin=put('source_provenance/MANIFEST.json',(ROOT/'inputs/MANIFEST.json').read_bytes(),role='original_returned_source_manifest')
result_pin=put('source_provenance/GENERATION_RESULT.json',(ROOT/'inputs/GENERATION_RESULT.json').read_bytes(),role='original_formatter_result_unchanged')
guard_pin=put('source_provenance/RETURNED_GUARD.json',(ROOT/'inputs/RETURNED_GUARD.json').read_bytes(),role='original_returned_guard_unchanged')
source_review_pin=put('source_provenance/RETURNED_SOURCE_REVIEW.json',(ROOT/'review/RETURNED_SOURCE_REVIEW.json').read_bytes(),role='read_only_source_review')
targets={};source_pins={};audit_pins={};namespaces={}
for output,row in zip(gen['modules'],manifest['modules']):
    name=output['module'];number=f"{output['block']:03d}"
    check('module_order:'+name,name==row['module'] and name not in ctx['modules'])
    check('returned_source_identity:'+name,ident(output['source'])=={k:row['source'][k] for k in ('blob','sha256','bytes')})
    check('returned_audit_identity:'+name,ident(output['audit'])=={k:row['audit'][k] for k in ('blob','sha256','bytes')})
    src_rel='sources/'+name.replace('.','/')+'.lean'
    source_pin=put(src_rel,output['source'],role='new_returned_source_unchanged')
    audit_pin=put('audits/Block'+number+'.txt',output['audit'],role='original_audit_selectors_unchanged')
    source_pins[name]=source_pin;audit_pins[name]=audit_pin
    imports=re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)\s*$',output['source'],re.M)
    namespace='UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block'+number
    check('sole_accepted_import:'+name,imports==['P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedStepComposition'])
    check('endpoint_namespace:'+name,output['endpoints']==[namespace+'.certified'])
    audits=re.findall(r'^#print axioms ([A-Za-z0-9_.]+)\s*$',output['source'],re.M)
    check('exact_source_audit:'+name,[namespace+'.'+a if '.' not in a else a for a in audits]==output['endpoints'])
    targets[name]={'source':src_rel,'object':'lib/'+name.replace('.','/')+'.olean',
        'source_sha256':source_pin['sha256'],'source_bytes':source_pin['bytes'],'source_blob':source_pin['blob'],
        'imports':imports,'endpoints':output['endpoints'],'audit_namespace':namespace,
        'public_source_path':source_pin['path'],'audit_pin':audit_pin}
    namespaces[name]=namespace
order=list(targets);reached=set()
def visit(name):
    if name in reached:return
    check('accepted_import:'+name,name in ctx['modules']);reached.add(name)
    for dep in ctx['modules'][name]['imports']:
        if dep.startswith('P196.'):visit(dep)
for row in targets.values():
    for dep in row['imports']:
        if dep.startswith('P196.'):visit(dep)
closure=put('ACCEPTED_CLOSURE.json',{'schema':'p196-seeds001-011-accepted-closure.v1',
    'context':context_pin,'direct_imports':sorted(set(d for r in targets.values() for d in r['imports'])),
    'accepted_module_count':len(reached),'modules':{n:ctx['modules'][n] for n in sorted(reached)},
    'native_target_count':11,'new_source_bytes_unchanged':True})
old_copy=load('baseline/COPY_PLAN.json');copy_plan=copy.deepcopy(old_copy)
copy_plan.update(schema='p196-seeds001-011-copy541-plan.v1',status='COPY_ONLY_ORIGINAL_ACCEPTED541',
    accepted_context=context_pin,added_order=old_copy['added_order']+[block000],
    cohorts={LANE:{'target_order':order,'audit_count':11}},current_output_prefix=PREFIX,
    scope='Copy original538 and three qualified original pairs; stage only the eleven original unstarted seed-block repairs.')
copy_plan['groups'].append({'group_pin':group_pin,'original_group_pin':old_group_pin,'group':group})
check('old_two_groups_exact',copy_plan['groups'][:2]==old_copy['groups'])
copy_pin=put('COPY_PLAN.json',copy_plan,role='copy_only_original_provenance')

w=Edit('restore_accepted541.py',(BASE/'restore_accepted540.py').read_text())
w.replace('description','Copy exact accepted540 through unchanged538 plus two original accepted pairs.','Copy exact accepted541 through unchanged538 plus three original accepted pairs.',1)
w.replace('context_sha',OLD_CONTEXT_SHA,CONTEXT_SHA,1)
w.assignment('ADDED_ORDER',copy_plan['added_order'])
w.replace('accepted_count',"len(ctx['modules']) == 540","len(ctx['modules']) == 541",1)
w.replace('accepted_files',"len(ctx['files']) == 1260","len(ctx['files']) == 1262",1)
w.replace('group_count','assert len(groups) == 2','assert len(groups) == 3',1)
w.replace('group_order','[ADDED_ORDER[:1], ADDED_ORDER[1:]]','[ADDED_ORDER[i:i+1] for i in range(3)]',1)
w.replace('group_dependency_counts',"    for entry in groups:\n        group = entry['group']\n        assert json.loads(public(entry['group_pin'])) == group\n        assert group['original_dependency_count'] == 538",
    "    for entry, dependency_count in zip(groups, (538, 538, 540)):\n        group = entry['group']\n        assert json.loads(public(entry['group_pin'])) == group\n        assert group['original_dependency_count'] == dependency_count",1)
w.replace('current_input_count',"len(expected_files) == 1260 + len(c['target_order'])","len(expected_files) == 1262 + len(c['target_order'])",1)
w.replace('recovery_status','EXACT_540_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS','EXACT_541_ACCEPTED_PAIRS_RESTORED_NO_PROOF_CALLS',1)
w.replace('recovery_filename','accepted540-recovery.json','accepted541-recovery.json',1)
wrapper_delta=w.finish();wrapper_pin=put('restore_accepted541.py',w.text,role='copy_only_restoration_wrapper')
wrapper_delta_pin=put('WRAPPER_DELTA.json',wrapper_delta,role='exact_reversible_wrapper_delta')
start=w.before.index('    for entry in groups:\n',w.before.index('    recovered, original_contexts, seen_groups'))
end=w.before.index('    assert set(recovered) == ADDED',start);old_validator=w.before[start:end]
new_start=w.text.index('    for entry in groups:\n',w.text.index('    recovered, original_contexts, seen_groups'))
new_end=w.text.index('    assert set(recovered) == ADDED',new_start)
check('full_receipt_validator_unchanged',w.text[new_start:new_end]==old_validator)

gate=Edit('gate.py',(BASE/'gate.py').read_text())
gate.replace('description','Block000 SOURCE03 changed-source pilot; all540 accepted pairs are copied only.','Eleven repaired original seed blocks; all541 accepted pairs are copied only.',1)
gate.replace('package',OLDPKG,PKG,1);gate.replace('context_sha',OLD_CONTEXT_SHA,CONTEXT_SHA,1)
gate.assignment('TARGET_SOURCE_PINS',{n:r['source_sha256'] for n,r in targets.items()})
gate.assignment('TARGET_ENDPOINTS',{n:r['endpoints'] for n,r in targets.items()})
gate.assignment('TARGET_AUDIT_NAMESPACES',namespaces)
gate.assignment('LANE_TARGETS',{LANE:order})
gate.replace('accepted_count',"c['verified_dependency_count'] == 540","c['verified_dependency_count'] == 541",1)
gate.replace('current_output_prefix',OLD_PREFIX,PREFIX,1)
gate.replace('copy_runname','copy_only_accepted540','copy_only_accepted541',1)
gate.replace('recovery_key','accepted540_recovery=recovery','accepted541_recovery=recovery',1)
gate.replace('preflight_count',"'verified_dependency_count': 540","'verified_dependency_count': 541",1)
gate_delta=gate.finish();gate_pin=put('gate.py',gate.text,role='current_native_controller')
old_nodes={n.name:ast.get_source_segment(gate.before,n) for n in ast.parse(gate.before).body if isinstance(n,ast.FunctionDef)}
new_nodes={n.name:ast.get_source_segment(gate.text,n) for n in ast.parse(gate.text).body if isinstance(n,ast.FunctionDef)}
proof_names=['sha','utc','atomic','query','imports','run','audit_axioms','download_pinned_artifact','verify_input_files','run_targets']
for name in proof_names:check('unchanged_proof_routine:'+name,old_nodes[name]==new_nodes[name])
check('validate_plan_count_only',new_nodes['validate_plan'].replace("c['verified_dependency_count'] == 541","c['verified_dependency_count'] == 540")==old_nodes['validate_plan'])

report=Edit('make_report.py',(BASE/'make_report.py').read_text())
report.replace('lane',"('block000',)",repr((LANE,)),1)
report.replace('output_prefix',OLD_PREFIX,PREFIX,1);report.replace('report_prefix',OLD_REPORT,REPORT,1)
report.replace('package',OLDPKG,PKG,1);report.replace('recovery_filename','accepted540-recovery.json','accepted541-recovery.json',1)
report_delta=report.finish();report_pin=put('make_report.py',report.text,role='current_original_record_reporter')
publisher=Edit('publish_lane.py',(BASE/'publish_lane.py').read_text())
publisher.replace('branch',OLD_BRANCH,BRANCH,1)
publisher.replace('lane',"('block000',)",repr((LANE,)),2)
publisher.replace('report_prefix',OLD_REPORT,REPORT,1)
publisher.replace('description','Record actual Query13 Block000 ground-lookup source03 ','Record actual Query13 seeds001-011 repaired-source ',1)
publisher.replace('output_prefix',OLD_PREFIX,PREFIX,1)
publisher_delta=publisher.finish();publisher_pin=put('publish_lane.py',publisher.text,role='current_original_record_publisher')
controller_delta_pin=put('CONTROLLER_DELTA.json',{'schema':'p196-seeds001-011-controller-delta.v1',
    'files':[gate_delta,report_delta,publisher_delta],'proof_routines_unchanged':proof_names,
    'receipt_validator':{'identity':ident(old_validator),'byte_exact':True},
    'resource_limits_unchanged':{'cpu_seconds':1200,'wall_seconds':1210,'address_space_bytes':8*1024**3,'threads':1},
    'publication_cap32_unchanged':old_c['publication_helper']})

historical_caller_pin=alias({'path':OLDPKG+'/source_pins_block000.json',**ident((BASE/'source_pins_block000.json').read_bytes())},'previous_original_caller_unchanged')
c=copy.deepcopy(old_c)
c.update(schema='p196-query13-seeds001-011-native-plan.v1',branch=BRANCH,parent_commit=PARENT,
    verified_dependency_count=541,lane=LANE,target_order=order,targets=targets,
    target_reachable_project_dependencies=sorted(reached),target_reachable_project_dependency_count=len(reached),
    accepted_context=context_pin,restoration_helper=wrapper_pin,copy_plan=copy_pin,
    controller_sha256=gate_pin['sha256'],modules=copy.deepcopy(ctx['modules']),files=copy.deepcopy(ctx['files']),
    scope='Compile only the eleven returned source repairs for original unstarted Blocks001-011, seeds16-191, and audit their eleven certified endpoints. Copy all541 actual accepted pairs; Block000, composition helper and canonical-zero supplier are excluded from new targets. Preserve all original failed masters and unstarted scopes. No graph/search/formatter invocation or resource increase; Certificate012 assembly remains separate.')
c['historical_block000_target_order']=copy.deepcopy(old_c['target_order'])
c['historical_block000_caller']=historical_caller_pin
c['historical_block000_context']=copy.deepcopy(old_c['accepted_context'])
c['historical_block000_copy_plan']=copy.deepcopy(old_c['copy_plan'])
c['historical_block000_restorer']=copy.deepcopy(old_c['restoration_helper'])
c['source_repair_provenance']={'source_manifest':source_manifest_pin,'original_result':result_pin,'returned_guard':guard_pin,
    'returned_source_review':source_review_pin,
    'formatter_peer':{'blob':'660182be720bbfb9212a175958a631295aa1e206','sha256':'2399472c45ac7c286a26ebb098bf4c8b36fcd76f8a27ad2c46bf3f9ccd7ecb63','bytes':8340},
    'selected_original_blocks':list(range(1,12)),'accepted_targets_excluded':gen['excluded_accepted'],
    'original_block000_intake':block_intake_pin,'original_block000_byte':block_byte_pin,'original_block000_entry':block_entry_pin}
for row in targets.values():
    check('new_source_path_disjoint:'+row['source'],row['source'] not in c['files'])
    c['files'][row['source']]={'sha256':row['source_sha256'],'bytes':row['source_bytes']}
for path,pin in PUBLIC.items():
    if path in c['public_files']:check('old_public_alias_exact:'+path,c['public_files'][path]==pin)
    c['public_files'][path]=pin
check('caller_current_status',c['status']=='PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT')
check('current_counts',len(c['modules'])==541 and len(c['files'])==1273 and len(c['targets'])==11)
for name,pin in old_c['public_files'].items():check('all_old_public_pins:'+name,c['public_files'][name]==pin)
for name in ('base538_context','base538_original_caller','base538_restoration_helper'):
    check('exact_full_delegate_pin:'+name,c[name]==old_c[name])
caller_pin=put('source_pins_'+LANE+'.json',c,public=False,role='current_caller')
ops=[]
for key in list(old_c)+[k for k in c if k not in old_c]:
    if key in old_c and key in c and old_c[key]==c[key]:continue
    if key in ('public_files','modules','files'):
        for sub in list(old_c.get(key,{}))+[k for k in c.get(key,{}) if k not in old_c.get(key,{})]:
            before=old_c.get(key,{}).get(sub);after=c.get(key,{}).get(sub)
            if before!=after:ops.append({'path':[key,sub],'before_present':sub in old_c.get(key,{}),'before':before,'after_present':sub in c.get(key,{}),'after':after})
    else:ops.append({'path':[key],'before_present':key in old_c,'before':old_c.get(key),'after_present':key in c,'after':c.get(key)})
inverse=copy.deepcopy(c)
for op in reversed(ops):
    dst=inverse
    for k in op['path'][:-1]:dst=dst[k]
    if op['before_present']:dst[op['path'][-1]]=op['before']
    else:del dst[op['path'][-1]]
check('caller_exact_object_inverse',inverse==old_c)
pins_delta_pin=put('PINS_DELTA.json',{'schema':'p196-seeds001-011-caller-delta.v1',
    'before':ident((BASE/'source_pins_block000.json').read_bytes()),'after':caller_pin,
    'operations':ops,'object_inverse_exact':True,'original_serialization_untouched':True},public=False)

workflow=Edit('workflow.yml',(BASE/'workflow.yml').read_text())
workflow.replace('current_names','d13-query13-block000-ground-lookups','d13-query13-seeds001-011-repair')
workflow.replace('current_package','d13_query13_block000_ground_lookups','d13_query13_seeds001_011_repair')
workflow.replace('current_lane','lane: block000','lane: '+LANE,1)
workflow.replace('current_caller_digest',ident((BASE/'source_pins_block000.json').read_bytes())['sha256'],caller_pin['sha256'],1)
workflow.replace('report_digest',ident((BASE/'make_report.py').read_bytes())['sha256'],report_pin['sha256'],1)
workflow.replace('publisher_digest',ident((BASE/'publish_lane.py').read_bytes())['sha256'],publisher_pin['sha256'],1)
old_controller_pin=load('baseline/HANDOFF.json')['controls']['CONTROLLER_DELTA.json']
workflow.replace('controller_delta_digest',old_controller_pin['sha256'],controller_delta_pin['sha256'],1)
workflow.replace('current_step_label','Verify only changed-source Block000 ground lookups','Verify eleven original unstarted seed-block repairs',1)
workflow_delta=workflow.finish();workflow_pin=put('workflow.yml',workflow.text,public=False,role='inactive_workflow_template')
active_path='.github/workflows/research-d13-query13-seeds001-011-repair-ci.yml'
STAGED[active_path]={**STAGED[workflow_pin['path']],'path':active_path,'role':'inactive_until_root_branch_activation'}
workflow_delta_pin=put('WORKFLOW_DELTA.json',workflow_delta,public=False,role='exact_workflow_delta')

syntax=[]
for name in ('restore_accepted541.py','gate.py','make_report.py','publish_lane.py'):
    ast.parse((OUT/name).read_text());syntax.append({'file':name,'parser':'Python ast.parse','pass':True,'imports_or_body_executed':False})
import yaml
y=yaml.safe_load(workflow.text)
check('yaml_single_lane',y['jobs']['verify']['strategy']['matrix']['include']==[{'lane':LANE,'pins':caller_pin['sha256']}])
check('yaml_branch',y[True]['push']['branches']==[BRANCH])
check('workflow_direct_hashes',all(v in workflow.text for v in (caller_pin['sha256'],report_pin['sha256'],publisher_pin['sha256'],controller_delta_pin['sha256'])))
syntax.append({'file':'workflow.yml','parser':'yaml.safe_load','pass':True,'body_executed':False})
syntax_pin=put('SYNTAX.json',{'schema':'p196-parse-only-controls.v1','status':'PASS','parses':syntax,'native_calls':0},public=False)
counts={'accepted_modules':541,'accepted_files':1262,'input_files':1273,'reachable_accepted':len(reached),'targets':11,'audits':11,
    'old_public_pins':len(old_c['public_files']),'current_public_pins':len(c['public_files']),'copy_groups':3,'additional_original_pairs':3}
static={'schema':'p196-seeds001-011-static-controls.v1','status':'PASS','counts':counts,'checks':CHECKS,
    'full_receipt_validator':{'identity':ident(old_validator),'byte_exact':True},'unchanged_proof_routines':proof_names,
    'all_old_module_records_and_file_pins_exact':True,'only_new_sources_staged':order,'source_delta_review':source_review_pin,
    'original_failed_helper_master_preserved':copy_plan['groups'][0]['group']['original_master_status'],
    'native_calls':0,'helper_calls':0,'object_content_fetches':0,'object_decodes':0,'formatter_calls':0,'query_calls':0}
static_pin=put('STATIC.json',static,public=False)
builder_pin=put('CONTROL_BUILDER.py',Path(__file__).read_bytes(),public=False,role='inert_metadata_builder')
runtime={'schema':'p196-seeds001-011-native-runtime-index.v1','status':'RUNTIME_FROZEN_NATIVE_NOT_INVOKED',
    'package':PKG,'branch':BRANCH,'lane':LANE,'parent_receipt':PARENT,'parent_tree':PARENT_TREE,
    'target_order':order,'counts':counts,'accepted_context':context_pin,'accepted_closure':closure,
    'controls':{'restorer':wrapper_pin,'gate':gate_pin,'report':report_pin,'publisher':publisher_pin,'caller':caller_pin,'workflow':workflow_pin},
    'deltas':{'wrapper':wrapper_delta_pin,'controller':controller_delta_pin,'caller':pins_delta_pin,'workflow':workflow_delta_pin,'group_adapter':group_delta},
    'source_manifest':source_manifest_pin,'original_result':result_pin,'returned_guard':guard_pin,'returned_source_review':source_review_pin,
    'new_source_pins':source_pins,'new_audit_pins':audit_pins,'original_block000_group':old_group_pin,'adapted_group':group_pin,
    'original_block000_intake':block_intake_pin,'original_block000_byte':block_byte_pin,'original_block000_entry':block_entry_pin,
    'unchanged_base538_caller':c['base538_original_caller'],'unchanged_base538_helper':c['base538_restoration_helper'],
    'publication_helper':c['publication_helper'],'syntax':syntax_pin,'static':static_pin,'builder':builder_pin,
    'current_output_prefix':PREFIX,'original_output_roots':[e['group']['original_output'] for e in copy_plan['groups']],
    'full_original_validator':{'identity':ident(old_validator),'byte_exact':True},
    'native_calls':0,'ref_actions':0,'root_is_sole_activation_owner':True}
runtime_pin=put('RUNTIME_INDEX.json',runtime,public=False)
(ROOT/'publication'/'STAGED_FILES.json').write_bytes(enc(list(STAGED.values())))
(ROOT/'publication'/'SUMMARY.json').write_bytes(enc({'runtime_index':runtime_pin,'counts':counts,'static_checks':len(CHECKS),
    'staged_paths':len(STAGED),'unique_staged_blobs':len({x['blob'] for x in STAGED.values()}),
    'wrapper_groups':len(w.ops),'gate_groups':len(gate.ops),'report_groups':len(report.ops),'publisher_groups':len(publisher.ops),
    'workflow_groups':len(workflow.ops),'caller_field_operations':len(ops),'native_calls':0}))
print(json.dumps(load('publication/SUMMARY.json')))
