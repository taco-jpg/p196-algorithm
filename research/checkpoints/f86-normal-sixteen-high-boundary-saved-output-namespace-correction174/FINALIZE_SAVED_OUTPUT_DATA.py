from pathlib import Path
from decimal import Decimal
import hashlib, json, re, stat, time

root=Path(__file__).resolve().parent
frozen=json.loads((root/'FROZEN_FAILURE_BINDINGS.json').read_text())
failure=Path(frozen['local_packet'])
delta=json.loads((root/'NAMESPACE_EXPECTATION_DELTA.json').read_text())
def pin(path):
    p=Path(path);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for block in iter(lambda:f.read(1048576),b''):s.update(block);g.update(block)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def axiom_reports(path,names):
    text=path.read_text();position=0;out=[]
    for name in names:
        match=re.compile("'"+re.escape(name)+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*").match(text,position)
        assert match is not None,{'log':str(path),'expected':name,'position':position}
        axioms={x.strip() for x in (match.group(1) or '').split(',') if x.strip()}
        assert axioms<={'propext','Classical.choice','Quot.sound'} and 'sorryAx' not in text
        out.append({'name':name,'axioms':sorted(axioms)});position=match.end()
    assert position==len(text),{'log':str(path),'unexpected_tail':text[position:position+200]}
    return out

checks=[]
def need(label,value):
    checks.append({'id':label,'pass':bool(value)})
    if not value:raise AssertionError(label)
def load(name):return json.loads((failure/name).read_text())
start=time.monotonic_ns()
for row in frozen['files']:
    need('frozen_file_'+row['file'],pin(failure/row['file'])=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']})
report=load('LEAN_VERIFICATION.json');inputs=load('INPUT_BINDINGS.json');history=load('PRIOR_ATTEMPT_HISTORY.json')
authority=load('PRELAUNCH_AUTHORITY.json');publication=load('PRELAUNCH_PUBLICATION.json');encoding=load('OBJECT_ENCODING.json')
need('original_wrapper_failure_retained',report['status']=='WRAPPER_FAILED' and report['wrapper_error']['type']=='AssertionError')
need('exact_original_debit',report['current_charge_seconds']==report['all_component_seconds']=='155.096689046')
need('three_commands_and_no_more',report['native_processes_started']==3 and len(report['stages'])==3 and report['accepted_parent_stages_rerun']==0)
need('all_three_actual_zero_exit',all(x['returncode']==0 and not x['timed_out'] for x in report['stages']))
need('correct_stage_order',[x['stage'] for x in report['stages']]==['compile','official_replay','literal_audit'])
need('saved_charges_sum',sum(Decimal(x['seconds']) for x in report['stages'])==Decimal('155.096689046'))
need('exact_parent_history',history['prior_consumed_seconds']=='0' and history['parent_all_component_seconds_separate']=='87.721599706' and history['parent_failed_seconds_included']=='24.043558645' and not history['cost_reset'])
module='NormalSixteenMatchedReturnHighBoundary'; runtime=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
obj=Path(inputs['sources']['source']['path']).parent.parent/'objects'/(module+'.olean')
expected_commands=[
[str(runtime/'lean4/bin/lean'),*flags,'-o',str(obj),module+'.lean'],
[str(runtime/'checker/.lake/build/bin/lean4checker'),module],
[str(runtime/'lean4/bin/lean'),*flags,module+'Audit.lean']]
need('three_exact_commands',[x['command'] for x in report['stages']]==expected_commands)
expected_resources={'affinity':[2],'cpu':[60,60],'file_bytes':[67108864,67108864],'memory':[8589934592,8589934592],'stack':[67108864,67108864]}
for index,label in enumerate(['01_compile','02_official_replay','03_literal_audit']):
    need('resources_'+label,load(label+'.resource.json')==expected_resources)
    need('complete_log_binding_'+label,pin(failure/(label+'.log'))==report['stages'][index]['log_binding'])
    if index<2:need('saved_resource_binding_'+label,pin(failure/(label+'.resource.json'))==report['stages'][index]['resource_binding'])
need('official_replay_empty',(failure/'02_official_replay.log').read_bytes()==b'')
source=(failure/('source/'+module+'.lean')).read_text()
audit=(failure/('source/'+module+'Audit.lean')).read_text()
source_namespaces=re.findall(r'^namespace ([A-Za-z0-9_.]+)$',source,re.M)
audit_namespaces=re.findall(r'^namespace ([A-Za-z0-9_.]+)$',audit,re.M)
need('source_declared_namespace',source_namespaces==['P196.Research.'+module])
need('actual_frozen_audit_namespace',audit_namespaces==[delta['actual_frozen_audit_namespace']])
source_names=re.findall(r'^#print axioms ([A-Za-z0-9_]+)$',source,re.M)
audit_names=re.findall(r'^#print axioms ([A-Za-z0-9_]+)$',audit,re.M)
need('same_four_literal_names',len(source_names)==4 and audit_names==['literal_'+x for x in source_names])
need('old_expected_namespace_evidence',delta['before']==[delta['old_expected_namespace']+'.'+x for x in audit_names] and delta['before'][0] in report['wrapper_error']['message'])
need('exact_new_namespace_only',delta['after']==[audit_namespaces[0]+'.'+x for x in audit_names])
source_queries=axiom_reports(failure/'01_compile.log',[source_namespaces[0]+'.'+x for x in source_names])
audit_queries=axiom_reports(failure/'03_literal_audit.log',delta['after'])
need('eight_whole_string_axiom_reports',len(source_queries)==4 and len(audit_queries)==4)
need('same_generated_object',pin(obj)==encoding['raw_object']==report['generated_objects'][module]==report['stages'][0]['object']==report['stages'][1]['object'])
need('audit_same_object_present',report['stages'][2]['object_exists'] is True)
need('original_audit_partial_fields_honest','wait_seconds' not in report['stages'][2] and 'child_cpu_delta' not in report['stages'][2])
need('original_collector_control_flow',(failure/'verify_three_stages.py').read_text().index("post=check_static();check_generated();query_results=[]") < (failure/'verify_three_stages.py').read_text().index("else:query_results=axiom_reports(log,queries)"))
need('current_input_counts',len(inputs['objects'])==69 and len(inputs['runtime_and_standard'])==1476 and len(inputs['sources'])==2)
for row in inputs['objects']:
    if pin(row['path'])!=row['binding'] or stat.S_IMODE(Path(row['path']).stat().st_mode)!=row['permissions']:raise AssertionError('current object '+row['module'])
for row in inputs['runtime_and_standard']:
    if pin(row['path'])!={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']} or stat.S_IMODE(Path(row['path']).stat().st_mode)!=row['permissions']:raise AssertionError('current runtime '+row['path'])
for row in inputs['sources'].values():
    if pin(row['path'])!=row['binding'] or stat.S_IMODE(Path(row['path']).stat().st_mode)!=row['permissions']:raise AssertionError('current source '+row['path'])
need('current_post_failure_physical_pins',True)
need('same_frozen_source_and_audit',pin(failure/('source/'+module+'.lean'))==inputs['sources']['source']['binding'] and pin(failure/('source/'+module+'Audit.lean'))==inputs['sources']['audit']['binding'])
need('original_enabled_authority_bound',pin(failure/'PRELAUNCH_AUTHORITY.json')==publication['authority'] and authority['source_commit']=='89dd5cd6949341b5c2deb294e0caebb3b8405515')
audit_stage=report['stages'][2]
audit_launch_to_return=(Decimal(audit_stage['wait_end']['monotonic_ns'])-Decimal(audit_stage['launch_end']['monotonic_ns']))/Decimal(1000000000)
need('audit_return_within_child_wait_bound',audit_launch_to_return<Decimal(60))
need('original_report_not_modified',pin(failure/'LEAN_VERIFICATION.json')==frozen['original_report'])
out={'schema':1,'status':'PASS_SAVED_DATA_NAMESPACE_CORRECTION_PENDING_ROOT_ACCEPTANCE','checks':checks,'passed':len(checks),'failed':0,
     'original_failure':frozen['candidate'],'original_readback':frozen['readback'],'original_wrapper_status':'WRAPPER_FAILED',
     'source':inputs['sources']['source']['binding'],'audit':inputs['sources']['audit']['binding'],
     'corrected_expected_audit_names':delta['after'],'source_axiom_reports':source_queries,'audit_axiom_reports':audit_queries,
     'all_three_actual_commands_rc0':True,'same_object':encoding['raw_object'],'official_replay_empty':True,
     'physical_post_failure_check':{'objects':69,'standard_objects':1471,'runtime_files':5,'sources':2,'exact_bytes_and_permissions':True},
     'audit_stage_prior_postcheck':{'evidence':'Exact executed controller reached axiom_reports after check_static and check_generated returned','original_complete_postcheck_record_saved':False,'current_independent_post_failure_check':True},
     'audit_metrics':{'wait_seconds':None,'child_cpu_delta':None,'launch_end_to_return_upper_bound_seconds':str(audit_launch_to_return),'qualification':'wait_start and child CPU deltas were not persisted before collector failure; no values reconstructed'},
     'current_component_charge_seconds':'155.096689046','parent_total_separate_seconds':'87.721599706','parent_failure_included_seconds':'24.043558645',
     'cost_reset':False,'source_edits':0,'audit_edits':0,'controller_executions':0,'native_reruns':0,'new_object_compilation':False,'root_acceptance_pending':True,'native_acceptance':False,
     'data_finalization_elapsed_seconds':str(Decimal(time.monotonic_ns()-start)/Decimal(1000000000)),'P196':'UNDECIDED'}
(root/'SAVED_OUTPUT_DATA_REPORT.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'status':out['status'],'passed':out['passed'],'failed':0,'native_reruns':0,'original_debit':out['current_component_charge_seconds']}))
