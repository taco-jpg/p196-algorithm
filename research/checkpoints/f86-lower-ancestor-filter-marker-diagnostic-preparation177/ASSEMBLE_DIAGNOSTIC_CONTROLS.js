
return function build(files,H,marked,plan,closedText,closedComplete){
const clone=x=>JSON.parse(JSON.stringify(x)), j=x=>JSON.stringify(x,null,2)+'\n';
const priorRunner=files['verify_three_stages.py'];let runner=priorRunner;const edits=[];
function replace(label,from,to,count=1){const found=runner.split(from).length-1;if(found!==count)throw Error(label+': '+found+' != '+count);runner=runner.split(from).join(to);edits.push({label,from,to,count});}
const diagnosticDir='/workspace/scratch/uniform-ancestor-filter-marker-diagnostic177';
const acceptedDir='/workspace/scratch/uniform-lower-ancestor-filter-scalar-retry175/objects';
replace('load frozen marker plan', "publication=json.loads((root/'PRELAUNCH_PUBLICATION.json').read_text())", "publication=json.loads((root/'PRELAUNCH_PUBLICATION.json').read_text())\nmarker_plan=json.loads((root/'MARKER_PLAN.json').read_text())");
replace('three source bindings and exact marker inverse', "    assert len(inputs['objects'])==65 and len(inputs['runtime_and_standard'])==1476 and len(inputs['sources'])==2",
"    assert len(inputs['objects'])==65 and len(inputs['runtime_and_standard'])==1476 and len(inputs['sources'])==3\n    effective=Path(inputs['sources']['consumer_source']['path']).read_text()\n    stripped=effective\n    assert marker_plan['marker_count']==30 and marker_plan['declaration_count']==14\n    for m in reversed(marker_plan['markers']):\n        assert stripped.count(m['text'])==1\n        stripped=stripped.replace(m['text'],'',1)\n    assert stripped==Path(inputs['sources']['canonical_source']['path']).read_text()\n    assert pin(inputs['sources']['consumer_source']['path'])==marker_plan['instrumented']\n    assert pin(inputs['sources']['canonical_source']['path'])==marker_plan['canonical']");
replace('static source count', "'source_files':2,'exact':True", "'source_files':3,'exact':True,'whole_marker_stripping_inverse':True");
replace('diagnostic-only report object inventory', "report['generated_objects']", "report['diagnostic_objects']", 3);
replace('diagnostic-only initial object inventory', "'generated_objects':{},'stages':[]", "'diagnostic_objects':{},'stages':[]");
replace('read bounded last marker', "\nassert authority['native_enabled'] is True",
"\ndef marker_observation():\n    p=source/marker_plan['marker_file']\n    if not p.exists():return None\n    assert p.stat().st_size<4096\n    body=p.read_text()\n    matches=[m for m in marker_plan['markers'] if body==str(m['index']).zfill(3)+' '+m['label']]\n    result={'path':str(p),'binding':pin(p),'body':body,'mtime_ns':p.stat().st_mtime_ns,\n            'interpretation':'Last completed file marker only; timeout cause and proof hotspot remain unestablished.'}\n    if len(matches)==1:\n        m=matches[0];result.update({'index':m['index'],'label':m['label'],'original_line':m['original_line'],'complete_marker':True})\n    else:result.update({'index':None,'complete_marker':False,'qualification':'Partial or unexpected marker bytes preserved; no declaration completion inferred.'})\n    return result\n\nassert authority['native_enabled'] is True");
replace('one diagnostic grant only', "assert authority['new_processes_allowed']==3 and authority['limits']==limits",
"assert authority['new_processes_allowed']==1 and authority['limits']==limits\nassert authority['diagnostic_only'] is True and authority['diagnostic_object_admission'] is False\nassert authority['accepted_parent_reruns_allowed']==0 and authority['downstream_launches_allowed']==0\nassert authority['prior_consumed_seconds']=='903.08337844199588' and authority['prior_comparable_native_seconds']=='624.59803014299588'");
replace('bind diagnostic evidence controls',
"                    ('failed_ancestor_report','reference/FAILED_ANCESTOR_NATIVE_REPORT.json')]:",
"                    ('failed_ancestor_report','reference/FAILED_ANCESTOR_NATIVE_REPORT.json'),\n                    ('closed_timeout_report','reference/CLOSED_TIMEOUT_REPORT.json'),('closed_timeout_binding','reference/CLOSED_TIMEOUT_PUBLICATION.json'),\n                    ('marker_plan','MARKER_PLAN.json'),('runner_delta','RUNNER_EXACT_DELTA.json')]:");
replace('fresh diagnostic output and marker paths', "assert not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists()",
"assert not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists()\nassert not (source/marker_plan['marker_file']).exists()\nassert objects.is_dir() and not any(objects.rglob('*.olean'))\nassert not (root/'01_compile.log').exists() and not (root/'01_compile.resource.json').exists()");
replace('unchanged accepted objects separate from diagnostic output',
"assert inputs['search_path']=={\n    'LEAN_PATH':str(objects)+':'+str(runtime/'lean4/lib/lean'),",
"accepted_objects=Path('/workspace/scratch/uniform-lower-ancestor-filter-scalar-retry175/objects')\nassert all(Path(x['path'])==accepted_objects/x['relative_path'] for x in inputs['objects'])\nassert inputs['search_path']=={\n    'LEAN_PATH':str(objects)+':'+str(accepted_objects)+':'+str(runtime/'lean4/lib/lean'),");
replace('current full cost retained', "assert prior==Decimal('832.00232754599588') and prior_native==Decimal('564.53848449399588') and history['cost_reset'] is False",
"assert prior==Decimal('903.08337844199588') and prior_native==Decimal('624.59803014299588') and history['cost_reset'] is False");
replace('old failed proof report remains historical',
"assert failed_ancestor['full_history_cost_lower_bound_seconds']==str(prior)\nassert failed_ancestor['comparable_native_history_seconds']==str(prior_native)",
"assert failed_ancestor['full_history_cost_lower_bound_seconds']=='832.00232754599588'\nassert failed_ancestor['comparable_native_history_seconds']=='564.53848449399588'");
replace('old genuine source-review costs remain historical',
"assert source_review['prior_failure_full_seconds']==str(prior) and source_review['prior_failure_native_seconds']==str(prior_native)",
"assert source_review['prior_failure_full_seconds']=='832.00232754599588' and source_review['prior_failure_native_seconds']=='564.53848449399588'\nclosed_timeout=json.loads((root/'reference/CLOSED_TIMEOUT_REPORT.json').read_text())\nclosed_binding=json.loads((root/'reference/CLOSED_TIMEOUT_PUBLICATION.json').read_text())\nassert closed_binding['candidate']['commit']=='a8f3f2c17c7d3b17d783c016754ded4bdfde8f0e'\nassert closed_binding['readback']['commit']=='5d04e60e7e5a52b38fea6ae8438759d63e0f31c6'\nassert history['last_timed_out_ancestor_filter']['report_binding']==pin(root/'reference/CLOSED_TIMEOUT_REPORT.json')\nassert closed_timeout['status']=='FAILED' and closed_timeout['generated_objects']=={}\nassert closed_timeout['source_commit']==inputs['source_commit']\nassert closed_timeout['sources']['consumer_source']['binding']==marker_plan['canonical']\nassert closed_timeout['sources']['consumer_audit']['binding']==inputs['sources']['consumer_audit']['binding']\nassert closed_timeout['native_processes_started']==1 and len(closed_timeout['stages'])==1\nclosed_stage=closed_timeout['stages'][0]\nassert closed_stage['stage']=='compile' and closed_stage['returncode']==-9 and closed_stage['timed_out'] is True and closed_stage['object'] is None\nassert closed_timeout['full_history_cost_lower_bound_seconds']==str(prior)\nassert closed_timeout['comparable_native_history_seconds']==str(prior_native)\nassert closed_timeout['current_full_wrapper_seconds']=='71.081050896'\nassert history['last_timed_out_ancestor_filter']['full_wrapper_seconds']==closed_timeout['current_full_wrapper_seconds']\nassert history['last_timed_out_ancestor_filter']['source_error_observed'] is False\nassert history['last_timed_out_ancestor_filter']['cause']=='UNESTABLISHED'");
replace('one planned diagnostic stage', "'target_count':1,'planned_stages':3,", "'target_count':1,'planned_stages':1,");
replace('explicit diagnostic-only report', "    'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'}",
"    'full_original196_endpoint_compiled':False,'P196':'UNDECIDED',\n    'diagnostic_only':True,'diagnostic_object_acceptance':False,'replay_executions':0,'audit_executions':0,\n    'downstream_launches':0,'marker_plan':pin(root/'MARKER_PLAN.json'),'canonical_source':marker_plan['canonical'],\n    'instrumented_source':marker_plan['instrumented'],'timeout_cause':'UNESTABLISHED','proof_hotspot':'UNESTABLISHED'}");
replace('only diagnostic compile command',
"stages=[]\nfor index,target in enumerate(targets):\n    module=target['module'];offset=index*3\n    stages.extend([\n      (str(offset+1).zfill(2)+'_compile',module,'compile',\n       [str(lean),*flags,'-o',str(objects/(module+'.olean')),inputs['sources'][target['source_key']]['relative_path']],target['source_queries']),\n      (str(offset+2).zfill(2)+'_official_replay',module,'official_replay',[str(checker),module],[]),\n      (str(offset+3).zfill(2)+'_literal_audit',module,'literal_audit',\n       [str(lean),*flags,inputs['sources'][target['audit_key']]['relative_path']],target['audit_queries'])])\nassert len(stages)==3",
"target=targets[0];module=target['module']\nstages=[('01_compile',module,'compile',\n    [str(lean),*flags,'-o',str(objects/(module+'.olean')),inputs['sources'][target['source_key']]['relative_path']],target['source_queries'])]\nassert len(stages)==1");
replace('preserve marker observation after any child return', 
"        object_path=objects/(name.replace('.','/')+'.olean');object_binding=pin(object_path) if object_path.exists() else None",
"        object_path=objects/(name.replace('.','/')+'.olean');object_binding=pin(object_path) if object_path.exists() else None\n        observed=marker_observation();report['last_marker']=observed\n        next_index=observed['index']+1 if observed and observed['complete_marker'] else None\n        report['next_marker']=marker_plan['markers'][next_index]['label'] if next_index is not None and next_index<len(marker_plan['markers']) else None");
replace('diagnostic compile validates all original queries without admission',
"            if kind=='compile':assert object_binding is not None;report['diagnostic_objects'][name]=object_binding\n            else:assert object_binding==report['diagnostic_objects'][name]\n            if kind=='official_replay':assert log.read_bytes()==b''\n            else:query_results=axiom_reports(log,queries)",
"            assert kind=='compile' and object_binding is not None\n            report['diagnostic_objects'][name]=object_binding\n            assert observed and observed['complete_marker'] and observed['index']==29\n            query_results=axiom_reports(log,queries)");
replace('diagnostic success has no component acceptance',
"        if kind=='literal_audit':report['components'][name]={'status':'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','object':object_binding}\n        save();print(json.dumps(record),flush=True)\n    else:\n        report['status']='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT';save()",
"        save();print(json.dumps(record),flush=True)\n    else:\n        report['status']='DIAGNOSTIC_COMPILE_COMPLETE_NOT_ADMITTED';save()");
replace('marker capture survives wrapper exception',
"    report['current_charge_seconds']=str(current_charge);update_costs()\n    report['status']='WRAPPER_FAILED';",
"    try:report['last_marker']=marker_observation()\n    except BaseException as marker_error:report['marker_capture_error']={'type':type(marker_error).__name__,'message':str(marker_error)}\n    report['current_charge_seconds']=str(current_charge);update_costs()\n    report['status']='WRAPPER_FAILED';");
replace('exit success is diagnostic only',
"raise SystemExit(0 if report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' else 1)",
"raise SystemExit(0 if report['status']=='DIAGNOSTIC_COMPILE_COMPLETE_NOT_ADMITTED' else 1)");
let inverse=runner;for(const e of [...edits].reverse()){if(inverse.split(e.to).length-1!==e.count)throw Error('inverse '+e.label);inverse=inverse.split(e.to).join(e.from);}if(inverse!==priorRunner)throw Error('whole inverse');
const inputs=clone(JSON.parse(files['INPUT_BINDINGS.json']));
inputs.status='DISABLED_SINGLE_MARKER_COMPILE_DIAGNOSTIC_INPUTS';
inputs.sources.consumer_source.path=diagnosticDir+'/source/LowerLongExitAncestorFilter.lean';
inputs.sources.consumer_source.binding=H.fingerprint(marked);
inputs.sources.consumer_source.immutable_candidate_path=null;
inputs.sources.consumer_source.qualification='Diagnostic marker copy; stripping all30 exact insertions recovers the immutable canonical source.';
inputs.sources.consumer_audit.path=diagnosticDir+'/source/LowerLongExitAncestorFilterAudit.lean';
inputs.sources.canonical_source={path:diagnosticDir+'/reference/LowerLongExitAncestorFilter.lean',relative_path:'../reference/LowerLongExitAncestorFilter.lean',binding:plan.canonical,permissions:420,immutable_candidate_path:'LowerLongExitAncestorFilter.lean'};
inputs.search_path.LEAN_PATH=diagnosticDir+'/objects:'+acceptedDir+':/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean';
inputs.diagnostic={marker_count:30,declaration_count:14,canonical_source_commit:inputs.source_commit,effective_source_is_canonical:false,whole_stripping_inverse:true,diagnostic_object_admission:false,replay_stages:0,audit_stages:0,downstream_stages:0};
const closed=JSON.parse(closedText),hist=clone(JSON.parse(files['PRIOR_ATTEMPT_HISTORY.json']));
hist.historical_previous_scope=hist.scope;
hist.scope='Lower carry-ports history; one disabled declaration-marker diagnostic of the exact repaired AncestorFilter after the closed fence2 timeout. No accepted stage repeats.';
hist.prior_native_attempts+=1;
hist.prior_comparable_native_seconds=closed.comparable_native_history_seconds;
hist.prior_full_history_lower_bound_seconds=closed.full_history_cost_lower_bound_seconds;
hist.last_timed_out_ancestor_filter={commit:closedComplete.candidate.commit,readback:closedComplete.readback.commit,session:39477,status:closed.status,source_commit:closed.source_commit,report_binding:H.fingerprint(closedText),full_wrapper_seconds:closed.current_full_wrapper_seconds,comparable_native_seconds:closed.current_comparable_native_seconds,stage:closed.stages[0],generated_objects:{},replay_started:false,audit_started:false,source_error_observed:false,cause:'UNESTABLISHED',hotspot:'UNESTABLISHED'};
const authority=clone(JSON.parse(files['PRELAUNCH_AUTHORITY.json']));
authority.native_enabled=false;authority.approved_preparation_commit=null;authority.new_processes_allowed=1;authority.root_review_complete=false;
authority.status='DISABLED_PENDING_CURRENT_ROOT_DIAGNOSTIC_REVIEW_AND_GRANT';
authority.qualification='Historical exact fence2 task snapshot only; current live authority and complete prelaunch readback are required before one diagnostic process. Prior one-attempt grant is consumed.';
authority.prior_consumed_seconds=hist.prior_full_history_lower_bound_seconds;
authority.prior_comparable_native_seconds=hist.prior_comparable_native_seconds;
authority.diagnostic_only=true;authority.downstream_launches_allowed=0;
authority.closed_timeout_commit=closedComplete.candidate.commit;authority.closed_timeout_readback=closedComplete.readback.commit;
const control={schema:1,status:'PENDING_CURRENT_ROOT_DIAGNOSTIC_REVIEW',approved_preparation_commit:null,native_enabled:false,source_review_reused:'77c6bbb11c641b546ecae3805bae434343f09dbd',current_control_approval:false};
return {runner,edits,inputs,hist,authority,control,inverse:{schema:1,baseline_commit:'b450e7dfe447a0b2debfaa5f591c377e3e39b806',baseline_file:'verify_three_stages.py',baseline:H.fingerprint(priorRunner),current:H.fingerprint(runner),groups:edits,whole_inverse_exact:true,unchanged_limits:true,unchanged_stage_engine:true,accepted_stages_repeated:0},dir:diagnosticDir};
}
