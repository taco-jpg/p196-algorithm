/* Pure DATA only. No source/controller/helper/model/native execution. */
function verifySeventeenth57Gate(input,H) {
  const {files,rows,binary}=input;
  const checks=[];
  function ck(id,ok){checks.push({id,passed:!!ok});}
  const J=n=>JSON.parse(files[n]);
  const eq=(a,b)=>H.canon(a)===H.canon(b);
  const required='PASS_SEVENTEENTH_NORMALIZATION57_SOURCE_CONTROL_REVIEW_INACTIVE';
  const scope={accepted_inputs:57,new_modules:1,new_endpoints:1,native_stages:3};
  const target='P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport';
  const first='P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport';
  const pins=J('gate_pins.json'),req=J('CONTROL_REVIEW_REQUIREMENTS.json');
  const manifest=J('PACKET_MANIFEST.json'),recipe=J('AUTHOR_DATA_INPUT_RECIPE.json');
  const actual=new Map(rows.map(r=>[r.path,r]));
  ck('unique_actual_current_rows',actual.size===rows.length);
  ck('current_counts',rows.length===manifest.total_files&&rows.length===req.current_file_count&&Object.keys(pins.files).length===rows.length-1&&req.immutable_approval_count===rows.length-2);
  ck('actual_order',eq(rows.map(r=>r.path),rows.map(r=>r.path).slice().sort()));
  ck('recipe_order',eq(Object.keys(files),[...recipe.paths,recipe.self_file]));
  for(const [i,r] of rows.entries()){
    ck('row_safe_'+i,typeof r.path==='string'&&!r.path.startsWith('/')&&!r.path.split('/').some(x=>!x||x==='.'||x==='..')&&r.mode==='100644'&&/^[a-f0-9]{40}$/.test(r.git_blob_sha1)&&/^[a-f0-9]{64}$/.test(r.sha256)&&Number.isSafeInteger(r.bytes)&&r.bytes>=0);
    ck('operative_pin_'+i,r.path==='gate_pins.json'||pins.files[r.path]===r.sha256);
  }
  for(const [i,n] of [...recipe.paths,recipe.self_file].entries()){
    const r=actual.get(n),p=H.fingerprint(files[n]);
    ck('whole_text_'+i,!!r&&p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob_sha1===r.git_blob_sha1);
  }
  ck('all_pin_paths',eq(Object.keys(pins.files).sort(),rows.filter(r=>r.path!=='gate_pins.json').map(r=>r.path)));
  ck('pending_controls',pins.enabled===false&&J('INDEPENDENT_CONTROL_REVIEW.json').status==='PENDING_INDEPENDENT_CURRENT_CONTROLS');
  ck('scope',eq(pins.new_scope,scope)&&eq(req.approved_scope,scope));
  ck('resources',eq(pins.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
  ck('exact_review_descriptor',eq(pins.control_review,{file:'INDEPENDENT_CONTROL_REVIEW.json',sha256:pins.files['INDEPENDENT_CONTROL_REVIEW.json']}));
  ck('exact_closure_descriptor',eq(pins.closure,{file:'accepted_imports.json',sha256:pins.files['accepted_imports.json'],expected_import_count:57}));
  ck('unactivated_route',pins.proposed_branch==='research/f86-seventeenth-normalization-native-20261225'&&pins.proposed_workflow==='.github/workflows/research-f86-seventeenth-normalization-native-20261225.yml'&&pins.activation_blockers.length===3);
  const claim=J('ACTUAL_NATIVE_CLAIM.json').task;
  ck('actual_complete_claim',eq(claim,{taskId:'p196-r64-seventeenth-normalization-native-57-1-1',agentNumber:64,owner:'bowen',fence:1,expiresAt:1798336768453,status:'active',resultEventId:null,updatedAt:1798335868453}));
  ck('claim_issuance_not_live_assertion',J('ACTUAL_NATIVE_CLAIM.json').snapshot_is_not_a_live_lease_claim===true&&J('CLAIM_HISTORY.json').earlier_full_task_response_available===false);
  ck('root_only_finalization',J('FINALIZATION_CONTRACT.json').root_only_dispatch_and_intake===true&&J('FINALIZATION_CONTRACT.json').current_control_review===null&&J('FINALIZATION_CONTRACT.json').required_control_status===required);
  const baseline=J('BASELINE56_PRESERVATION.json'),oldpins=J('original56/gate_pins.json'),oldreview=J('original56/INDEPENDENT_CONTROL_REVIEW.json');
  ck('actual_failed_baseline',baseline.head==='b496fe94715f2c634f7a104bd5d25d176bedacca'&&baseline.packet_tree==='e694a9ca9a2a14988834b67282f8b28526b5eadd'&&baseline.rows.length===2813&&baseline.actual_original_outcome==='FAILED_AFTER_FIRST_TARGET_SUCCESS');
  ck('exact_baseline_raw_tree',H.buildGitTree(baseline.rows)==='e694a9ca9a2a14988834b67282f8b28526b5eadd');
  ck('baseline_pins',H.fingerprint(files['original56/gate_pins.json']).sha256==='8ffba23d90687b311c6ef2f8695b5d63687eb8d4c69250748267dcc45cf12ce7');
  ck('genuine_baseline_controls',oldreview.status==='PASS_FOURTEEN_THREE_FIFTEENTH_SEVENTEENTH56_SOURCE_CONTROL_REVIEW_INACTIVE'&&H.fingerprint(files['original56/INDEPENDENT_CONTROL_REVIEW.json']).sha256==='d3092cf33b20f4ec4c0701c3cd7d4147b1c7c3efeb615836ac97ab86a5a250f5');
  ck('old_genuine_immutable_map',eq(oldreview.approved_immutable_input_sha256,Object.fromEntries(Object.entries(oldpins.files).filter(([n])=>n!=='INDEPENDENT_CONTROL_REVIEW.json'))));
  for(const [i,r] of baseline.rows.entries()){
    const now=actual.get('original56/'+r.path);
    ck('exact_original56_graft_'+i,!!now&&['mode','bytes','sha256','git_blob_sha1'].every(k=>now[k]===r[k]));
    ck('exact_original56_pin_'+i,r.path==='gate_pins.json'||oldpins.files[r.path]===r.sha256);
  }
  const code=req.code_files;
  ck('eight_code_rows',code.length===8&&new Set(code).size===8);
  for(const [i,n] of code.entries())ck('whole_code_'+i,H.fingerprint(files[n]).sha256===pins.files[n]&&req.approved_code_sha256[n]===pins.files[n]);
  ck('same_runtime_manifest',files['runtime_manifest.json']===files['original56/runtime_manifest.json']&&eq(pins.runtime,oldpins.runtime));
  for(const n of ['runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py'])ck('same_helper_'+n,files[n]===files['original56/'+n]);
  function reverseDelta(name,current,base){
    const d=J(name);let v=files[base];
    ck(name+'_before',eq(H.fingerprint(v),d.before));
    for(const [i,g] of d.groups.entries()){
      ck(name+'_forward_occurrence_'+i,v.split(g.before).length-1===g.count);
      v=v.split(g.before).join(g.after);
    }
    ck(name+'_whole_forward',v===files[current]&&eq(H.fingerprint(v),d.after));
    for(const [i,g] of d.groups.slice().reverse().entries()){
      ck(name+'_inverse_occurrence_'+i,v.split(g.after).length-1===g.count);
      v=v.split(g.after).join(g.before);
    }
    ck(name+'_whole_inverse',v===files[base]);
  }
  reverseDelta('CONTROLLER_DELTA.json','run_gate.py','original56/run_gate.py');
  reverseDelta('WORKFLOW_DELTA.json','WORKFLOW.yml','original56/WORKFLOW.yml');
  const c=files['run_gate.py'],w=files['WORKFLOW.yml'];
  const native=c.slice(c.indexOf('        def stage('),c.indexOf('        need(len(record["targets"])'));
  ck('native3921_exact',H.fingerprint(native).bytes===3921&&H.fingerprint(native).sha256==='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4');
  ck('strict_task_and_scope_literals',c.includes("TASK = 'p196-r64-seventeenth-normalization-native-57-1-1'")&&c.includes('claim["fence"] == 1')&&c.includes('pins["native_task_fence"] == 1')&&c.includes('len(targets) == 1')&&c.includes('len(endpoints) == 1'));
  ck('three_stage_terminal_guard',c.includes('len(record["stages"]) == 3')&&c.includes('record["native_processes_started"] == 3')&&c.includes('len(objects) == 1'));
  ck('accepted_prefix_no_native_target',pins.targets.length===1&&pins.targets[0].module===target&&pins.targets[0].source_imports.length===1&&pins.targets[0].source_imports[0]===first);
  ck('no_prior_main_or_preflight_call',c.includes('return baseline.validate_original_authority(prior,prior_pins,helper,restore)')&&!c.includes('baseline.main(')&&!c.includes('baseline.preflight('));
  const configs=J('CONFIG_DELTA.json');
  function lines(s){return s.match(/[^\n]*\n|[^\n]+$/g)||[];}
  for(const [i,g] of configs.groups.entries()){
    let before=files[g.baseline_file],after=files[g.path],x=lines(before);
    ck('config_before_'+i,eq(H.fingerprint(before),g.before)&&eq(H.fingerprint(after),g.after));
    for(const [j,d] of g.changes.slice().reverse().entries()){
      ck('config_forward_span_'+i+'_'+j,x.slice(d.old_start_line,d.old_end_line).join('')===d.before);
      x.splice(d.old_start_line,d.old_end_line-d.old_start_line,...lines(d.after));
    }
    ck('config_forward_'+i,x.join('')===after);x=lines(after);
    for(const [j,d] of g.changes.slice().reverse().entries()){
      ck('config_inverse_span_'+i+'_'+j,x.slice(d.new_start_line,d.new_end_line).join('')===d.after);
      x.splice(d.new_start_line,d.new_end_line-d.new_start_line,...lines(d.before));
    }
    ck('config_inverse_'+i,x.join('')===before);
  }
  const sourceBinding=J('SOURCE_CURRENT_BINDINGS.json'),allgrafts=J('AUTHOR_INPUT_BINDINGS.json').source_review_and_admission_grafts;
  ck('source_root_grafts_three',sourceBinding.grafts.length===3&&sourceBinding.grafts.map(g=>g.file_count).join(',')==='15,31,4');
  for(const [i,g] of allgrafts.entries()){
    ck('graft_actual_tree_'+i,H.buildGitTree(g.rows)===g.packet_tree&&g.rows.length===g.file_count);
    for(const [j,r] of g.rows.entries()){
      const p=actual.get(g.prefix+'/'+r.path);
      ck('graft_identity_'+i+'_'+j,!!p&&['mode','bytes','sha256','git_blob_sha1'].every(k=>p[k]===r[k]));
    }
  }
  const a=J('accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json'),sr=J('source_review/INDEPENDENT_SOURCE_REVIEW.json'),sb=J('source_review/INDEPENDENT_BINDINGS.json'),ra=J('root_source_authentication/ROOT_SOURCE_AUTHENTICATION.json');
  ck('admission_whole_identity',H.fingerprint(files['accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json']).sha256==='ac601c6424e01a5a3e5803c2a89404be145e5d1d71e068d423c8e2a010976bd1');
  ck('prefix_native_accepted_only',a.status==='GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION'&&a.accepted_modules===1&&a.accepted_endpoints===1&&a.accepted_inputs_before===56&&a.branch_closure_count_after===57&&a.targets.length===1&&a.targets[0].module===first);
  const prefixRow=a.targets[0];
  const oldPredicate=r=>r.original_binders===17&&r.original_premises===14&&r.conclusion_implications===5&&r.additional_public_premises===0;
  const exactPredicate=r=>r.original_binders===17&&r.original_premises===14&&r.conclusion_implications===5&&Array.isArray(r.additional_public_premises)&&r.additional_public_premises.length===0;
  ck('actual_admission_empty_list_schema',Array.isArray(prefixRow.additional_public_premises)&&prefixRow.additional_public_premises.length===0);
  ck('old_scalar_guard_rejected_actual_authority',oldPredicate(prefixRow)===false);
  ck('corrected_guard_accepts_actual_authority',exactPredicate(prefixRow)===true);
  for(const [i,value] of [0,false,null,{},[0],'[]','',true].entries())ck('exact_schema_rejects_wrong_type_or_nonempty_'+i,exactPredicate({...prefixRow,additional_public_premises:value})===false);
  ck('corrected_count_guards_still_strict',!exactPredicate({...prefixRow,original_binders:16})&&!exactPredicate({...prefixRow,original_premises:13})&&!exactPredicate({...prefixRow,conclusion_implications:4}));
  const schemaDelta=J('ADMISSION_SCHEMA_GUARD_DELTA.json'),priorController=files['history/401e6_schema_mismatch/run_gate.py'];
  ck('schema_exact_controller_forward',schemaDelta.groups.length===1&&priorController.split(schemaDelta.groups[0].before).length-1===1&&priorController.replace(schemaDelta.groups[0].before,schemaDelta.groups[0].after)===c);
  ck('schema_exact_controller_inverse',c.split(schemaDelta.groups[0].after).length-1===1&&c.replace(schemaDelta.groups[0].after,schemaDelta.groups[0].before)===priorController);
  ck('schema_explicit_python_type_and_empty_value',c.includes('type(admitted["additional_public_premises"]) is list')&&c.includes('admitted["additional_public_premises"] == []'));
  const amendment=J('ADMISSION_SCHEMA_AMENDMENT.json');
  for(const [i,r] of amendment.historical_bodies.entries())ck('schema_original_full_body_'+i,eq(H.fingerprint(files[r.retained]),Object.fromEntries(['bytes','sha256','git_blob_sha1'].map(k=>[k,r[k]]))));
  ck('schema_original_author_failure_not_erased',J('STATIC_ADMISSION_SCHEMA_DEFECT.json').old_scalar_zero_guard_accepts_actual===false&&J('history/401e6_schema_mismatch/AUTHOR_DATA_CHECKS.json').check_count===15048);
  ck('source_review_current_identity',sr.status==='PASS_UNCOMPILED'&&eq(sr.candidate,sb.candidate)&&sr.candidate.commit==='d83c83c857fe4a57c31ea5ef278da8003885bf6b'&&H.fingerprint(files['source_review/INDEPENDENT_SOURCE_REVIEW.json']).sha256==='c4255a70ee3ccb17f38235636a15722283a19a27bffd30c126e4f3357a132895');
  ck('root_genuine_source_auth',ra.status==='PASS_ROOT_GENUINE_SEVENTEENTH_REPAIR_SOURCE_AUTHENTICATION'&&ra.genuine_source_review.commit==='bb5b9bc9fb8805b9721b9e42b3ec82c36f0b7d21'&&ra.root_actual_data_reproduction.checks===926&&ra.root_actual_data_reproduction.all_ordered_records_byte_identical===true);
  ck('source_only_pending_boundary',sr.native_acceptance===null&&sr.new_object===null&&ra.native_acceptance===false&&ra.current_source_compiled===false);
  const t=pins.targets[0],ep=J('ENDPOINTS.json').endpoints[0];
  const src=files[t.source_file],aud=files[t.audit_file];
  const sourceType=src.split('theorem '+sr.endpoint.split('.').at(-1))[1].split(' := by')[0];
  const auditType=aud.split('\nexample')[1].split(' :=')[0];
  ck('full_exact_current_types',sourceType===sr.complete_source_type&&sourceType===sr.full_type&&auditType===sr.complete_literal_audit_type&&auditType===sr.full_literal_type&&ep.literal_type===sourceType&&ep.audit_literal_type===auditType);
  ck('source_root_exact_types',ra.complete_source_type===sourceType&&ra.complete_literal_audit_type===auditType);
  ck('original17_14_five',sr.original_binders===17&&sr.original_premises===14&&sr.original_conclusion_implications===5&&sr.new_public_premises===0&&sr.public_telescope===ep.public_telescope&&sourceType.startsWith(ep.public_telescope)&&auditType.startsWith(ep.public_telescope));
  ck('source_audit_actual_pins',eq(H.fingerprint(src),Object.fromEntries(['bytes','sha256','git_blob_sha1'].map(k=>[k,sr.source[k]])))&&eq(H.fingerprint(aud),Object.fromEntries(['bytes','sha256','git_blob_sha1'].map(k=>[k,sr.audit[k]]))));
  ck('unchanged_full_audit',aud===files['original56/second_source/FullTypeAudit.lean.txt']);
  const accepted=J('accepted_imports.json'),oldaccepted=J('original56/accepted_imports.json'),component=J('ONE_ACCEPTED_COMPONENT.json');
  ck('accepted_exact57',accepted.imports.length===57&&eq(accepted.imports.slice(0,56),oldaccepted.imports)&&eq(accepted.imports[56],component.accepted_record));
  ck('original_providers_records',eq(accepted.providers,oldaccepted.providers)&&eq(accepted.records,oldaccepted.records));
  for(const [i,r] of oldaccepted.imports.entries())ck('unchanged_accepted_record_'+i,eq(r,accepted.imports[i]));
  const record=accepted.imports[56],admitted=a.targets[0];
  for(const role of ['source','object'])ck('current_provider_'+role,eq(record[role],{...admitted[role],git_blob:admitted[role].git_blob_sha1})&&record[role].original_zip_mode===420&&record[role].original_permission_mode===420);
  ck('current_admission_record',record.original_acceptance.commit==='92a91a0a44cc529becde2a4264195cfdf4ea61db'&&eq(record.original_acceptance.original_target_record,admitted)&&eq(record.original_acceptance.failed_next,a.failed_next));
  const graph=J('EXACT_SOURCE_CLOSURE.json');
  const g=Object.fromEntries(accepted.imports.map(r=>[r.module,r.imports]));g[target]=t.source_imports;
  ck('complete_source_graph',eq(g,graph.graph)&&Object.keys(g).length===58&&graph.accepted_inputs===57&&graph.new_modules===1&&graph.endpoints===1);
  ck('graph_edges',Object.values(g).flat().filter(n=>!['Std','Init'].includes(n)).length===95&&Object.values(g).flat().filter(n=>['Std','Init'].includes(n)).length===5);
  const done=new Set(),active=new Set();let cycle=false,unbound=false;
  function visit(n){if(['Std','Init'].includes(n)||done.has(n))return;if(active.has(n)){cycle=true;return;}if(!g[n]){unbound=true;return;}active.add(n);g[n].forEach(visit);active.delete(n);done.add(n);}
  visit(target);ck('complete_reachable_DAG',!cycle&&!unbound&&done.size===58);
  const saved='accepted_custody/original/r64-fourteen-three-fifteenth-seventeenth-native/';
  const run=J(saved+'evidence/run.json');
  ck('actual_failed_aggregate',run.status==='failed'&&run.source_commit==='b496fe94715f2c634f7a104bd5d25d176bedacca'&&run.native_processes_started===4&&run.native_launch_attempts===4&&run.stages.length===4&&run.targets.length===1);
  ck('actual_stage_order',eq(run.stages.map(s=>[s.module,s.stage,s.returncode]),[[first,'compile',0],[first,'official_replay',0],[first,'imported_audit',0],[target,'compile',1]]));
  ck('prefix_whole_stage_receipts',eq(admitted.stages,run.stages.slice(0,3))&&eq(a.failed_next_original_stage,run.stages[3]));
  ck('no_original_reruns',run.old_source_compilations===0&&run.old_replays===0&&run.version_probes===0&&run.canonical_activation===false&&a.original_run.LOG.closed===true&&a.original_run.ART.attempts===0&&a.original_selected_custody.full_ZIP_acquired===false);
  const snapshot=Object.fromEntries(oldaccepted.imports.map(r=>[r.module.replaceAll('.','/')+'.olean',r.object.sha256]));
  ck('actual56_snapshot',eq(snapshot,run.accepted_import_snapshot)&&Object.keys(snapshot).length===56);
  const objectHashes={[first.replaceAll('.','/')+'.olean']:admitted.object.sha256};
  for(const [i,s] of run.stages.entries()){
    const pc=s.postcheck;ck('original_stage_guard_'+i,pc.status==='passed'&&pc.accepted_import_count===56&&pc.actual_link_count===56&&eq(pc.new_object_hashes,objectHashes)&&pc.failures.length===0&&pc.mode_failures.length===0&&pc.runtime.actual_entries===5151&&pc.runtime.status==='passed'&&pc.runtime.expected_records_sha256===pc.runtime.actual_records_sha256);
    ck('whole_original_stage_log_'+i,H.fingerprint(files[saved+'evidence/'+s.log]).sha256===s.log_sha256);
  }
  ck('failed_successor_not_promoted',a.failed_next.object===null&&a.failed_next.native_acceptance===null&&a.failed_next.official_replay==='not_attempted'&&a.failed_next.imported_audit==='not_attempted'&&a.failed_next.complete_error_log.bytes===17560);
  const binaries=J('CURRENT_BINARY_BINDINGS.json').files;
  ck('only_saved_original_new_binary',binaries.length===1&&eq(recipe.binary_paths,binaries.map(r=>r.path)));
  for(const [i,r] of binaries.entries())ck('complete_original_binary_'+i,eq(H.bytePin(binary[r.path]),Object.fromEntries(['bytes','sha256','git_blob_sha1'].map(k=>[k,r[k]])))&&r.sha256===admitted.object.sha256&&r.bytes===4708448);
  ck('only_one_new_exported_object',w.includes("allowed_objects={'r64-seventeenth-normalization-native/objects/"+target.replaceAll('.','/')+".olean'}"));
  const projection=J('WORKFLOW_DELTA.json').projection_targets;
  ck('nine_projection_members',Object.keys(projection).length===9&&projection['r64-seventeenth-normalization-native/lean/'+target.replaceAll('.','/')+'.lean'].sha256===t.source_sha256&&projection['r64-seventeenth-normalization-native/lean/'+target.replaceAll('.','/')+'.lean'].bytes===68629);
  ck('projection_after_seal',w.indexOf("with zipfile.ZipFile(out,'w',zipfile.ZIP_DEFLATED)")<w.indexOf('text_targets=')&&w.includes('total>16*1024*1024')&&w.includes('native_acceptance_claimed\':False'));
  ck('strict_compiler_flags',native.includes('-DwarningAsError=true')&&native.includes('-DautoImplicit=false')&&native.includes('-DElab.async=false'));
  const omitted=rows.filter(r=>r.path.endsWith('.olean')).map(r=>r.path);
  const exported=new Set(Object.keys(pins.files).filter(n=>!n.endsWith('.olean')));
  const joined=Object.keys(pins.files).map(n=>({n,present:exported.has(n),omitted:omitted.includes(n)}));
  ck('translated_export_pin_partition',joined.every(x=>x.present!==x.omitted)&&joined.filter(x=>!x.present).length===omitted.length);
  ck('historical_and_prefix_object_omissions',omitted.length===7&&omitted.includes(binaries[0].path));
  const body=J('BODY_BINDINGS.json');
  for(const [i,r] of body.rows.entries()){
    const current=actual.get(r.path);ck('current_body_binding_'+i,!!current&&['mode','bytes','sha256','git_blob_sha1'].every(k=>current[k]===r[k]));
  }
  ck('body_binding_coverage',eq(body.rows.map(r=>r.path),rows.filter(r=>!body.excluded_recursive_seals.includes(r.path)).map(r=>r.path)));
  ck('no_author_project_execution',J('EARLY_CONTROL_STATUS.json').author_execution.native===0&&J('PRIOR_FAILURE_AND_ROLE_DISCLOSURE.json').self_approval===false);
  const failed=checks.filter(r=>!r.passed);
  return {schema:1,status:failed.length?'AUTHOR_DATA_CHECKS_FAILED':'PASS_SEVENTEENTH57_AUTHOR_DATA_ONLY',
    scope,counts:{files:rows.length,pins:Object.keys(pins.files).length,immutable:rows.length-2,code:8,texts:Object.keys(files).length,binaries:binaries.length},
    check_count:checks.length,failed:failed.length,checks,failed_checks:failed.map(x=>x.id),
    native_acceptance:null,controller_execution:0,project_helper_execution:0,AST_execution:0,model_execution:0,original_requests:0,ref_actions:0};
}
