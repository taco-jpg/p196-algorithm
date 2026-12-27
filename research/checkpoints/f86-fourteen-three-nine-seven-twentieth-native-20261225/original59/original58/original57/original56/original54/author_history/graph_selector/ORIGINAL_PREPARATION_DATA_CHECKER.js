// Pure text/JSON/identity checks. No project code, proof, model or provider is executed.
function verifyThreeZeroCut54Preparation(files,H) {
 const checks=[];
 const check=(name,pass,details)=>{const row={name,pass:!!pass};if(details!==undefined)row.details=details;checks.push(row);};
 const same=(a,b)=>H.canon(a)===H.canon(b);
 const json=n=>JSON.parse(files[n]);
 const pin=n=>H.fingerprint(files[n]);
 const count=(s,t)=>s.split(t).length-1;
 const scope={accepted_inputs:54,new_modules:2,new_endpoints:2,native_stages:6};
 const sourceCommit='82c2649cc94a021cc34a76c3a9a6e56c414fdda9';
 const contextCommit='71e55aad60f3b8c26dd03ad7d1184a0469f1d754';
 const admittedCommit='f2127f41d18ac88a128ac2e1d67f8c4a5ad375d3';
 const oldCommit='cfda06fa3779c6067bacbcefa00816abbfbdb824';
 const generic='P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut';
 const specialized='P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeZeroCut';
 const code=files['run_gate.py'],workflow=files['WORKFLOW.yml'];
 const draft=json('DRAFT_CONTROL_INPUTS.json'),preparation=json('PREPARATION_STATUS.json');
 const ready=json('READINESS.json'),review=json('INDEPENDENT_CONTROL_REVIEW.json');
 const claim=json('ACTUAL_NATIVE_CLAIM.json').task,oldpins=json('original51/gate_pins.json');
 const oldManifest=json('original51/accepted_imports.json'),manifest=json('accepted_imports.json');
 const component=json('THREE_ACCEPTED_COMPONENTS.json'),admission=json('admitted_three/ROOT_NATIVE_ACCEPTANCE.json');
 const run=json('admitted_three/run.json'),closure=json('EXACT_SOURCE_CLOSURE.json');
 const context=json('source_context/CURRENT_SOURCE_CLOSURE.json');
 const targets=json('SELECTED_TARGETS.json'),endpoints=json('ENDPOINTS.json');
 const bindings=json('SOURCE_CURRENT_BINDINGS.json'),preserve=json('BASELINE51_PRESERVATION.json');
 const baseline=json('BASELINE_CONTRACT.json'),handoff=json('ACCEPTED54_HANDOFF.json');
 const resolution=json('DEPENDENCY_ADMISSION_RESOLUTION.json'),finalization=json('FINALIZATION_CONTRACT.json');
 const policy=json('OUTPUT_AND_PRESERVATION_POLICY.json');
 check('pending_inactive_author_status',preparation.status==='INACTIVE_DATA_PREPARATION_PENDING_CURRENT_SOURCE_REVIEW'&&draft.status==='INACTIVE_UNFINALIZED_SOURCE_REVIEW_PENDING'&&ready.enabled===false&&ready.final_native_ready_candidate===false);
 check('no_synthesized_current_source_review',preparation.current_source_review===null&&draft.current_source_authorities===null&&bindings.current_source_review===null&&resolution.current_source_review===null);
 check('no_synthesized_current_controls',review.status==='PENDING_INDEPENDENT_CURRENT_CONTROL_REVIEW'&&review.approved_scope===null&&review.approved_code_sha256===null&&review.approved_immutable_input_sha256===null&&review.native_approval===false);
 check('fail_closed_before_helper_import',code.includes('CURRENT_SOURCE_REVIEW_COMPLETE = False')&&code.includes('EXACT_SOURCE_AUTHORITIES = {}')&&code.indexOf('"Current source review is pending; draft cannot execute"')<code.indexOf('helper, restore = load_helper(packet'));
 check('remaining_review_guard_is_explicit',code.includes('need(False, "Pending actual current source-review binding; author work product remains disabled")'));
 check('all_current_scope_descriptors',same(draft.scope,scope)&&same(preparation.scope,scope)&&same(policy.scope,scope)&&same(finalization.scope,scope)&&same(endpoints.scope,scope));
 check('exact_sources_selected_without_third_target',targets.length===2&&same(targets.map(t=>t.module),[generic,specialized])&&endpoints.endpoints.length===2&&endpoints.explicit_arguments===33);
 const expectedClaim={taskId:'p196-r64-fourteen-three-zero-cut-native-54-2-2',agentNumber:64,owner:'bowen',fence:1,expiresAt:1798325465606,status:'active',resultEventId:null,updatedAt:1798324565606};
 check('actual_frozen_claim',same(claim,expectedClaim)&&same(preparation.actual_full_native_claim_snapshot,claim)&&same(finalization.actual_frozen_claim,claim));
 check('strict_fence_and_no_live_inference',code.includes('claim["fence"] == 1')&&code.includes('pins["native_task_fence"] == 1')&&claim.expiresAt-claim.updatedAt===900000&&preparation.live_claim_inferred===false&&finalization.live_claim_is_not_inferred===true);
 check('resource_limits_unchanged',same(draft.limits,oldpins.limits)&&same(policy.resources,oldpins.limits)&&same(preparation.resource_limits,oldpins.limits)&&oldpins.limits.memory_bytes===8589934592&&oldpins.limits.cpu_seconds===1200&&oldpins.limits.wall_seconds===1200&&oldpins.limits.cpus===1&&oldpins.limits.stack_bytes===67108864);
 check('runtime_descriptor_unchanged',same(draft.runtime,oldpins.runtime)&&oldpins.runtime.actual_runtime_entry_count===5151&&oldpins.runtime.inventory_entry_count===5145);
 check('original_runtime_manifest_whole',pin('runtime_manifest.json').sha256===oldpins.runtime.inventory.sha256&&files['runtime_manifest.json']===files['original51/runtime_manifest.json']);
 const helpers={'runtime_helpers.py':'9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429','restore_imports.py':'0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802','consumer_runtime_hydrate.py':'801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867'};
 for(const [n,hash]of Object.entries(helpers))check('whole_unchanged_helper:'+n,pin(n).sha256===hash&&files[n]===files['original51/'+n]);
 check('six_exact_code_paths',same(draft.code_files,['run_gate.py','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','original51/run_gate.py','original51/original50/run_gate.py']));
 check('baseline_actual_history',preserve.baseline_commit===oldCommit&&preserve.baseline_packet_tree==='08972354fc6233d505e7478869e0ecee3512d046'&&preserve.files.length===2392&&baseline.current_complete_Git_body_count===2392&&baseline.current_locally_present_whole_body_count===2388&&baseline.historical_export_omissions.length===4);
 check('old51_pins_complete',Object.keys(oldpins.files).length===2391&&oldpins.enabled===true&&oldpins.native_task_fence===3);
 const oldRows=new Map(preserve.files.map(r=>[r.original_path,r]));
 check('old_complete_row_map_unique',oldRows.size===2392&&preserve.files.every(r=>r.current_path==='original51/'+r.original_path));
 for(const r of preserve.files){
  const expected=r.original_path==='gate_pins.json'?pin('original51/gate_pins.json').sha256:oldpins.files[r.original_path];
  check('original51_identity_retained:'+r.original_path,r.sha256===expected&&r.mode==='100644'&&Number.isInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{40}$/.test(r.git_blob_sha1));
  if(Object.hasOwn(files,r.current_path))check('whole_original51_selected:'+r.original_path,same(pin(r.current_path),{mode:r.mode,bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1}));
 }
 const omitted=new Set(baseline.historical_export_omissions.map(r=>r.current_path));
 check('four_original_binary_omissions_not_invented',omitted.size===4&&[...omitted].every(n=>n.endsWith('.olean')&&!Object.hasOwn(files,n))&&baseline.whole_original_tree_reused===true);
 const oldReview=json('original51/INDEPENDENT_CONTROL_REVIEW.json');
 check('genuine_original_control_complete',pin('original51/INDEPENDENT_CONTROL_REVIEW.json').bytes===480215&&pin('original51/INDEPENDENT_CONTROL_REVIEW.json').sha256==='0d2a917ac9a5de61481a90542d785d83babb6f7b362bba1fa9942e02487d5a43'&&oldReview.schema===1&&oldReview.status.startsWith('PASS_')&&same(oldReview.approved_scope,{accepted_inputs:51,new_modules:3,new_endpoints:3,native_stages:9}));
 check('old51_exact_provider_records',same(manifest.imports.slice(0,51),oldManifest.imports)&&same(manifest.providers,oldManifest.providers)&&same(manifest.records,oldManifest.records));
 const changedKeys=new Set(['purpose','accepted_roots','imports','authority','three_extension_authority']);
 const untouched=o=>Object.fromEntries(Object.entries(o).filter(([k])=>!changedKeys.has(k)));
 check('old51_other_manifest_fields_exact',same(untouched(manifest),untouched(oldManifest)));
 check('all_three_new_accepted_rows_exact',manifest.imports.length===54&&same(manifest.imports,oldManifest.imports.concat(component.rows))&&component.rows.length===3&&same(component.selected_modules,admission.targets.map(t=>t.module))&&same(manifest.accepted_roots,[component.rows[2].module]));
 check('genuine_root_admission_body',pin('admitted_three/ROOT_NATIVE_ACCEPTANCE.json').bytes===94096&&pin('admitted_three/ROOT_NATIVE_ACCEPTANCE.json').sha256==='a76e9fd4eae66995badc2e44fc30368d69cac6b597141600fa6ecf9188e020d8'&&pin('admitted_three/ROOT_NATIVE_ACCEPTANCE.json').git_blob_sha1==='a62ef905c681d33d67980dc23022aeb107843101'&&admission.status==='GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION');
 check('admission_integer_counts_not_single_module',admission.accepted_modules===3&&admission.accepted_endpoints===3&&admission.accepted_inputs_before===51&&admission.branch_closure_count_after===54&&admission.global_union_count_claimed===false);
 check('whole_receipt_shared_by_three',same(component.root_acceptance,admission)&&component.root_acceptance_commit===admittedCommit&&component.status==='GENUINE_ACCEPTED_FOURTH_PRUNING_FIFTH_RESTORE_ONLY'&&same(component.authority,manifest.three_extension_authority));
 const original=admission.original_run,custody=admission.original_selected_custody;
 check('actual_three_original_run',original.run===52013113350&&original.job===160819869876&&original.attempt===1&&original.head===oldCommit&&original.status==='success'&&original.activation_fence===3&&original.native_processes_started===9&&original.native_launch_attempts===9);
 check('original_acquisition_history_unchanged',original.log_attempts===1&&original.artifact_attempts===1&&original.artifact_id===17936834861&&original.artifact_closed===true&&original.log_outcome==='Transport closed, no complete raw log string; no retry.');
 check('original_unknowns_remain_null',admission.original_compiler_binary_sha256===null&&admission.original_full_std_inventory===null&&run.original_compiler_binary_sha256===null&&run.original_full_std_inventory===null&&run.original_unknown_runtime_fields_preserved===true);
 check('custody_original_unchanged',custody.commit==='995217f497f6863b875322cf1db2f0be5c6da6e3'&&custody.selected_members===22&&custody.full_archive_custody===true&&same(custody.absent_members,[]));
 check('whole_original_native_receipt',pin('admitted_three/run.json').bytes===74565&&pin('admitted_three/run.json').sha256==='970a697c13523ad176a0f335c2e08b3112a2c0bab0df435ee722c29e1d4b383a'&&run.status==='passed'&&run.source_commit===oldCommit&&run.pins_sha256===pin('original51/gate_pins.json').sha256&&same(run.runtime,oldpins.runtime));
 check('all_nine_original_stages_retained',run.targets.length===3&&run.stages.length===9&&run.native_processes_started===9&&run.native_launch_attempts===9&&same(run.scope,admission.admitted_scope));
 const allowedAxioms=['propext','Classical.choice','Quot.sound'];
 for(let i=0;i<3;i++){
  const r=component.rows[i],a=admission.targets[i],t=run.targets[i],p=r.original_acceptance;
  check('admitted_component:'+i,r.module===a.module&&same(r.imports,a.source_imports)&&same(r.source,a.source)&&same(r.object,a.object)&&p.selected_target_index===i&&p.accepted_modules===3&&p.accepted_endpoints===3&&p.commit===admittedCommit&&p.cohort==='ROOT_THREE_TARGET_ORIGINAL_ALL_THREE');
  check('full_component_provenance:'+i,same(p.original_run,original)&&same(p.original_selected_custody,custody)&&same(p.original_target,t)&&same(p.stages,run.stages.slice(i*3,i*3+3))&&same(p.qualifications,admission.qualifications)&&p.full_public_type===a.complete_source_type&&p.full_audit_type===a.complete_literal_audit_type&&p.public_telescope===a.public_telescope&&p.trace_sha256===null&&p.canonical_replay_key===null);
  check('component_full_type_axiom_admission:'+i,a.original_binders===17&&a.original_premises===14&&a.conclusion_implications===5&&a.additional_public_premises===0&&same(a.endpoint_axioms,{[a.endpoints[0]]:allowedAxioms})&&t.status==='passed'&&t.object_sha256===a.object.sha256&&t.trace_sha256===null&&t.canonical_replay_key===null);
  for(const role of ['source','audit','object']){const q=a[role];check('original_provider_mode:'+i+':'+role,q.kind==='repository_file'&&q.repository==='taco-jpg/p196-algorithm'&&q.commit===custody.commit&&q.mode==='100644'&&q.original_zip_mode===33188&&q.original_permission_mode===420&&/^[0-9a-f]{40}$/.test(q.git_blob_sha1));}
  for(const[role,folder]of[['source','sources'],['audit','audits']]){
   const path='admitted_three/'+folder+'/'+a.label+'.lean.txt',s=files[path],f=pin(path),q=a[role];
   check('whole_original_text:'+i+':'+role,f.bytes===q.bytes&&f.sha256===q.sha256&&f.git_blob_sha1===q.git_blob_sha1);
   const type=role==='source'?s.split('theorem '+a.endpoints[0].split('.').at(-1))[1].split(' := by')[0]:s.split('\nexample')[1].split(' :=')[0];
   check('complete_original_type:'+i+':'+role,type===(role==='source'?a.complete_source_type:a.complete_literal_audit_type));
  }
 }
 for(let i=0;i<9;i++){
  const s=run.stages[i],m=admission.targets[Math.floor(i/3)],pc=s.postcheck,log='admitted_three/logs/'+s.log;
  check('original_stage_order_and_success:'+i,s.module===m.module&&s.stage===['compile','official_replay','imported_audit'][i%3]&&s.returncode===0&&s.status==='passed'&&same(Object.fromEntries(Object.keys(admission.exact_native_commands[i]).map(k=>[k,s[k]])),admission.exact_native_commands[i]));
  check('whole_original_stage_log:'+i,pin(log).sha256===s.log_sha256&&(i%3===1?files[log]==='':!files[log].includes('sorryAx')));
  const objectMap=Object.fromEntries(admission.targets.slice(0,Math.floor(i/3)+1).map(t=>[t.module.replaceAll('.','/')+'.olean',t.object.sha256]));
  check('original_postcheck_objects:'+i,pc.status==='passed'&&pc.accepted_import_count===51&&pc.actual_link_count===51&&same(pc.failures,[])&&same(pc.mode_failures,[])&&same(pc.restored_objects,{status:'passed',count:51})&&same(pc.new_object_hashes,objectMap));
  check('original_postcheck_runtime:'+i,pc.runtime.status==='passed'&&pc.runtime.actual_entries===5151&&pc.runtime.declared_records===5145&&pc.runtime.manifest_sha256===oldpins.runtime.inventory.sha256&&pc.runtime.expected_records_sha256===pc.runtime.actual_records_sha256&&pc.runtime.expected_records_sha256==='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229'&&same(pc.runtime.changed,[])&&same(pc.runtime.missing,[])&&same(pc.runtime.extra,[]));
 }
 check('explicit_current_admission_resolution',resolution.status==='EXPLICIT_THREE_NATIVE_ADMISSION_TWO_NEW_SOURCE_ONLY'&&same(resolution.current_accepted_rows,component.rows)&&same(resolution.current_target_modules,targets.map(t=>t.module))&&resolution.historical_source_freeze_labels_unchanged===true&&resolution.native_acceptance_of_new_targets===null);
 check('accepted54_handoff',handoff.status==='GENUINE_ACCEPTED54_INPUT_BINDING'&&handoff.original51_manifest_sha256===pin('original51/accepted_imports.json').sha256&&handoff.accepted54_manifest_sha256===pin('accepted_imports.json').sha256&&handoff.root_three_acceptance_commit===admittedCommit&&handoff.original51_records_and_providers_unchanged===true&&handoff.new_consumers_accepted===false&&same(handoff.new_scope,scope));
 check('all_current_source_body_bindings',bindings.source_candidate===sourceCommit&&bindings.source_context===contextCommit&&bindings.files.length===21&&bindings.source_candidate_bodies===12&&bindings.current_context_bodies===6&&bindings.external_qualified_review_bodies===3);
 for(const r of bindings.files)check('whole_source_context_authority:'+r.current_path,same(pin(r.current_path),{mode:r.mode,bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1}));
 const graph=Object.fromEntries(manifest.imports.map(r=>[r.module,r.imports])),tg=Object.fromEntries(targets.map(t=>[t.module,t.source_imports])),full={...graph,...tg};
 check('exact_current_graph_join',same(graph,closure.accepted_graph)&&same(tg,closure.target_graph)&&same(full,closure.graph)&&same(Object.fromEntries(context.accepted_graph),graph)&&same(Object.fromEntries(context.target_graph),tg)&&same(Object.fromEntries(context.graph),full));
 const project=n=>n.startsWith('P196.')||n.startsWith('P196Research');
 const edges=Object.values(full).flat();
 check('exact54_56_93_5_closure',Object.keys(graph).length===54&&Object.keys(full).length===56&&closure.accepted_inputs===54&&closure.pending_inputs===0&&closure.pending_admission_inputs===0&&closure.new_modules===2&&closure.endpoints===2&&closure.native_stages===6&&closure.total_nodes===56&&edges.filter(project).length===93&&edges.filter(n=>n==='Std').length===5&&edges.every(n=>project(n)||n==='Std'));
 const reached=new Set(),active=new Set();let acyclic=true,missingImport=false;
 function visit(n){if(n==='Std')return;if(active.has(n)){acyclic=false;return;}if(reached.has(n))return;if(!Object.hasOwn(full,n)){missingImport=true;return;}active.add(n);for(const d of full[n])visit(d);active.delete(n);reached.add(n);}
 visit(specialized);check('complete_minimal_target_cone',acyclic&&!missingImport&&reached.size===56&&Object.keys(full).every(n=>reached.has(n)));
 const available=new Set(Object.keys(graph));for(const t of targets){check('sequential_target_dependency:'+t.label,!available.has(t.module)&&t.source_imports.every(n=>available.has(n)));available.add(t.module);}
 check('Foundation_only_generic_import',same(tg[generic],['P196.Foundations.LychrelDigitSums'])&&same(tg[specialized],[component.rows[2].module,generic]));
 for(let i=0;i<2;i++){
  const t=targets[i],e=endpoints.endpoints[i],s=files[t.source_file],a=files[t.audit_file],name=t.endpoints[0],marker='theorem '+name.split('.').at(-1);
  const st=s.split(marker)[1].split(' := by')[0],at=a.split('\nexample')[1].split(' :=')[0];
  const tel=st.split(' :\n')[0],names=[...tel.matchAll(/\(([^()\n:]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));
  check('whole_new_source:'+t.label,pin(t.source_file).bytes===t.source_bytes&&pin(t.source_file).sha256===t.source_sha256&&count(s,marker)===1);
  check('whole_new_literal_audit:'+t.label,pin(t.audit_file).bytes===t.audit_bytes&&pin(t.audit_file).sha256===t.audit_sha256&&count(a,'\nexample\n')===1);
  check('exact_full_source_type:'+t.label,e.literal_type===st&&e.full_declaration===marker+st&&e.literal_type_sha256===H.fingerprint(st).sha256&&e.public_telescope===tel&&st.startsWith('\n'));
  check('exact_full_literal_audit_type:'+t.label,e.audit_literal_type===at&&e.audit_literal_type_sha256===H.fingerprint(at).sha256&&at.startsWith(tel)&&at.startsWith('\n'));
  check('individual_grouped_argument_count:'+t.label,same(names,e.explicit_argument_names)&&names.length===[16,17][i]&&e.explicit_arguments===[16,17][i]&&e.proof_premises===[11,14][i]&&e.conclusion_implications===[0,5][i]&&names.filter(n=>n.startsWith('h')).length===[11,14][i]);
  const imports=x=>[...x.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
  check('exact_imports:'+t.label,same(imports(s),t.source_imports)&&same(imports(a),t.audit_imports)&&same(t.audit_imports,[t.module]));
  const prints=x=>[...x.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
  check('explicit_source_and_audit_print_alias:'+t.label,same(prints(s),e.source_print_names)&&same(prints(a),e.audit_print_names)&&e.audit_print_names.length===1&&t.audit_print_names[name]===e.audit_print_names[0]);
  check('new_target_not_admitted:'+t.label,e.native_acceptance===null&&!manifest.imports.some(r=>r.module===t.module));
  check('source_matches_root_context:'+t.label,context.targets[i].complete_source_type===st&&context.targets[i].complete_literal_audit_type===at&&same(context.targets[i].source,pin(t.source_file))&&same(context.targets[i].audit,pin(t.audit_file)));
 }
 const ext=json('authority/GENERIC_INDEPENDENT_REVIEW.json'),idx=json('authority/GENERIC_INDEPENDENT_INDEX.json'),extChecks=json('authority/GENERIC_INDEPENDENT_CHECKS.json');
 check('exact_external_qualified_review',pin('authority/GENERIC_INDEPENDENT_INDEX.json').git_blob_sha1==='27edb8612aa9e6896ab2b0ec86d7556f6573decf'&&pin('authority/GENERIC_INDEPENDENT_REVIEW.json').git_blob_sha1==='6dd944763bfdc485f9a0b970875577b926efceff'&&pin('authority/GENERIC_INDEPENDENT_CHECKS.json').git_blob_sha1==='24a4f87602288bf21ad16b9b31ca66b043237409');
 check('external_authority_not_fabricated_current_PASS',ext.status===idx.status&&ext.status==='PASS_SOURCE_REVIEW_WITH_KNOWN_FAILED_IMPORTED_DEPENDENCY'&&ext.independent_checks===618&&idx.independent_checks===618&&extChecks.checks===618&&same(extChecks.failed,[])&&same(ext.failed_new_source_checks,[]));
 check('external_selected_generic_exact',ext.selected_generic===idx.selected_generic&&ext.selected_generic===pin(targets[0].source_file).git_blob_sha1&&ext.selected_generic_audit===idx.selected_generic_audit&&ext.selected_generic_audit===pin(targets[0].audit_file).git_blob_sha1&&ext.scope.generic_arguments===16&&ext.scope.actual_arguments===18&&endpoints.endpoints[1].explicit_arguments===17);
 check('external_failed_consumer_excluded_not_erased',same(ext.known_inherited_native_failure,idx.known_inherited_native_failure)&&ext.known_inherited_native_failure.module==='P196Research82.Source35OriginalRowIdentification'&&!Object.hasOwn(full,ext.known_inherited_native_failure.module)&&ext.known_inherited_native_failure.selected_source==='f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4'&&resolution.qualified_external_generic_review.does_not_supply_current_per_target_approval===true);
 function inverse(path,beforePath,currentPath,expectedGroups){
  const d=json(path);let s=files[beforePath];check(path+':group_count',d.groups.length===expectedGroups);
  check(path+':whole_before_after',same(d.before,pin(beforePath))&&same(d.after,pin(currentPath)));
  for(let i=0;i<d.groups.length;i++){const g=d.groups[i];check(path+':forward:'+i,count(s,g.before)===g.occurrences&&same(H.fingerprint(g.before),g.before_identity)&&same(H.fingerprint(g.after),g.after_identity));s=s.split(g.before).join(g.after);}
  check(path+':whole_forward',s===files[currentPath]);
  for(let i=d.groups.length-1;i>=0;i--){const g=d.groups[i];check(path+':inverse:'+i,count(s,g.after)===g.occurrences);s=s.split(g.after).join(g.before);}
  check(path+':whole_inverse',s===files[beforePath]);
 }
 inverse('CONTROLLER_DELTA.json','original51/run_gate.py','run_gate.py',9);
 inverse('WORKFLOW_DELTA.json','original51/WORKFLOW.yml','WORKFLOW.yml',8);
 const native=s=>s.slice(s.indexOf('        def stage('),s.indexOf('        need(len(record["targets"])'));
 check('unchanged_complete_native_stage_unit',native(code)===native(files['original51/run_gate.py'])&&H.fingerprint(native(code)).bytes===3921&&H.fingerprint(native(code)).sha256==='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4'&&same(json('NATIVE_BODY_BINDING.json').identity,H.fingerprint(native(code))));
 check('sequential_six_stage_final_guard',code.includes('len(record["targets"]) == 2 and len(record["stages"]) == 6')&&code.includes('record["native_processes_started"] == 6 and record["native_launch_attempts"] == 6')&&code.includes('len(objects) == 2'));
 check('old_code_restoration_count_exact54',code.includes('len(intake["modules"]) == 54')&&code.includes('"expected_import_count":54')&&code.includes('type(acceptance["accepted_modules"]) is int and acceptance["accepted_modules"] == 3'));
 check('strict_current_control_descriptor',code.includes('PASS_FOURTEEN_THREE_ZERO_CUT54_SOURCE_CONTROL_REVIEW_INACTIVE')&&code.includes('pins["control_review"] == {"file":"INDEPENDENT_CONTROL_REVIEW.json",')&&same(finalization.control_descriptor_exact_keys,['file','sha256']));
 check('native_process_resource_flags',code.includes('flags = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]')&&workflow.includes('timeout-minutes: 150'));
 const projections=draft.exact_output_projection;check('exact15_output_projections',Object.keys(projections).length===15&&draft.new_object_paths.length===2&&same(policy.exact_projection,projections));
 for(const t of targets){const stem='r64-fourteen-three-zero-cut-native/';const sp=stem+'lean/'+t.module.replaceAll('.','/')+'.lean',ap=stem+'lean/Audits/'+t.module.split('.').at(-1)+'.lean';check('source_audit_console_projection:'+t.label,same(projections[sp],{bytes:t.source_bytes,sha256:t.source_sha256})&&same(projections[ap],{bytes:t.audit_bytes,sha256:t.audit_sha256})&&workflow.includes(JSON.stringify(sp)+':'+JSON.stringify(projections[sp]))&&workflow.includes(JSON.stringify(ap)+':'+JSON.stringify(projections[ap])));}
 check('future_only_execution_policy',policy.already_accepted_inputs_restore_only===54&&policy.old_source_compilations===0&&policy.old_replays===0&&policy.maximum_new_native_launches===6&&policy.stop_at_first_failed_target_or_stage===true&&policy.keep_all_completed_target_objects_and_receipts_for_separate_original_admission===true&&policy.partial_success_is_not_automatic_admission===true);
 check('author_no_project_execution_claim',same(preparation.execution,{Lean:0,native:0,controller:0,project_helper:0,AST:0,model:0,provider:0,ref:0})&&draft.native_execution===0&&ready.native_invocations===0&&ready.provider_acquisitions===0&&ready.ref_mutations===0);
 const failed=checks.filter(r=>!r.pass);
 return{schema:1,status:failed.length?'FAIL_AUTHOR_THREE_ZERO_CUT54_PREPARATION_DATA':'PASS_AUTHOR_THREE_ZERO_CUT54_PREPARATION_DATA_ONLY',check_count:checks.length,checks,failed,scope,current_source_review:'PENDING',current_controls:'PENDING',new_native_acceptance:null,execution:{Lean:0,controller:0,project_helper:0,AST:0,model:0,native:0,provider:0,ref:0}};
}
