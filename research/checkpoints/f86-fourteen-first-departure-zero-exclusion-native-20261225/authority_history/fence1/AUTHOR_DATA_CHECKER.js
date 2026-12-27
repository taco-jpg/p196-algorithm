/* Pure JSON/string/hash DATA predicates. Never execute any project/controller/helper/model. */
function verifyDepartureZero54Gate(files,H){
 const checks=[],seen=new Set(),cache={};
 const check=(name,ok)=>{if(seen.has(name))throw Error('Duplicate DATA predicate '+name);seen.add(name);checks.push({name,pass:!!ok});};
 const eq=(name,a,b)=>check(name,H.canon(a)===H.canon(b));
 const J=n=>JSON.parse(files[n]);
 const F=n=>cache[n]??=(H.fingerprint(files[n]));
 const valid=s=>typeof s==='string'&&/^[0-9a-f]{64}$/.test(s);
 const pinEq=(p,r)=>['mode','bytes','sha256','git_blob_sha1'].every(k=>p[k]===r[k]);
 const scope={accepted_inputs:54,new_modules:2,new_endpoints:2,native_stages:6};
 const limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
 const prefix='P196.Actual196NongrowthAdjacency.';
 const first=prefix+'OuterElevenTenEightSeventeenFourteenNineFirstDeparture';
 const zero=prefix+'OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion';
 const accepted=prefix+'OuterElevenTenEightSeventeenFourteenFourFifteenthSupport';
 const fifth=prefix+'OuterElevenTenEightSeventeenFourteenFifthColumnSupport';
 const branch='research/f86-fourteen-first-departure-zero-exclusion-native-20261225';
 const base='96b18a6568c7eb9bda98c561ee67f2b3c73d7a28';
 const admission='1977277128bb8d9d11e9682f1daced59f68da2ab';
 const pins=J('gate_pins.json'),oldpins=J('original53/gate_pins.json');
 const requirements=J('CONTROL_REVIEW_REQUIREMENTS.json'),recipe=J('AUTHOR_DATA_INPUT_RECIPE.json');
 const code=files['run_gate.py'],oldcode=files['original53/run_gate.py'],workflow=files['WORKFLOW.yml'];
 const manifest=J('accepted_imports.json'),oldmanifest=J('original53/accepted_imports.json');
 const targets=J('SELECTED_TARGETS.json'),endpoints=J('ENDPOINTS.json').endpoints;
 const bindings=J('SOURCE_CURRENT_BINDINGS.json'),baseline=J('BASELINE53_PRESERVATION.json');
 const maps=J('BODY_BINDINGS.json'),byPath=Object.fromEntries(maps.rows.map(r=>[r.path,r]));
 eq('hash_empty_sha256',H.fingerprint('').sha256,'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855');
 eq('hash_abc_sha256',H.fingerprint('abc').sha256,'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad');
 check('inactive_current_gate',pins.enabled===false&&pins.activation_blockers.length===2);
 eq('exact_scope',pins.new_scope,scope);eq('exact_limits',pins.limits,limits);
 eq('actual_task_fence',pins.native_task_fence,1);
 eq('fresh_branch',pins.proposed_branch,branch);
 eq('fresh_workflow',pins.proposed_workflow,'.github/workflows/research-f86-fourteen-first-departure-zero-exclusion-native-20261225.yml');
 const claim=J('ACTUAL_NATIVE_CLAIM.json').task;
 eq('exact_actual_issuance',claim,{taskId:'p196-r64-fourteen-first-departure-zero-exclusion-native-54-2-2',agentNumber:64,owner:'bowen',fence:1,expiresAt:1798329687528,status:'active',resultEventId:null,updatedAt:1798328787528});
 check('issuance_interval',claim.expiresAt-claim.updatedAt===900000);
 eq('readiness_scope',J('READINESS.json').scope,scope);
 check('not_live_authority_claim',J('FINALIZATION_CONTRACT.json').snapshot_is_not_a_live_lease_claim===true);
 eq('control_descriptor_keys',Object.keys(pins.control_review).sort(),['file','sha256']);
 eq('pending_review_descriptor',pins.control_review,{file:'INDEPENDENT_CONTROL_REVIEW.json',sha256:F('INDEPENDENT_CONTROL_REVIEW.json').sha256});
 check('no_fabricated_approval',J('INDEPENDENT_CONTROL_REVIEW.json').status==='PENDING_INDEPENDENT_SOURCE_CONTROL_REVIEW'&&J('INDEPENDENT_CONTROL_REVIEW.json').approved_immutable_input_sha256===null);
 eq('ordered_recipe',Object.keys(files),recipe.paths);
 eq('recipe_eval_only',recipe.evaluate_only,['AUTHOR_HASH_HELPERS.js','AUTHOR_DATA_CHECKER.js']);
 check('recipe_is_DATA_only',recipe.native_or_helper_execution===false&&!recipe.paths.includes('AUTHOR_DATA_CHECKS.json')&&!recipe.old_binary_bodies_required_by_DATA_recipe);
 eq('map_duplicate',files['BODY_BINDINGS.json'],files['SOURCE_MANIFEST.json']);
 check('map_unique_paths',maps.rows.length===Object.keys(byPath).length);
 eq('map_exclusions',maps.excluded,['SOURCE_MANIFEST.json','BODY_BINDINGS.json','gate_pins.json']);
 eq('total_count',maps.current_total_files,requirements.current_file_count);
 check('pin_counts',Object.keys(pins.files).length===maps.current_total_files-1&&requirements.pin_count===Object.keys(pins.files).length&&requirements.immutable_approval_count===Object.keys(pins.files).length-1);
 for(const r of maps.rows){check('current_map_row:'+r.path,r.mode==='100644'&&Number.isSafeInteger(r.bytes)&&r.bytes>=0&&valid(r.sha256)&&/^[0-9a-f]{40}$/.test(r.git_blob_sha1)&&pins.files[r.path]===r.sha256);}
 eq('manifest_pin',pins.files['SOURCE_MANIFEST.json'],F('SOURCE_MANIFEST.json').sha256);
 eq('bindings_pin',pins.files['BODY_BINDINGS.json'],F('BODY_BINDINGS.json').sha256);
 eq('exact_pin_set',Object.keys(pins.files).sort(),[...maps.rows.map(r=>r.path),'BODY_BINDINGS.json','SOURCE_MANIFEST.json'].sort());
 for(const name of recipe.paths){if(name==='gate_pins.json')continue;const p=F(name);check('whole_current_text:'+name,pins.files[name]===p.sha256&&(!byPath[name]||pinEq(p,byPath[name])));}
 const raw=J('ACTUAL_GIT_INPUTS.json');
 check('actual_base_commit',raw.baseline_commit.sha===base&&raw.baseline_commit.tree.sha==='8fdab75a66087edf942e4e38a80134b40e2300fb');
 check('actual_base_tree',raw.baseline_packet.sha==='5bea42199bd07c65db947415b21ce9718d01e5a6'&&raw.baseline_packet.truncated===false);
 const actualRows=Object.fromEntries(raw.baseline_packet.tree.filter(r=>r.type==='blob').map(r=>[r.path,r]));
 check('complete2558_baseline',Object.keys(actualRows).length===2558&&baseline.files.length===2558&&baseline.complete_actual_Git_file_count===2558);
 eq('baseline_claimed_coverage',[baseline.fresh_local_body_count,baseline.retained_binary_body_count],[2554,4]);
 eq('baseline_coverage_split',baseline.retained_direct_body_reads+baseline.already_acquired_archive_body_restorations,2554);
 const basepaths=baseline.files.map(r=>r.original_path);
 eq('baseline_exact_pin_set',basepaths.slice().sort(),[...Object.keys(oldpins.files),'gate_pins.json'].sort());
 for(const r of baseline.files){const a=actualRows[r.original_path],cur=byPath[r.current_path];
  check('baseline_actual_Git:'+r.original_path,!!a&&a.mode===r.mode&&a.size===r.bytes&&a.sha===r.git_blob_sha1);
  check('baseline_preserved_current:'+r.original_path,r.current_path==='original53/'+r.original_path&&cur&&pinEq(r,cur));
  check('baseline_original_pin:'+r.original_path,r.sha256===(r.original_path==='gate_pins.json'?F('original53/gate_pins.json').sha256:oldpins.files[r.original_path]));
 }
 const baseTree=H.buildGitTree(baseline.files.map(r=>({...r,path:r.original_path})),H);
 eq('baseline_reconstructed_tree',baseTree.sha,raw.baseline_packet.sha);
 for(const r of baseline.omitted_local_binary_bodies)check('honest_binary_reuse:'+r.path,r.path.endsWith('.olean')&&!!actualRows[r.path]&&!recipe.paths.includes('original53/'+r.path));
 const oldreview=J('original53/INDEPENDENT_CONTROL_REVIEW.json');
 eq('actual_prior_control_hash',F('original53/INDEPENDENT_CONTROL_REVIEW.json').sha256,'2a937c35bc0e64cd629862d28adf838c26937bf1c464e5f0e8fa0a93a48d91ef');
 check('prior_genuine_review',oldreview.schema===1&&oldreview.status==='PASS_FOURTEEN_FOUR_FIFTEENTH53_SOURCE_CONTROL_REVIEW_INACTIVE'&&oldreview.candidate.commit==='f379a7083db425d3fb9b78fed4ae48238c77914f');
 eq('prior_review_scope',oldreview.approved_scope,oldpins.new_scope);
 eq('prior_review_limits',oldreview.approved_limits,limits);
 eq('prior_review_immutable',oldreview.approved_immutable_input_sha256,Object.fromEntries(Object.entries(oldpins.files).filter(([n])=>n!=='INDEPENDENT_CONTROL_REVIEW.json')));
 eq('prior_review_workflow',oldreview.approved_workflow_sha256,oldpins.files['WORKFLOW.yml']);
 eq('prior_review_handoff',oldreview.approved_input_handoff_sha256,oldpins.files['ACCEPTED53_HANDOFF.json']);
 check('prior_actual_active',oldpins.enabled===true&&oldpins.native_task_fence===1&&oldpins.targets.length===1);
 eq('prior_scope_exact',oldpins.new_scope,{accepted_inputs:53,new_modules:1,new_endpoints:1,native_stages:3});
 for(const n of ['runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','runtime_manifest.json'])eq('unchanged_helper_runtime:'+n,files[n],files['original53/'+n]);
 eq('runtime_descriptor_unchanged',pins.runtime,oldpins.runtime);
 eq('runtime_manifest_hash',F('runtime_manifest.json').sha256,'7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9');
 const cd=J('CONTROLLER_DELTA.json'),wd=J('WORKFLOW_DELTA.json');
 for(const [label,delta,currentName,oldName,count] of [['controller',cd,'run_gate.py','original53/run_gate.py',9],['workflow',wd,'WORKFLOW.yml','original53/WORKFLOW.yml',8]]){
  check(label+'_inverse_scope',delta.baseline===base&&delta.baseline_file===oldName&&delta.groups.length===count&&delta.whole_forward_inverse_exact===true);
  let forward=files[oldName];
  for(let i=0;i<delta.groups.length;i++){const g=delta.groups[i];check(label+'_group_forward:'+i,forward.split(g.before).length-1===g.occurrences&&pinEq(H.fingerprint(g.before),g.before_identity)&&pinEq(H.fingerprint(g.after),g.after_identity));forward=forward.split(g.before).join(g.after);}
  eq(label+'_whole_forward',forward,files[currentName]);let inverse=files[currentName];
  for(let i=delta.groups.length-1;i>=0;i--){const g=delta.groups[i];check(label+'_group_inverse:'+i,inverse.split(g.after).length-1===g.occurrences);inverse=inverse.split(g.after).join(g.before);}
  eq(label+'_whole_inverse',inverse,files[oldName]);check(label+'_full_body_pins',pinEq(F(oldName),delta.before)&&pinEq(F(currentName),delta.after));
 }
 const cfg=J('CONFIG_DELTA.json'),strip=x=>Object.fromEntries(Object.entries(x).filter(([k])=>k!=='files'));
 let config=strip(oldpins);
 for(const g of cfg.groups){check('config_before:'+g.key,(g.key in config)===g.had_before&&H.canon(config[g.key]??null)===H.canon(g.before));if(g.had_after)config[g.key]=g.after;else delete config[g.key];}
 eq('config_whole_forward',config,strip(pins));
 for(const g of cfg.groups.slice().reverse()){if(g.had_before)config[g.key]=g.before;else delete config[g.key];}
 eq('config_whole_inverse',config,strip(oldpins));
 const unit=s=>s.slice(s.indexOf('        def stage('),s.indexOf('        need(len(record["targets"])'));
 eq('native_unit_exact',unit(code),unit(oldcode));eq('native_unit_identity',H.fingerprint(unit(code)),J('NATIVE_BODY_BINDING.json').identity);
 check('native3921_hash',H.fingerprint(unit(code)).bytes===3921&&H.fingerprint(unit(code)).sha256==='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4');
 check('strict_current_fence_guard',code.includes('type(claim.get("fence")) is int and claim["fence"] == 1')&&code.includes('type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == 1'));
 check('strict_complete_packet_guard',code.includes('set(files)|{"gate_pins.json"}')&&code.includes('review.get("approved_immutable_input_sha256") == immutable'));
 check('strict_descriptor_guard',code.includes('pins["control_review"] == {"file":"INDEPENDENT_CONTROL_REVIEW.json",')&&code.includes('"expected_import_count":54'));
 check('stage_order_stop_preserve',unit(code).indexOf('"compile"')<unit(code).indexOf('"official_replay"')&&unit(code).indexOf('"official_replay"')<unit(code).indexOf('"imported_audit"')&&unit(code).includes('raise RuntimeError("Actual stage failure: " + label)')&&unit(code).includes('Same-object imported audit identity changed'));
 check('exact_six_start_guard',code.includes('len(record["targets"]) == 2 and len(record["stages"]) == 6')&&code.includes('record["native_processes_started"] == 6 and record["native_launch_attempts"] == 6'));
 check('outer150_and_single_thread',workflow.includes('timeout-minutes: 150')&&workflow.includes('LEAN_NUM_THREADS: "1"'));
 check('no_new_provider_transport',!workflow.includes('cache preseed')&&wd.groups.every(g=>!g.label.includes('cache_transport')));
 eq('seven_code_files',requirements.code_files,['run_gate.py','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','original53/run_gate.py','original53/original51/run_gate.py','original53/original51/original50/run_gate.py']);
 for(const n of requirements.code_files)eq('current_approved_code:'+n,requirements.approved_code_sha256[n],F(n).sha256);
 const component=J('FIFTEENTH_ACCEPTED_COMPONENT.json'),ad=J('admitted_fifteenth/ROOT_NATIVE_ACCEPTANCE.json'),run=J('admitted_fifteenth/run.json');
 const a=ad.targets[0],row=component.row;
 check('exact_genuine_admission',ad.schema===1&&ad.status==='GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION'&&component.root_acceptance_commit===admission);
 eq('complete_original_admission_retained',component.root_acceptance,ad);
 eq('actual_admission_counts',[ad.accepted_modules,ad.accepted_endpoints,ad.accepted_inputs_before,ad.branch_closure_count_after],[1,1,53,54]);
 check('actual_admission_control_authority',ad.source_control_authorities.active_source===base&&ad.source_control_authorities.genuine_control_review==='1aaf72fe2df47766049d1e122ce8320bda666595'&&ad.source_control_authorities.control_sha256===F('original53/INDEPENDENT_CONTROL_REVIEW.json').sha256);
 check('exact_original_identity',ad.original_run.run===52022362060&&ad.original_run.job===160849428518&&ad.original_run.attempt===1&&ad.original_run.head===base);
 check('original_acquisition_counts',ad.original_run.log_attempts===0&&ad.original_run.artifact_attempts===1&&ad.original_run.artifact_id===17941650355&&ad.original_run.artifact_closed===true);
 check('original_modes_and_unknowns',ad.original_compiler_binary_sha256===null&&ad.original_full_std_inventory===null&&a.trace_sha256===null&&a.canonical_replay_key===null);
 check('old_physical_roots_qualification',ad.original_evidence_qualifications.old_import_object_roots_not_exported&&ad.original_evidence_qualifications.old_objects_not_rehashed_by_this_verifier&&ad.original_evidence_qualifications.no_current_raw_job_log_acquisition);
 eq('original_exact_source_provider',row.source,a.source);eq('original_exact_object_provider',row.object,a.object);
 check('accepted_Fifteenth_only',row.module===accepted&&row.imports.length===1&&component.Fifth_dependency===false);
 for(const role of ['source','audit','object']){const v=a[role];check('accepted_provider:'+role,v.kind==='repository_file'&&v.repository==='taco-jpg/p196-algorithm'&&v.commit==='5482d2455fd98e4dbd9f5b659ed499ec297c2883'&&v.mode==='100644'&&v.original_zip_mode===33188&&v.original_permission_mode===420);}
 for(const role of ['source','audit'])check('whole_accepted_text:'+role,pinEq(F('admitted_fifteenth/'+role+'.lean.txt'),a[role]));
 check('exact_accepted_object',a.object.bytes===2092800&&a.object.sha256==='aa6c91bda0a71e4c3d84cb0a398277cad3d229bd903ebbe08a9e1bdf01625558'&&a.object.git_blob_sha1==='c6eb60a9cd374256fd690390757bebaa290f99af');
 eq('same_saved_run_identity',F('admitted_fifteenth/run.json').sha256,ad.native_receipt.sha256);
 eq('original_admitted_stages',a.stages,run.stages);
 check('original_success_counts',run.status==='passed'&&run.targets.length===1&&run.stages.length===3&&run.native_processes_started===3&&run.native_launch_attempts===3);
 check('original_no_old_execution',run.old_source_compilations===0&&run.old_replays===0&&run.version_probes===0&&run.canonical_key_updates===0&&!run.canonical_activation);
 eq('original_runtime_descriptor',run.runtime,pins.runtime);
 eq('original_active_pins_hash',run.pins_sha256,F('original53/gate_pins.json').sha256);
 const axioms=['propext','Classical.choice','Quot.sound'];
 eq('original_three_standard_axioms',a.endpoint_axioms,{[a.endpoints[0]]:axioms});
 const oldGraph=Object.fromEntries(oldmanifest.imports.map(r=>[r.module,r.imports]));
 eq('original_source_graph',run.source_graph,{...oldGraph,[accepted]:row.imports});
 eq('original53_snapshot',run.accepted_import_snapshot,Object.fromEntries(oldmanifest.imports.map(r=>[r.module.replaceAll('.','/')+'.olean',r.object.sha256])));
 for(let i=0;i<3;i++){const s=run.stages[i],pc=s.postcheck,log='admitted_fifteenth/logs/'+s.log;
  check('original_stage_identity:'+i,s.module===accepted&&s.stage===['compile','official_replay','imported_audit'][i]&&s.status==='passed'&&s.returncode===0);
  eq('original_command_receipt:'+i,Object.fromEntries(Object.keys(ad.exact_native_commands[i]).map(k=>[k,s[k]])),ad.exact_native_commands[i]);
  eq('original_log_hash:'+i,F(log).sha256,s.log_sha256);
  check('original53_postcheck:'+i,pc.status==='passed'&&pc.accepted_import_count===53&&pc.actual_link_count===53&&pc.restored_objects.status==='passed'&&pc.restored_objects.count===53&&pc.failures.length===0&&pc.mode_failures.length===0);
  eq('original_same_new_object:'+i,pc.new_object_hashes,{[accepted.replaceAll('.','/')+'.olean']:a.object.sha256});
  check('original5151_runtime:'+i,pc.runtime.status==='passed'&&pc.runtime.actual_entries===5151&&pc.runtime.declared_records===5145&&pc.runtime.manifest_sha256===F('runtime_manifest.json').sha256&&pc.runtime.expected_records_sha256===pc.runtime.actual_records_sha256&&pc.runtime.actual_records_sha256==='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229'&&pc.runtime.missing.length===0&&pc.runtime.extra.length===0&&pc.runtime.changed.length===0);
  if(i===1)eq('original_replay_empty',files[log],'');else {const parsed=Array.from(files[log].matchAll(/'([^']+)' depends on axioms:\s*\[([\s\S]*?)\]/g),m=>({endpoint:m[1],axioms:m[2].split(',').map(s=>s.trim())}));check('original_axiom_log:'+i,H.canon(parsed)===H.canon([{endpoint:a.endpoints[0],axioms}])&&!files[log].includes('sorryAx'));}
 }
 eq('original_final_postcheck',run.latest_postcheck,run.stages[2].postcheck);
 eq('new_exact_manifest_imports',manifest.imports,[...oldmanifest.imports,row]);
 eq('original_providers_exact',manifest.providers,oldmanifest.providers);eq('original_records_exact',manifest.records,oldmanifest.records);
 for(let i=0;i<53;i++)eq('original53_row_unchanged:'+i,manifest.imports[i],oldmanifest.imports[i]);
 const changed=new Set(['purpose','accepted_roots','imports','authority','fifteenth_extension_authority']);
 eq('all_other_manifest_fields_exact',Object.fromEntries(Object.entries(manifest).filter(([k])=>!changed.has(k))),Object.fromEntries(Object.entries(oldmanifest).filter(([k])=>!changed.has(k))));
 eq('explicit54_manifest_authority',manifest.authority,{...oldmanifest.authority,historical53_authority_unchanged:true,current_extension:'fifteenth_extension_authority'});
 eq('exact54_extension',manifest.fifteenth_extension_authority,component.authority);
 check('no_pending_provider',manifest.pending_roots.length===0&&manifest.pending_producers.length===0&&manifest.context_conflicts.length===0&&manifest.enabled===true);
 const g=J('EXACT_SOURCE_CLOSURE.json'),graph=Object.fromEntries(manifest.imports.map(r=>[r.module,r.imports]));
 eq('accepted54_graph',g.accepted_graph,graph);eq('two_target_graph',g.target_graph,Object.fromEntries(targets.map(t=>[t.module,t.source_imports])));
 eq('whole_current_graph',g.graph,{...graph,...g.target_graph});
 check('exact_new_cone_counts',Object.keys(graph).length===54&&Object.keys(g.graph).length===56&&g.total_nodes===56&&g.project_edges===92&&g.standard_edges===5);
 check('no_Fifth_or_other54_merge',!(fifth in g.graph)&&!Object.keys(g.graph).some(n=>n.includes('ThreeZeroCut')));
 eq('pending_counts',[g.pending_inputs,g.pending_admission_inputs],[0,0]);
 let project=0,std=0;for(const [n,ds] of Object.entries(g.graph)){for(const d of ds){if(d==='Std')std++;else project++;check('graph_edge:'+n+':'+d,d==='Std'||d in g.graph);}}
 eq('derived_project_edges',project,92);eq('derived_Std_edges',std,5);
 const reached=new Set(),active=new Set(),order=[];let graphOK=true;
 const visit=n=>{if(n==='Std')return;if(active.has(n)||!(n in g.graph)){graphOK=false;return;}if(reached.has(n))return;active.add(n);for(const d of g.graph[n])visit(d);active.delete(n);reached.add(n);order.push(n);};
 targets.forEach(t=>visit(t.module));check('acyclic_reachable_full_cone',graphOK&&reached.size===56);eq('topological_order',g.topological_order,order);
 let available=new Set(Object.keys(graph));for(const t of targets){check('sequential_available:'+t.module,!available.has(t.module)&&t.source_imports.every(d=>available.has(d)));available.add(t.module);}
 eq('target_order',targets.map(t=>t.module),[first,zero]);eq('pins_targets_exact',pins.targets,targets);eq('source_authorities_exact',pins.source_authorities,bindings.authorities);
 for(const group of bindings.groups){
  const rows=group.files.map(r=>({...r,path:r.path}));eq('source_group_tree:'+group.prefix,H.buildGitTree(rows,H).sha,group.packet_tree);
  for(const r of rows){check('whole_source_origin:'+group.prefix+'/'+r.path,r.current_path===group.prefix+'/'+r.path&&pinEq(F(r.current_path),r)&&pinEq(r,byPath[r.current_path]));}
 }
 const imports=s=>Array.from(s.matchAll(/^import\s+(\S+)\s*$/gm),m=>m[1]);
 for(let i=0;i<targets.length;i++){const t=targets[i],name=t.module,authority=bindings.authorities[name],review=J(authority.file),endpoint=endpoints[i],short=t.endpoints[0].split('.').at(-1),s=files[t.source_file],aText=files[t.audit_file];
  eq('source_identity:'+name,F(t.source_file).sha256,t.source_sha256);eq('audit_identity:'+name,F(t.audit_file).sha256,t.audit_sha256);
  check('target_byte_sizes:'+name,F(t.source_file).bytes===t.source_bytes&&F(t.audit_file).bytes===t.audit_bytes);
  eq('source_imports:'+name,imports(s),t.source_imports);eq('audit_imports:'+name,imports(aText),[name]);
  eq('source_print:'+name,Array.from(s.matchAll(/^#print axioms\s+(\S+)\s*$/gm),m=>m[1]),[short]);
  eq('audit_print:'+name,Array.from(aText.matchAll(/^#print axioms\s+(\S+)\s*$/gm),m=>m[1]),t.endpoints);
  const marker='theorem '+short,st=s.split(marker)[1].split(' := by')[0],at=aText.split('\nexample')[1].split(' :=')[0];
  check('unique_full_endpoint:'+name,s.split(marker).length===2&&aText.split('\nexample\n').length===2);
  eq('exact_full_source_type:'+name,st,endpoint.literal_type);eq('exact_literal_audit_type:'+name,at,endpoint.audit_literal_type);
  check('full_original_telescope:'+name,st.startsWith(endpoint.public_telescope)&&at.startsWith(endpoint.public_telescope)&&(endpoint.public_telescope.match(/\([A-Za-z][A-Za-z0-9_]* :/g)||[]).length===17&&(endpoint.public_telescope.match(/\(h[A-Za-z0-9_]* :/g)||[]).length===14);
  eq('exact_type_hash:'+name,H.fingerprint(st).sha256,endpoint.literal_type_sha256);eq('exact_audit_type_hash:'+name,H.fingerprint(at).sha256,endpoint.audit_literal_type_sha256);
  eq('full_declaration:'+name,endpoint.full_declaration,marker+st);
  check('original_scope_and_conclusion:'+name,endpoint.original_binders===17&&endpoint.original_premises===14&&endpoint.conclusion_implications===5&&endpoint.additional_public_premises===0&&endpoint.entire_prior_conclusion_retained&&endpoint.literal_support.length===12&&endpoint.native_acceptance===null);
  eq('literal_original_support:'+name,endpoint.literal_support,J('original53/CURRENT_ENDPOINT_CONTRACT.json').literal_support);
  check('genuine_current_source_review:'+name,review.schema===1&&review.status==='PASS_UNCOMPILED'&&review.candidate.commit===authority.candidate_commit&&review.module===name&&review.endpoint===t.endpoints[0]&&review.native_acceptance===null);
  check('genuine_report_identity:'+name,pinEq(F(authority.file),authority)&&F(authority.bindings_file).bytes===authority.bindings_bytes&&F(authority.bindings_file).sha256===authority.bindings_sha256&&F(authority.bindings_file).git_blob_sha1===authority.bindings_git_blob_sha1);
  eq('genuine_source_scope:'+name,review.exact_source_scope,{new_modules:1,endpoints:1});
  eq('genuine_full_source_type:'+name,review.complete_source_type,st);eq('genuine_full_audit_type:'+name,review.complete_literal_audit_type,at);
  eq('genuine_static_actual_schema:'+name,review.static_verification,authority.static_verification);
  check('genuine_retention:'+name,review[authority.retention_field]===true&&review.new_public_premises===0);
  const auth=J(authority.root_authentication_file);
  check('whole_root_authentication:'+name,pinEq(F(authority.root_authentication_file),authority.root_authentication_identity)&&auth.review_commit===authority.review_commit&&auth.candidate.commit===authority.candidate_commit&&auth.source.sha256===t.source_sha256&&auth.audit.sha256===t.audit_sha256&&auth.native_acceptance===false&&auth.control_approval===false);
 }
 const f=J('source_first_departure/EXACT_SOURCE_CLOSURE.json'),z=J('source_zero_exclusion/base/EXACT_SOURCE_CLOSURE.json'),resolution=J('DEPENDENCY_ADMISSION_RESOLUTION.json');
 eq('unchanged_inherited_zero_closure',J('source_zero_exclusion/current/INHERITED_SOURCE_CLOSURE.json'),z);
 eq('historical_closure_resolution',resolution.historical_source_closures,{first_departure:f,zero_exclusion:z});
 eq('historical_graph_union',{...f.graph,...z.graph},g.graph);
 check('historical_pending_labels_not_rewritten',f.accepted_inputs===51&&f.pending_inputs===2&&z.accepted_inputs===51&&z.pending_inputs===3&&f.native_acceptance===null&&z.native_acceptance===null&&resolution.historical_source_freeze_labels_unchanged===true);
 eq('separate_current_admission',resolution.current_fifteenth_admission.commit,admission);
 eq('current54_row_resolution',resolution.current_accepted_row,row);
 check('distinct_targets_pending',resolution.native_acceptance_of_new_targets===null&&g.native_acceptance===null&&g.new_object===null);
 const handoff=J('ACCEPTED54_HANDOFF.json');
 check('accepted54_handoff',handoff.status==='GENUINE_ACCEPTED54_FIFTEENTH_INPUT_BINDING'&&handoff.root_fifteenth_acceptance_commit===admission&&handoff.original53_records_and_providers_unchanged&&handoff.Fifth_dependency===false&&!handoff.new_consumers_accepted);
 eq('handoff_original_manifest',handoff.original53_manifest_sha256,F('original53/accepted_imports.json').sha256);eq('handoff_current_manifest',handoff.accepted54_manifest_sha256,F('accepted_imports.json').sha256);
 eq('operative_manifest_descriptor',pins.closure,{file:'accepted_imports.json',sha256:F('accepted_imports.json').sha256,expected_import_count:54});
 eq('required_current_status',requirements.required_status,'PASS_FOURTEEN_FIRST_DEPARTURE_ZERO_EXCLUSION54_SOURCE_CONTROL_REVIEW_INACTIVE');
 eq('required_scope',requirements.approved_scope,scope);eq('required_limits',requirements.limits,limits);
 check('current_approval_not_self_authored',requirements.current_target_native_approval===null&&J('FINALIZATION_CONTRACT.json').root_only_dispatch_and_intake&&J('READINESS.json').current_independent_control_review===null);
 const policy=J('OUTPUT_AND_PRESERVATION_POLICY.json');eq('exact_two_projected_objects',policy.exact_new_object_paths,targets.map(t=>'r64-fourteen-first-departure-zero-exclusion-native/objects/'+t.module.replaceAll('.','/')+'.olean'));
 for(const t of targets){const n='r64-fourteen-first-departure-zero-exclusion-native/lean/'+t.module.replaceAll('.','/')+'.lean',a='r64-fourteen-first-departure-zero-exclusion-native/lean/Audits/'+t.module.split('.').at(-1)+'.lean';eq('projection_source:'+t.module,policy.post_seal_projection_expectations[n],{bytes:t.source_bytes,sha256:t.source_sha256});eq('projection_audit:'+t.module,policy.post_seal_projection_expectations[a],{bytes:t.audit_bytes,sha256:t.audit_sha256});}
 check('original_endpoints_untouched',policy.new_original_log_acquisitions===0&&policy.new_original_artifact_acquisitions===0&&policy.new_native_attempts===0);
 const failed=checks.filter(x=>!x.pass);
 return {schema:1,status:failed.length?'FAIL_CURRENT_DEPARTURE_ZERO54_DATA':'PASS_CURRENT_DEPARTURE_ZERO54_DATA',scope,check_count:checks.length,checks,failed,qualification:'Pure DATA author verification. No project/controller/helper/AST/Lean/model/provider/ref execution and no current independent control approval.',execution:{native:0,controller:0,project_helpers:0,AST:0,models:0,original_provider_requests:0,ref_mutations:0}};
}
