/* Pure DATA checker. No project code, AST, provider, model, or native process is invoked. */
function verifyOutputQualification54Gate(files, rows, H) {
  const checks=[];
  const check=(id,ok)=>checks.push({id,passed:ok===true});
  const eq=(id,a,b)=>check(id,H.canon(a)===H.canon(b));
  const J=n=>JSON.parse(files[n]);
  const F=s=>H.fingerprint(s);
  const sha=s=>F(s).sha256;
  const fp=n=>F(files[n]);
  const getLine=(text,name)=>text.split('\n').find(s=>s.startsWith(name+' = '));
  const pins=J('gate_pins.json'), req=J('CONTROL_REVIEW_REQUIREMENTS.json');
  const baseline=J('ACTUAL54_BASELINE_PRESERVATION.json');
  const oldpins=J('prior_failed54/gate_pins.json'), oldreview=J('prior_failed54/INDEPENDENT_CONTROL_REVIEW.json');
  const scope={accepted_inputs:54,new_modules:2,new_endpoints:2,native_stages:6};
  const status='PASS_FOURTEEN_FIRST_DEPARTURE_OUTPUT_QUALIFICATION54_SOURCE_CONTROL_REVIEW_INACTIVE';
  const prefix='P196.Actual196NongrowthAdjacency.';
  const first=prefix+'OuterElevenTenEightSeventeenFourteenNineFirstDeparture';
  const second=prefix+'OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion';
  const currentSource='current_source/draft/OuterElevenTenEightSeventeenFourteenNineFirstDeparture.lean.txt';
  const currentAudit='current_source/draft/FullTypeAudit.lean.txt';
  const code=files['run_gate.py'], workflow=files['WORKFLOW.yml'];
  const oldcode=files['prior_failed54/run_gate.py'], oldworkflow=files['prior_failed54/WORKFLOW.yml'];
  const map=new Map(rows.map(r=>[r.path,r]));
  eq('scope',pins.new_scope,scope);eq('required-scope',req.approved_scope,scope);
  check('disabled-current-only',pins.enabled===false&&pins.activation_blockers.length>0);
  check('current-control-is-pending',J('INDEPENDENT_CONTROL_REVIEW.json').status==='PENDING_GENUINE_CURRENT_INDEPENDENT_CONTROL_REVIEW');
  check('exact-review-status',req.required_status===status);
  check('current-schema',pins.schema==='p196-r64-fourteen-first-departure-output-qualification-native-v1');
  check('current-route',pins.proposed_branch==='research/f86-fourteen-first-departure-output-qualification-native-20261225');
  check('current-workflow-route',pins.proposed_workflow==='.github/workflows/research-f86-fourteen-first-departure-output-qualification-native-20261225.yml');
  eq('resources',pins.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864});
  eq('runtime-unchanged',pins.runtime,oldpins.runtime);
  const claim=J('ACTUAL_NATIVE_CLAIM.json').task;
  eq('claim-requirements',claim,req.current_claim);
  check('claim-task-owner-fence',claim.taskId==='p196-r64-first-departure-output-qualification-native-54-2-2'&&claim.agentNumber===64&&claim.owner==='bowen'&&claim.fence===1&&pins.native_task_fence===1);
  check('claim-real-snapshot',claim.updatedAt===1798333692618&&claim.expiresAt===1798334592618&&claim.status==='active'&&claim.resultEventId===null);
  check('snapshot-not-live-authority',J('FINALIZATION_CONTRACT.json').snapshot_is_not_a_live_lease_claim===true);
  check('root-only-current-finalization',J('FINALIZATION_CONTRACT.json').root_only_dispatch_and_intake===true);
  eq('finalization-current-scope',J('FINALIZATION_CONTRACT.json').scope,scope);
  check('finalization-current-roles',J('FINALIZATION_CONTRACT.json').current_control_author==='Audit'&&J('FINALIZATION_CONTRACT.json').current_control_reviewer==='Root');
  eq('seven-code-paths',req.code_files,['run_gate.py','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','original53/run_gate.py','original53/original51/run_gate.py','original53/original51/original50/run_gate.py']);
  for(const name of req.code_files)eq('approved-code:'+name,req.approved_code_sha256[name],pins.files[name]);
  const rowPaths=rows.map(r=>r.path).sort();
  eq('actual-row-universe',rowPaths,[...Object.keys(pins.files),'gate_pins.json'].sort());
  check('rows-unique',map.size===rows.length);
  eq('requirements-counts',[req.current_file_count,req.pin_count,req.immutable_approval_count],[rows.length,rows.length-1,rows.length-2]);
  eq('descriptor-exact-keys',Object.keys(pins.control_review).sort(),['file','sha256']);
  eq('review-descriptor',pins.control_review,{file:'INDEPENDENT_CONTROL_REVIEW.json',sha256:pins.files['INDEPENDENT_CONTROL_REVIEW.json']});
  const excluded=new Set(['SOURCE_MANIFEST.json','BODY_BINDINGS.json','gate_pins.json','INDEPENDENT_CONTROL_REVIEW.json']);
  const bodyMap=J('BODY_BINDINGS.json');
  eq('complete-body-maps',bodyMap,J('SOURCE_MANIFEST.json'));
  eq('body-map-exclusion',bodyMap.excluded_paths,[...excluded].sort());
  eq('body-map-complete-rows',bodyMap.rows,rows.filter(r=>!excluded.has(r.path)));
  for(const r of rows){
    check('regular-mode:'+r.path,r.mode==='100644');
    check('safe-path:'+r.path,!r.path.startsWith('/')&&!r.path.split('/').some(x=>!x||x==='.'||x==='..')&&!r.path.includes('TRANSFER_PRIVATE'));
    check('complete-identity:'+r.path,Number.isSafeInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{64}$/.test(r.sha256)&&/^[0-9a-f]{40}$/.test(r.git_blob_sha1));
    if(r.path!=='gate_pins.json')eq('frozen-pin:'+r.path,pins.files[r.path],r.sha256);
  }
  const recipe=J('OUTPUT_QUALIFICATION_DATA_INPUT_RECIPE.json');
  eq('ordered-whole-text-inputs',Object.keys(files),recipe.files);
  check('recipe-real-current-paths',recipe.files.every(p=>map.has(p)));
  for(const name of recipe.files){
    const p=fp(name),r=map.get(name);
    eq('whole-current-body:'+name,p,{mode:r.mode,bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1});
  }
  eq('baseline-count',baseline.rows.length,2870);
  eq('baseline-universe',baseline.rows.map(r=>r.path).sort(),[...Object.keys(oldpins.files),'gate_pins.json'].sort());
  check('baseline-actual-commit',baseline.baseline_commit==='efa1e15406cf1a6f769a479aec0f32d1ca5c2e2a');
  check('baseline-tree',baseline.baseline_packet_tree==='2a6b4a0c946109e468becf5d5394c9ac27a0c37b');
  check('baseline-actual-pins',fp('prior_failed54/gate_pins.json').sha256==='bd9506655fbed23c42984211bc515a2bea3c370a55111a96227e82bed75f0269');
  check('baseline-genuine-control',fp('prior_failed54/INDEPENDENT_CONTROL_REVIEW.json').sha256==='5a744486d925c48213c8dff52c954a9dd53ba1415837ee912969db1490e4b5eb');
  check('baseline-active-status',oldpins.enabled===true&&oldreview.status==='PASS_FOURTEEN_FIRST_DEPARTURE_ZERO_EXCLUSION54_SOURCE_CONTROL_REVIEW_INACTIVE');
  eq('baseline-approved-scope',oldreview.approved_scope,scope);eq('baseline-approved-limits',oldreview.approved_limits,pins.limits);
  eq('baseline-whole-approval-map',oldreview.approved_immutable_input_sha256,Object.fromEntries(Object.entries(oldpins.files).filter(([n])=>n!=='INDEPENDENT_CONTROL_REVIEW.json')));
  for(const r of baseline.rows){
    const retained=map.get(r.retained_at);
    check('original-body-retained:'+r.path,!!retained&&retained.sha256===r.sha256&&retained.git_blob_sha1===r.git_blob_sha1&&retained.bytes===r.bytes&&retained.mode===r.mode);
    eq('original-pin-join:'+r.path,r.sha256,r.path==='gate_pins.json'?fp('prior_failed54/gate_pins.json').sha256:oldpins.files[r.path]);
  }
  function inverse(name,deltaName,originalName){
    const d=J(deltaName);let s=files[name];
    eq('delta-before:'+deltaName,d.before,F(files[originalName]));eq('delta-after:'+deltaName,d.after,F(s));
    for(let i=d.groups.length-1;i>=0;i--){const g=d.groups[i];const count=s.split(g.after).length-1;
      eq('inverse-occurrences:'+deltaName+':'+i,count,g.occurrences);s=s.split(g.after).join(g.before);}
    eq('whole-inverse:'+deltaName,s,files[originalName]);
    for(let i=0;i<d.groups.length;i++){const g=d.groups[i];eq('forward-occurrences:'+deltaName+':'+i,s.split(g.before).length-1,g.occurrences);s=s.split(g.before).join(g.after);}
    eq('whole-forward:'+deltaName,s,files[name]);return d.groups.length;
  }
  const c=inverse('run_gate.py','OUTPUT_QUALIFICATION_CONTROLLER_DELTA.json','prior_failed54/run_gate.py');
  const w=inverse('WORKFLOW.yml','OUTPUT_QUALIFICATION_WORKFLOW_DELTA.json','prior_failed54/WORKFLOW.yml');
  eq('current-delta-counts',[c,w],[9,2]);eq('required-current-delta-counts',[req.controller_inverse_groups,req.workflow_inverse_groups],[c,w]);
  inverse('run_gate.py','CONTROLLER_DELTA.json','original53/run_gate.py');
  inverse('WORKFLOW.yml','WORKFLOW_DELTA.json','original53/WORKFLOW.yml');
  for(const name of ['OUTPUT_QUALIFICATION_CONFIG_DELTA.json','CONFIG_DELTA.json']){
    const d=J(name),old=J(d.before_file),x=JSON.parse(JSON.stringify(pins));delete x.files;
    for(let i=d.groups.length-1;i>=0;i--){const g=d.groups[i];check('config-after-presence:'+name+':'+g.key,Object.hasOwn(x,g.key)===g.had_after);eq('config-after-value:'+name+':'+g.key,x[g.key]??null,g.after);if(g.had_before)x[g.key]=g.before;else delete x[g.key];}
    const want={...old};delete want.files;eq('config-whole-inverse:'+name,x,want);
  }
  eq('config-current-count',req.config_inverse_groups,J('OUTPUT_QUALIFICATION_CONFIG_DELTA.json').groups.length);
  const unit=s=>s.slice(s.indexOf('        def stage('),s.indexOf('        need(len(record["targets"])'));
  eq('native-complete-body',unit(code),unit(oldcode));eq('native-pin',F(unit(code)),J('OUTPUT_QUALIFICATION_NATIVE_BINDINGS.json').native);
  check('native3921',F(unit(code)).bytes===3921&&sha(unit(code))==='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4');
  eq('complete-restoration-through-main-unchanged',code.slice(code.indexOf('def bind_restored(')),oldcode.slice(oldcode.indexOf('def bind_restored(')));
  for(const name of ['runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','runtime_manifest.json','accepted_imports.json'])eq('restoration-input-unchanged:'+name,pins.files[name],oldpins.files[name]);
  eq('manifest54-whole-unchanged',files['accepted_imports.json'],files['prior_failed54/accepted_imports.json']);
  const manifest=J('accepted_imports.json');check('exact54-records',manifest.imports.length===54);
  check('Fifth-is-excluded',!manifest.imports.some(r=>r.module===prefix+'OuterElevenTenEightSeventeenFourteenFifthColumnSupport'));
  check('accepted-Fifteenth-present',manifest.imports.some(r=>r.module===prefix+'OuterElevenTenEightSeventeenFourteenFourFifteenthSupport'));
  const closure=J('EXACT_SOURCE_CLOSURE.json');eq('closure-counts',[closure.accepted_inputs,closure.new_modules,closure.endpoints,closure.native_stages,closure.total_nodes,closure.project_edges,closure.standard_edges],[54,2,2,6,56,92,5]);
  eq('current54-graph',closure.accepted_graph,Object.fromEntries(manifest.imports.map(r=>[r.module,r.imports])));
  eq('unchanged-target-selection',pins.targets[1],oldpins.targets[1]);
  eq('unchanged-Zero-source-authority',pins.source_authorities[second],oldpins.source_authorities[second]);
  eq('selected-target-metadata',pins.targets,J('SELECTED_TARGETS.json'));
  eq('two-target-order',pins.targets.map(t=>t.module),[first,second]);
  const sourceBindings=J('SOURCE_CURRENT_BINDINGS.json');eq('operative-authorities',sourceBindings.authorities,pins.source_authorities);
  const originalGroups=J('prior_failed54/SOURCE_CURRENT_BINDINGS.json').groups;
  eq('all-five-historical-source-grafts-preserved',sourceBindings.groups.slice(0,5),originalGroups);
  for(const g of sourceBindings.groups){
    eq('graft-complete-paths:'+g.prefix,rows.filter(r=>r.path.startsWith(g.prefix+'/')).map(r=>r.path.slice(g.prefix.length+1)).sort(),g.files.map(r=>r.path).sort());
    for(const r of g.files){const actual=map.get(r.current_path);check('graft-identity:'+r.current_path,!!actual&&actual.sha256===r.sha256&&actual.git_blob_sha1===r.git_blob_sha1&&actual.bytes===r.bytes&&actual.mode===r.mode);}
    eq('graft-tree:'+g.prefix,H.buildGitTree(g.files,H).sha,g.packet_tree);
  }
  const endpoints=J('ENDPOINTS.json').endpoints;check('two-endpoints',endpoints.length===2);
  for(let i=0;i<2;i++){
    const t=pins.targets[i],a=pins.source_authorities[t.module],review=J(a.file),auth=J(a.root_authentication_file),e=endpoints[i];
    eq('source-body-pin:'+i,fp(t.source_file).sha256,t.source_sha256);eq('source-body-size:'+i,fp(t.source_file).bytes,t.source_bytes);
    eq('audit-body-pin:'+i,fp(t.audit_file).sha256,t.audit_sha256);eq('audit-body-size:'+i,fp(t.audit_file).bytes,t.audit_bytes);
    eq('source-imports:'+i,[...files[t.source_file].matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),t.source_imports);
    eq('audit-imports:'+i,[...files[t.audit_file].matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),t.audit_imports);
    check('source-imports-accepted:'+i,t.source_imports.every(n=>Object.hasOwn(closure.accepted_graph,n)));
    eq('genuine-source-review-status:'+i,[review.schema,review.status],[1,'PASS_UNCOMPILED']);
    eq('genuine-source-review-pin:'+i,fp(a.file),{mode:a.mode,bytes:a.bytes,sha256:a.sha256,git_blob_sha1:a.git_blob_sha1});
    eq('review-binding-pin:'+i,fp(a.bindings_file),{mode:'100644',bytes:a.bindings_bytes,sha256:a.bindings_sha256,git_blob_sha1:a.bindings_git_blob_sha1});
    eq('actual-source-candidate:'+i,review.candidate.commit,a.candidate_commit);
    eq('source-review-identities:'+i,[review.source.bytes,review.source.sha256,review.audit.bytes,review.audit.sha256],[t.source_bytes,t.source_sha256,t.audit_bytes,t.audit_sha256]);
    eq('source-scope:'+i,review.exact_source_scope,{new_modules:1,endpoints:1});
    eq('source-telescope-counts:'+i,[review.original_binders,review.original_premises,review.conclusion_implications],[17,14,5]);
    eq('source-genuine-static-schema:'+i,review.static_verification,a.static_verification);
    check('full-old-conclusion-no-new-premise:'+i,review[a.retention_field]===true&&review.new_public_premises===0&&review.native_acceptance===null);
    const marker='theorem '+t.endpoints[0].split('.').pop(),src=files[t.source_file],aud=files[t.audit_file];
    check('unique-endpoint:'+i,src.split(marker).length===2&&aud.split('\nexample\n').length===2);
    const type=src.split(marker)[1].split(' := by')[0],auditType=aud.split('\nexample')[1].split(' :=')[0];
    eq('complete-source-type:'+i,type,review.complete_source_type);eq('complete-literal-audit-type:'+i,auditType,review.complete_literal_audit_type);
    eq('endpoint-complete-source-type:'+i,e.literal_type,type);eq('endpoint-complete-audit-type:'+i,e.audit_literal_type,auditType);
    eq('endpoint-telescope:'+i,e.public_telescope,review.public_telescope);
    check('initial-LF-and-original-binders:'+i,type.startsWith('\n')&&auditType.startsWith('\n')&&type.startsWith(e.public_telescope)&&auditType.startsWith(e.public_telescope)&&[...e.public_telescope.matchAll(/\([A-Za-z][A-Za-z0-9_]* :/g)].length===17&&[...e.public_telescope.matchAll(/\(h[A-Za-z0-9_]* :/g)].length===14);
    eq('old-full-source-contract-retained:'+i,type,J('prior_failed54/ENDPOINTS.json').endpoints[i].literal_type);
    eq('old-full-audit-contract-retained:'+i,auditType,J('prior_failed54/ENDPOINTS.json').endpoints[i].audit_literal_type);
    eq('exact-root-authentication-identity:'+i,fp(a.root_authentication_file),a.root_authentication_identity);
    eq('exact-root-authentication-schema:'+i,[auth.status,auth.review_commit,auth.candidate.commit],[a.root_authentication_status,a.review_commit,a.candidate_commit]);
    eq('root-auth-current-source-audit:'+i,[auth.source.sha256,auth.audit.sha256],[t.source_sha256,t.audit_sha256]);
    check('root-auth-not-control-or-native:'+i,auth.native_acceptance===false&&auth.control_approval===false);
    eq('source-print-target:'+i,[...src.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]),[t.endpoints[0].split('.').pop()]);
    eq('audit-print-target:'+i,[...aud.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]),t.endpoints);
    eq('literal-support-retained:'+i,e.literal_support,J('prior_failed54/ENDPOINTS.json').endpoints[i].literal_support);
  }
  const sr=J('current_source_review/INDEPENDENT_SOURCE_REVIEW.json');
  eq('minimal-source53-paired-native54',[sr.scope.accepted_inputs,sr.scope.pending_inputs,pins.new_scope.accepted_inputs],[53,0,54]);
  eq('current-source-review-real-records',[sr.static_verification.check_count,sr.static_verification.exact_author_check_count],[408,65]);
  let restored=files[currentSource];const ops=J('current_source/REPAIR_OPERATIONS.json');
  eq('repair-operation-kinds',ops.map(x=>x.kind),['identifier_qualification','identifier_qualification','provenance_comment']);
  for(let i=ops.length-1;i>=0;i--){eq('source-inverse-count:'+i,restored.split(ops[i].replacement).length-1,1);restored=restored.replace(ops[i].replacement,ops[i].old);}
  eq('exact-three-operation-source-inverse',restored,files['source_first_departure/draft/OuterElevenTenEightSeventeenFourteenNineFirstDeparture.lean.txt']);
  eq('full-audit-unchanged',files[currentAudit],files['source_first_departure/draft/FullTypeAudit.lean.txt']);
  const fr='failed_attempt/projected_originals/r64-fourteen-first-departure-zero-exclusion-native/';
  const run=J(fr+'evidence/run.json'),slots=J('failed_attempt/ORIGINAL_REQUEST_SLOTS.json');
  eq('actual-original-identity',[slots.actual_run,slots.actual_job,slots.actual_head,slots.attempt],[52032595975,160882392092,'efa1e15406cf1a6f769a479aec0f32d1ca5c2e2a',1]);
  eq('failed-native-real-counters',[run.status,run.native_launch_attempts,run.native_processes_started,run.targets.length,run.stages.length],['failed',1,1,0,1]);
  eq('failed-original-stage',[run.stages[0].module,run.stages[0].stage,run.stages[0].returncode,run.stages[0].status],[first,'compile',1,'failed']);
  eq('failed-run-pin',run.pins_sha256,fp('prior_failed54/gate_pins.json').sha256);
  eq('failed-source-original',files[fr+'lean/P196/Actual196NongrowthAdjacency/OuterElevenTenEightSeventeenFourteenNineFirstDeparture.lean'],restored);
  eq('closed-original-slots',[slots.LOG.attempts,slots.ART.attempts],[1,0]);
  eq('original-no-accepted-new-targets',slots.current_native_outcome.accepted_new_endpoints,0);
  eq('original-compile-log-hash',fp(fr+'evidence/OuterElevenTenEightSeventeenFourteenNineFirstDeparture.compile.log').sha256,run.stages[0].log_sha256);
  eq('original-saved-job-log',fp('failed_attempt/ORIGINAL_JOB_LOG.txt').sha256,slots.LOG.sha256);
  eq('original-failure-import-guards',[run.failure_postcheck.status,run.failure_postcheck.accepted_import_count,run.failure_postcheck.new_object_hashes],['passed',54,{}]);
  eq('original-failure-runtime-guards',[run.failure_runtime_postcheck.status,run.failure_runtime_postcheck.actual_entries,run.failure_runtime_postcheck.actual_records_sha256],['passed',5151,'8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229']);
  check('no-new-execution-or-intake',J('OUTPUT_QUALIFICATION_ROLES_AND_HISTORY.json').new_native_attempts===0&&J('OUTPUT_QUALIFICATION_ROLES_AND_HISTORY.json').new_original_requests===0);
  check('genuine-current-root-auth-bound',pins.source_authorities[first].root_authentication_commit==='b7c6112b224ab4b1c7bb19b9bbbf4d48e0512a9c');
  check('strict-fence-guard',code.includes('claim["fence"] == 1')&&code.includes('pins["native_task_fence"] == 1'));
  check('strict-current-control-guard',code.includes('review.get("status") == "'+status+'"'));
  check('fresh-task-guard',getLine(code,'TASK').includes(claim.taskId));
  check('old-native-no-rerun-policy',code.includes('"old_source_compilations": 0')||code.includes('"old_source_compilations":0'));
  check('compile-replay-audit-order',unit(code).indexOf('"compile"')<unit(code).indexOf('"official_replay"')&&unit(code).indexOf('"official_replay"')<unit(code).indexOf('"imported_audit"'));
  check('same-object-guard',unit(code).includes('Same-object imported audit identity changed'));
  check('stop-on-first-failure',unit(code).includes('raise RuntimeError("Actual stage failure: " + label)'));
  check('warning-and-autoimplicit-gates',unit(code).includes('-DwarningAsError=true')&&unit(code).includes('-DautoImplicit=false'));
  check('runtime-source-restoration-unchanged',code.includes('validate_original_authority(packet,pins,helper,restore)'));
  check('first-attempt-push',workflow.includes("github.run_attempt == 1")&&workflow.includes("GITHUB_RUN_ATTEMPT')!='1'"));
  check('permissions-no-write',workflow.includes('contents: read')&&workflow.includes('actions: read')&&!workflow.includes('contents: write'));
  check('outer-timeout-unchanged',workflow.includes('timeout-minutes: 150'));
  check('projection-after-sealing',workflow.indexOf("with zipfile.ZipFile(out,'w'")<workflow.indexOf('text_targets={'));
  check('projection-bounds-unchanged',(workflow.match(/16\*1024\*1024/g)||[]).length===2);
  check('projection-failure-keeps-archive',workflow.includes('Projection failure never changes the sealed artifact or native acceptance.')&&workflow.includes('if: always()'));
  const pol=J('OUTPUT_AND_PRESERVATION_POLICY.json');
  eq('projection-exact-member-count',pol.post_seal_projection_paths.length,15);
  for(const [p,x]of Object.entries(pol.post_seal_projection_expectations)){
    check('exact-projected-path:'+p,workflow.includes(JSON.stringify(p)+':'));
    if(x)check('exact-projected-identity:'+p,workflow.includes(JSON.stringify(p)+':'+JSON.stringify(x)));
  }
  check('unused-route-remains-root-check',J('FINALIZATION_CONTRACT.json').future_preflight_required===true);
  check('no-source-native-admission',J('OUTPUT_QUALIFICATION_SOURCE_AUTHORITY.json').compiled_current_source===false);
  const failed=checks.filter(x=>!x.passed);
  return {schema:1,status:failed.length?'FAIL':'PASS',scope,current_file_count:rows.length,whole_input_count:recipe.files.length,
    controller_inverse_groups:c,workflow_inverse_groups:w,config_inverse_groups:req.config_inverse_groups,
    check_count:checks.length,failed,checks,execution:{project_controller:0,project_helpers:0,Python_AST:0,Lean:0,model:0,native:0,original_requests:0,ref_mutations:0}};
}
