function verifyThirteenthReflexivity49Gate(I,H) {
  const F=I.files, rows=I.rows.slice().sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0), index=new Map(rows.map(r=>[r.path,r]));
  const checks=[]; const fp=H.fingerprint, canon=H.canon;
  const ck=(id,passed)=>checks.push({id,passed:!!passed});
  const eq=(id,a,b)=>ck(id,canon(a)===canon(b));
  const j=n=>JSON.parse(F[n]);
  const pins=j('gate_pins.json'),scope={accepted_inputs:49,new_modules:3,new_endpoints:3,native_stages:9};
  const limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
  const prefix='prior/alias48_actual/',old=j(prefix+'gate_pins.json'),oldReview=j(prefix+'INDEPENDENT_CONTROL_REVIEW.json');
  const ctl=F['run_gate.py'],workflow=F['WORKFLOW.yml'];
  const module='P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTwelfthZero';
  const endpoint=module+'.actual196_0001000_ten_eight_eighteen_twelfth_zero';
  const originalHead='2ba372005161b11fd639de27e7e833b940f2a10a';
  const sourceCommit='fc1cffbc22dd89ac12d6555258fbcdabf0d01dcb';
  const reviewCommit='2292b81c3defb7364fef3c9dc20ee0ee6770f4bf';
  const admissionCommit='2ce58e951367a85a4e502c1ff9096873ae1da20c';
  const targets=pins.targets,order=[
    'P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenThirteenthSupport',
    'P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenFourteenExclusion',
    'P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenFourteenthSupport'];
  const req=j('CONTROL_REVIEW_REQUIREMENTS.json'),recipe=j('REFLEXIVITY_DATA_INPUT_RECIPE.json');
  const reqStatus='PASS_EIGHT18_THIRTEENTH_REFLEXIVITY49_SOURCE_CONTROL_REVIEW_INACTIVE';
  const imports=t=>[...t.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
  const native=c=>c.slice(c.indexOf('        def stage('),c.indexOf('        need(len(record["targets"])'));
  const between=(s,a,b)=>s.slice(s.indexOf(a),s.indexOf(b,s.indexOf(a)));
  const pinspec=(id,b,r)=>{const p=fp(b);for(const k of ['bytes','sha256','git_blob_sha1','mode'])ck(id+'/'+k,p[k]===r[k]);};
  ck('rows/unique',index.size===rows.length);
  ck('rows/safe',rows.every(r=>r.path&&!r.path.startsWith('/')&&!r.path.includes('\\')&&!r.path.split('/').includes('..')&&r.path!=='TRANSFER_PRIVATE.json'));
  ck('pins/disabled',pins.enabled===false);
  ck('pins/schema',pins.schema==='p196-r64-eight18-thirteenth-reflexivity-native-v1');
  eq('pins/scope',pins.new_scope,scope);eq('pins/limits',pins.limits,limits);eq('pins/runtime-exact',pins.runtime,old.runtime);
  eq('pins/review-two-keys',Object.keys(pins.control_review).sort(),['file','sha256']);
  ck('pins/pending-approval',j('INDEPENDENT_CONTROL_REVIEW.json').status==='PENDING_INDEPENDENT_CURRENT_CONTROL_REVIEW');
  ck('pins/three-blockers',pins.activation_blockers.length===3);
  ck('pins/route',pins.proposed_branch==='research/f86-eight18-thirteenth-reflexivity-native-20261225'&&pins.proposed_workflow==='.github/workflows/research-f86-eight18-thirteenth-reflexivity-native-20261225.yml');
  eq('pins/target-order',targets.map(t=>t.module),order);ck('pins/accepted-twelfth-not-selected',!targets.some(t=>t.module===module));
  eq('pins/source-commits',pins.new_source_commits,[sourceCommit]);eq('pins/review-commits',pins.new_source_review_commits,[reviewCommit]);
  eq('pins/full-file-set',Object.keys(pins.files).sort(),rows.filter(r=>r.path!=='gate_pins.json').map(r=>r.path).sort());
  for(const r of rows){ck('row/mode/'+r.path,r.mode==='100644');ck('row/valid-identities/'+r.path,Number.isInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{40}$/.test(r.git_blob_sha1)&&/^[0-9a-f]{64}$/.test(r.sha256));ck('row/pin/'+r.path,r.path==='gate_pins.json'?fp(F[r.path]).sha256===r.sha256:pins.files[r.path]===r.sha256);}
  for(const n of recipe.whole_text_paths){ck('whole/present/'+n,typeof F[n]==='string'&&index.has(n));if(typeof F[n]==='string'&&index.has(n))pinspec('whole/'+n,F[n],index.get(n));}
  ck('recipe/count',recipe.whole_text_count===recipe.whole_text_paths.length&&recipe.whole_text_count===Object.keys(F).length);
  ck('recipe/unique-order',new Set(recipe.whole_text_paths).size===recipe.whole_text_count&&recipe.whole_text_paths[0]==='gate_pins.json');
  eq('recipe/complete-input-order',Object.keys(F),recipe.whole_text_paths);
  eq('recipe/no-project-execution',recipe.execution,{controller:0,helper:0,Python_AST:0,Lean:0,replay:0,model:0,original_endpoint:0,ref:0});
  const exclusions=['SOURCE_MANIFEST.json','BODY_BINDINGS.json','gate_pins.json','INDEPENDENT_CONTROL_REVIEW.json'];
  for(const n of ['SOURCE_MANIFEST.json','BODY_BINDINGS.json']){const b=j(n);eq('manifest/exclusions/'+n,b.exclusions,exclusions);eq('manifest/rows/'+n,b.files,rows.filter(r=>!exclusions.includes(r.path)));}
  ck('requirements/status',req.required_approval_status===reqStatus);
  eq('requirements/scope',req.scope,scope);eq('requirements/limits',req.limits,limits);
  ck('requirements/counts',req.current_file_count===rows.length&&req.pin_count===rows.length-1&&req.immutable_approval_count===rows.length-2);
  eq('requirements/two-key-descriptor',req.operative_review_descriptor_exact_keys,['file','sha256']);
  ck('requirements/code18',req.approved_code_files.length===18);
  for(const n of req.approved_code_files)ck('code/pin/'+n,req.approved_code_sha256[n]===pins.files[n]);
  eq('code/historical-list',req.approved_code_files.slice().sort(),Object.keys(oldReview.approved_code_sha256).sort());
  ck('old/pins-sha',fp(F[prefix+'gate_pins.json']).sha256==='614758ba37b8fe3f4bbcbcea0674bcc1b0fbbd8d19c6b4ed866fd7dcc7b4dc1b');
  ck('old/review-sha',fp(F[prefix+'INDEPENDENT_CONTROL_REVIEW.json']).sha256==='c0fe854c90d18dacc0ee2bee98abbe6c50b106f5fc64cc89e5ef18c539dd881f');
  ck('old/review-candidate',oldReview.candidate.commit==='be7dd4fd86473e649c066b7de38236df559dbdfa');
  eq('old/approved-scope',oldReview.approved_scope,old.new_scope);eq('old/approved-limits',oldReview.approved_limits,limits);
  eq('old/approved-immutables',oldReview.approved_immutable_input_sha256,Object.fromEntries(Object.entries(old.files).filter(([n])=>n!=='INDEPENDENT_CONTROL_REVIEW.json')));
  eq('old/approved-code',oldReview.approved_code_sha256,Object.fromEntries(req.approved_code_files.map(n=>[n,old.files[n]])));
  ck('old/approved-workflow',oldReview.approved_workflow_sha256===old.files['WORKFLOW.yml']);
  ck('old/approved-handoff',oldReview.approved_input_handoff_sha256===old.files['ACCEPTED48_HANDOFF.json']);
  eq('old/approved-closure',oldReview.approved_operative_closure,old.closure);
  const originalRows=j('ACTUAL_ALIAS48_BASELINE_ROWS.json'),preserve=j('ACTUAL_ALIAS48_BASELINE_PRESERVATION.json');
  ck('old/3013-originals',originalRows.length===3013&&preserve.files.length===3013);
  ck('old/actual-head-tree',preserve.baseline_commit===originalHead&&preserve.baseline_packet_tree==='1453e5a78aca5fce28650c8980709f407e6ecac0');
  ck('old/reconstructed-tree',H.buildGitTree(originalRows,H).sha===preserve.baseline_packet_tree);
  const oldIndex=new Map(originalRows.map(r=>[r.path,r]));
  for(const r of preserve.files){const p=index.get(r.current_path),o=oldIndex.get(r.original_path);ck('old/preservation-path/'+r.original_path,r.current_path===r.original_path||r.current_path===prefix+r.original_path);eq('old/preservation-row/'+r.original_path,p&&{...p,path:r.original_path},o);ck('old/operative-pin/'+r.original_path,r.sha256===(r.original_path==='gate_pins.json'?fp(F[prefix+'gate_pins.json']).sha256:old.files[r.original_path]));}
  ck('old/preservation-unique',new Set(preserve.files.map(r=>r.current_path)).size===3013);
  const aliasPreservationIndex=new Map(preserve.files.map(r=>[r.original_path,r.current_path]));
  for(const map of ['ACTUAL47_BASELINE_PRESERVATION.json','ACTUAL_F4_BASELINE_PRESERVATION.json']){
    const d=j(map);for(const r of d.files){const selected=map==='ACTUAL_F4_BASELINE_PRESERVATION.json'?aliasPreservationIndex.get(r.current_path):r.current_path;const p=index.get(selected);ck('retained-map/'+map+'/'+r.original_path,!!p&&p.sha256===r.sha256&&p.bytes===r.bytes&&p.git_blob_sha1===r.git_blob_sha1&&p.mode===r.mode);}
  }
  for(const [deltaName,file] of [['REFLEXIVITY_CONTROLLER_DELTA.json','run_gate.py'],['REFLEXIVITY_WORKFLOW_DELTA.json','WORKFLOW.yml']]){
    const d=j(deltaName),prior=F[d.baseline_file];let value=prior;
    pinspec('delta/before/'+file,prior,d.before);pinspec('delta/after/'+file,F[file],d.after);
    for(let k=0;k<d.groups.length;k++){const g=d.groups[k];ck('delta/forward-count/'+file+'/'+k,value.split(g.before).length-1===g.occurrences&&g.before.length>0&&g.after.length>0);value=value.split(g.before).join(g.after);}
    eq('delta/whole-forward/'+file,value,F[file]);
    for(let k=d.groups.length-1;k>=0;k--){const g=d.groups[k];ck('delta/inverse-count/'+file+'/'+k,value.split(g.after).length-1===g.occurrences);value=value.split(g.after).join(g.before);}
    eq('delta/whole-inverse/'+file,value,prior);
  }
  const config=j('REFLEXIVITY_CONFIG_DELTA.json');let restored=JSON.parse(JSON.stringify(config.after));
  for(const g of config.groups){eq('config/after/'+g.field,config.after[g.field],g.after);if(g.before_present)restored[g.field]=g.before;else delete restored[g.field];}
  eq('config/whole-inverse',restored,config.before);
  eq('config/current-nonfiles',config.after,Object.fromEntries(Object.entries(pins).filter(([k])=>k!=='files')));
  eq('config/prior-nonfiles',config.before,Object.fromEntries(Object.entries(old).filter(([k])=>k!=='files')));
  eq('delta/group-counts',req.inverse_groups,{controller:j('REFLEXIVITY_CONTROLLER_DELTA.json').groups.length,workflow:j('REFLEXIVITY_WORKFLOW_DELTA.json').groups.length,config_non_file:config.groups.length});
  eq('native/exact-unit',native(ctl),native(F[prefix+'run_gate.py']));
  ck('native/3921-cf701',fp(native(ctl)).bytes===3921&&fp(native(ctl)).sha256==='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4');
  for(const n of ['runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py'])ck('native/unchanged-helper/'+n,pins.files[n]===old.files[n]);
  let historical=between(ctl,'def validate_original48_authority(','def validate_original_authority(');
  historical=historical.replace('def validate_original48_authority(','def validate_original_authority(').split('PRIOR48_TARGETS').join('EXACT_TARGETS').split('packet / "prior/alias48_actual/accepted_imports.json"').join('packet / "accepted_imports.json"').split('packet / "prior/alias48_actual/EXACT_SOURCE_CLOSURE.json"').join('packet / "EXACT_SOURCE_CLOSURE.json"');
  eq('controller/historical48-validator-exact',historical,between(F[prefix+'run_gate.py'],'def validate_original_authority(','def preflight('));
  eq('controller/current49-validator-exact',between(ctl,'def validate_original_authority(','def preflight('),F['author_design/ORIGINAL49_AUTHORITY_BODY.py.txt']+'\n');
  ck('controller/current-claim-guard',ctl.includes('claim["fence"] == pins.get("native_task_fence") == 1'));
  ck('controller/actual-task',ctl.includes("TASK = 'p196-r64-eight18-thirteenth-reflexivity-native-49-3-3'"));
  ck('controller/49-restoration',ctl.includes('len(intake["modules"]) == 49'));
  ck('controller/three-nine-terminal',ctl.includes('len(record["targets"]) == 3 and len(record["stages"]) == 9')&&ctl.includes('record["native_processes_started"] == 9 and record["native_launch_attempts"] == 9'));
  ck('controller/source513-scope49',ctl.includes('"prospective_native_stages": 9')&&ctl.includes('read_json(packet / "CURRENT_NATIVE_ADMISSION_BINDING.json")'));
  ck('controller/current-approved-handoff',ctl.includes('review.get("approved_input_handoff_sha256") == files["ACCEPTED49_HANDOFF.json"]'));
  ck('controller/only-approved-code',ctl.includes('review.get("approved_code_sha256") == {name: files[name] for name in CODE}'));
  ck('controller/complete-immutable-approval',ctl.includes('review.get("approved_immutable_input_sha256") == immutable'));
  ck('controller/no-stale-current-closure',ctl.includes('"expected_import_count": 49'));
  const claim=j('ACTUAL_NATIVE_CLAIM.json'),originalClaim=j('NATIVE49_OWNERSHIP_ORIGINAL.json');
  eq('claim/exact-original-snapshot',claim.task,originalClaim.task);
  ck('claim/identity-fence',claim.task.taskId==='p196-r64-eight18-thirteenth-reflexivity-native-49-3-3'&&claim.task.agentNumber===64&&claim.task.owner==='bowen'&&claim.task.fence===pins.native_task_fence&&claim.task.fence===1);
  ck('claim/actual-issuance',claim.task.updatedAt===1798326998356&&claim.task.expiresAt===1798327898356&&claim.task.expiresAt-claim.task.updatedAt===900000);
  ck('claim/status-null',claim.task.status==='active'&&claim.task.resultEventId===null&&claim.snapshot_not_live_lease_assertion===true&&claim.native_authorization===false);
  eq('claim/scope',claim.scope,scope);
  const admission=j('accepted_twelfth/ROOT_NATIVE_ACCEPTANCE.json'),component=j('TWELFTH_ACCEPTED_COMPONENT.json'),adapter=j('TWELFTH_PROVIDER_ADAPTER.json');
  const a=admission.targets[0],raw=component.raw_source_record,row=component.row;
  ck('admission/whole-pin',fp(F['accepted_twelfth/ROOT_NATIVE_ACCEPTANCE.json']).sha256==='d352817a8d206e389167a5fa3df0d587625970b2239956d3ec7feceeaf2fd20e'&&fp(F['accepted_twelfth/ROOT_NATIVE_ACCEPTANCE.json']).bytes===34213);
  ck('admission/genuine-schema',admission.schema===1&&admission.status==='GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION'&&admission.root_owner===64&&admission.P196==='UNDECIDED');
  ck('admission/integer-counts',admission.accepted_modules===1&&admission.accepted_endpoints===1&&admission.accepted_inputs_before===48&&admission.branch_closure_count_after===49&&admission.global_union_count_claimed===false);
  eq('admission/sole-target',[a.module],[module]);eq('admission/sole-endpoint',a.endpoints,[endpoint]);
  eq('admission/old-target-identity',Object.fromEntries(Object.keys(old.targets[0]).map(k=>[k,a[k]])),old.targets[0]);
  eq('admission/component-full-receipt',component.root_acceptance,admission);
  ck('admission/component-commit',component.root_acceptance_commit===admissionCommit);
  eq('admission/source-original',raw.source,a.source);eq('admission/object-original',raw.object,a.object);
  eq('admission/target-record',raw.original_target_record,a);eq('admission/authority-record',raw.original_acceptance,component.authority);
  eq('admission/authority-original-run',component.authority.original,admission.original_run);eq('admission/authority-qualifications',component.authority.qualifications,admission.qualifications);
  ck('admission/authority-sha',component.authority.commit===admissionCommit&&component.authority.sha256===fp(F['accepted_twelfth/ROOT_NATIVE_ACCEPTANCE.json']).sha256);
  const adapted={...raw,source:{...raw.source,git_blob:raw.source.git_blob_sha1,original_mode:raw.source.original_permission_mode},object:{...raw.object,git_blob:raw.object.git_blob_sha1,original_mode:raw.object.original_permission_mode}};
  eq('admission/provider-adapter-only-aliases',row,adapted);eq('admission/adapter-input',adapter.original_record,raw);eq('admission/adapter-output',adapter.operative_record,row);
  ck('admission/adapter-qualifications',adapter.all_original_fields_preserved===true&&adapter.resolver_unchanged===true&&adapter.original48_records_or_providers_changed===false);
  ck('admission/null-replay-trace',row.trace_sha256===null&&row.canonical_replay_key===null&&a.trace_sha256===null&&a.canonical_replay_key===null);
  for(const role of ['source','audit','object']){
    const p=a[role],n=component.product_files[role],r=index.get(n);
    ck('admission/mode/'+role,p.mode==='100644'&&p.original_zip_mode===33188&&p.original_permission_mode===420);
    ck('admission/provider/'+role,p.kind==='repository_file'&&p.repository==='taco-jpg/p196-algorithm'&&p.commit==='35b11e69eb1705e7766b41d86c74a6b3e46dbe0c');
    ck('admission/product-row/'+role,!!r&&r.bytes===p.bytes&&r.sha256===p.sha256&&r.git_blob_sha1===p.git_blob_sha1);
    ck('admission/crc-pin/'+role,/^[0-9a-f]{8}$/.test(p.crc32));
    if(role!=='object')pinspec('admission/whole/'+role,F[n],{bytes:p.bytes,sha256:p.sha256,git_blob_sha1:p.git_blob_sha1,mode:p.mode});
  }
  ck('admission/object-exact',a.object.bytes===6023432&&a.object.sha256==='857b9cbe98b16eeeafc1438aa53f7283cb9c97436c318345b57b264caf92ad06'&&a.object.git_blob_sha1==='e2a204cb9d2004c1f205342fc8fe7a5420143014'&&a.object.crc32==='87cf2839');
  const source=F[component.product_files.source],audit=F[component.product_files.audit],marker='theorem '+endpoint.split('.').pop();
  eq('admission/source-complete-type',source.split(marker)[1].split(' := by')[0],a.complete_source_type);
  eq('admission/audit-complete-type',audit.split('\nexample')[1].split(' :=')[0],a.complete_literal_audit_type);
  eq('admission/original-telescope',a.complete_source_type.split(' :\n')[0],a.public_telescope);eq('admission/audit-telescope',a.complete_literal_audit_type.split(' :\n')[0],a.public_telescope);
  ck('admission/original17-14-five',a.original_binders===17&&a.original_premises===14&&a.conclusion_implications===5&&a.additional_public_premises===0);
  eq('admission/source-imports',imports(source),a.source_imports);eq('admission/audit-imports',imports(audit),[module]);
  const originalRoot='alias_attempt/selected_originals/r64-eight18-alias-repair-native/',run=j(originalRoot+'evidence/run.json');
  ck('original/run-identity',admission.original_run.run===52022083425&&admission.original_run.job===160848540719&&admission.original_run.attempt===1&&admission.original_run.head===originalHead&&run.source_commit===originalHead);
  ck('original/receipt-pin',fp(F[originalRoot+'evidence/run.json']).sha256===admission.native_receipt.sha256&&admission.native_receipt.sha256==='53df61c8920a0b9518fe829fccab73375b49c70eb2152df9c9d05fcca2f86bb1');
  eq('original/scope',run.scope,old.new_scope);ck('original/failed-aggregate',run.status==='failed'&&admission.original_run.status==='failure');
  ck('original/only-one-prefix',run.targets.length===1&&run.stages.length===4&&run.native_processes_started===4&&run.native_launch_attempts===4);
  eq('original/target-order',run.stages.map(s=>[s.module,s.stage]),[[module,'compile'],[module,'official_replay'],[module,'imported_audit'],[order[0],'compile']]);
  eq('original/stages-exact',run.stages.slice(0,3),a.stages);eq('original/failed-stage-exact',run.stages[3],admission.failed_next_original_stage);
  eq('original/runtime',run.runtime,pins.runtime);eq('original/admission-runtime',admission.runtime,pins.runtime);
  ck('original/unknowns',admission.original_compiler_binary_sha256===null&&admission.original_full_std_inventory===null&&run.original_compiler_binary_sha256===null&&run.original_full_std_inventory===null);
  ck('original/no-old-processes',run.old_source_compilations===0&&run.old_replays===0&&run.version_probes===0&&run.canonical_key_updates===0&&run.canonical_activation===false);
  ck('original/no-later-attempts',admission.failed_next.later_modules_unattempted===2&&admission.failed_next.module===order[0]&&admission.failed_next.compile_returncode===1);
  for(let i=0;i<4;i++){
    const s=run.stages[i],pc=s.postcheck,log=F[originalRoot+'evidence/'+s.log];
    ck('original/log/'+i,fp(log).sha256===s.log_sha256);
    ck('original/stage-status/'+i,i<3?s.returncode===0&&s.status==='passed':s.returncode===1&&s.status==='failed');
    if(i<3)eq('original/command/'+i,Object.fromEntries(Object.keys(admission.exact_native_commands[i]).map(k=>[k,s[k]])),admission.exact_native_commands[i]);
    ck('original/accepted48/'+i,pc.status==='passed'&&pc.accepted_import_count===48&&pc.actual_link_count===48&&pc.restored_objects.status==='passed'&&pc.restored_objects.count===48&&pc.failures.length===0&&pc.mode_failures.length===0);
    eq('original/same-object/'+i,pc.new_object_hashes,{[module.replaceAll('.','/')+'.olean']:a.object.sha256});
    ck('original/runtime5151/'+i,pc.runtime.status==='passed'&&pc.runtime.declared_records===5145&&pc.runtime.actual_entries===5151&&pc.runtime.manifest_sha256==='7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'&&pc.runtime.actual_records_sha256===pc.runtime.expected_records_sha256&&pc.runtime.expected_records_sha256==='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229'&&pc.runtime.missing.length===0&&pc.runtime.extra.length===0&&pc.runtime.changed.length===0);
    if(i<2)eq('original/empty-compile-replay/'+i,log,'');
    if(i===2){const m=log.match(/depends on axioms:\s*\[([^\]]*)\]/s);eq('original/imported-axioms',m&&m[1].split(',').map(x=>x.trim()),['propext','Classical.choice','Quot.sound']);ck('original/no-sorry',!log.includes('sorryAx'));}
    if(i===3)ck('original/exact-failure',s.log_sha256==='97b016d3031779bc3937cc9041ef35c59810850be152e1808603bc3242afb260'&&log.includes('14 ≤ 14'));
  }
  ck('original/closed-slots',admission.original_run.log_attempts===1&&admission.original_run.artifact_attempts===1&&admission.original_run.artifact_closed===true&&admission.original_run.artifact_id===17940823419);
  ck('original/log-transport-honest',admission.original_run.log_outcome.includes('Transport closed')&&admission.original_run.log_outcome.includes('no retry'));
  ck('original/raw-archive-qualification',admission.original_selected_custody.whole_outer_and_inner_carriers_locally_preserved===true&&admission.original_selected_custody.full_carriers_in_this_Git_commit===false);
  ck('original/root-data9352',admission.root_data_review.checks===9352&&admission.root_data_review.native_execution_by_verifier===0&&fp(F['alias_attempt/ROOT_ORIGINAL_NATIVE_CHECKS.json']).sha256===admission.root_data_review.sha256);
  const manifest=j('accepted_imports.json'),priorManifest=j(prefix+'accepted_imports.json');
  eq('manifest/unchanged48-records',manifest.imports.slice(0,48),priorManifest.imports);
  eq('manifest/new49th-record',manifest.imports[48],row);ck('manifest/exact49',manifest.imports.length===49);
  eq('manifest/unchanged-provider-catalog',manifest.providers,priorManifest.providers);eq('manifest/accepted-root',manifest.accepted_roots,[module]);
  const changed=['purpose','accepted_roots','imports','authority','twelfth_extension_authority'];
  eq('manifest/remaining-fields',Object.fromEntries(Object.entries(manifest).filter(([k])=>!changed.includes(k))),Object.fromEntries(Object.entries(priorManifest).filter(([k])=>!changed.includes(k))));
  eq('manifest/authority-extension',manifest.authority,{...priorManifest.authority,historical48_authority_unchanged:true,current_extension:'twelfth_extension_authority'});
  eq('manifest/twelfth-authority',manifest.twelfth_extension_authority,component.authority);
  ck('manifest/no-pending-inputs',manifest.pending_roots.length===0&&manifest.pending_producers.length===0&&manifest.context_conflicts.length===0);
  eq('pins/current-closure',pins.closure,{file:'accepted_imports.json',sha256:fp(F['accepted_imports.json']).sha256,expected_import_count:49});
  const graph=Object.fromEntries(manifest.imports.map(r=>[r.module,r.imports])),targetGraph=Object.fromEntries(targets.map(t=>[t.module,t.source_imports])),fullGraph={...graph,...targetGraph},closure=j('EXACT_SOURCE_CLOSURE.json');
  eq('closure/accepted',closure.accepted_graph,graph);eq('closure/targets',closure.target_graph,targetGraph);eq('closure/full',closure.graph,fullGraph);
  ck('closure/counts',closure.accepted_inputs===49&&closure.pending_inputs===0&&closure.new_modules===3&&closure.endpoints===3&&closure.native_stages===9&&closure.total_nodes===52&&Object.keys(fullGraph).length===52);
  ck('closure/edges',closure.project_edges===88&&closure.standard_edges===5&&Object.values(fullGraph).flat().filter(x=>x.startsWith('P196.')).length===88&&Object.values(fullGraph).flat().filter(x=>x==='Std').length===5);
  const done=new Set(),active=new Set();let graphGood=true;
  function visit(n){if(n==='Std')return;if(!(n in fullGraph)||active.has(n)){graphGood=false;return;}if(done.has(n))return;active.add(n);for(const c of fullGraph[n])visit(c);active.delete(n);done.add(n);}
  const available=new Set(Object.keys(graph));
  for(const t of targets){ck('closure/ordered-producer/'+t.module,t.source_imports.every(n=>available.has(n)||n==='Std'));visit(t.module);available.add(t.module);}
  ck('closure/no-cycle-no-extra',graphGood&&done.size===52);
  const handoff=j('ACCEPTED49_HANDOFF.json');
  ck('handoff/schema',handoff.status==='GENUINE_ACCEPTED49_INPUT_BINDING'&&handoff.accepted_inputs===49&&handoff.new_consumers_accepted===false&&handoff.original48_records_and_providers_unchanged===true);
  ck('handoff/manifest-hashes',handoff.original48_manifest_sha256===fp(F[prefix+'accepted_imports.json']).sha256&&handoff.accepted49_manifest_sha256===fp(F['accepted_imports.json']).sha256&&handoff.root_twelfth_acceptance_commit===admissionCommit);
  eq('handoff/scope',handoff.current_scope,scope);
  eq('source-boundary/actual-descriptor',j('CURRENT_NATIVE_ADMISSION_BINDING.json'),{commit:admissionCommit,root:'research/checkpoints/f86-eight18-twelfth-zero-original-native-acceptance-20261225',file:'ROOT_NATIVE_ACCEPTANCE.json',bytes:34213,sha256:'d352817a8d206e389167a5fa3df0d587625970b2239956d3ec7feceeaf2fd20e',git_blob_sha1:'887d468b5cb97e6b54558190993de75af608ecf7',mode:'100644',accepted_module:module,accepted_inputs_before:48,accepted_inputs_after:49,restore_only:true});
  const endpointRows=j('ENDPOINTS.json').endpoints,contracts=j('TARGET_CONTRACTS.json').targets;
  eq('targets/contract-order',contracts.map(x=>x.module),order);eq('targets/endpoint-order',endpointRows.map(x=>x.module),order);
  const currentSourcePins=[['3f07e20aacfba30d15fcd85df297361e9a7a79bf391886f3643206b416905f87',29101],['4e34893314ae6c6d5d21309e9ee4eb13720e6b80d7204e376fa8e4b72cc72865',30032],['ebce775b1b8fbd5e5d72fc9c9db964dd2069e92299d91ab8fc7e20ac8ddabf46',77773]];
  for(let i=0;i<3;i++){
    const t=targets[i],c=contracts[i],e=endpointRows[i],a=pins.source_authorities[t.module],r=j(a.file),p=j(a.public_file),s=F[t.source_file],u=F[t.audit_file];
    ck('target/identity/'+i,t.source_sha256===currentSourcePins[i][0]&&t.source_bytes===currentSourcePins[i][1]);
    ck('target/source-pin/'+i,fp(s).bytes===t.source_bytes&&fp(s).sha256===t.source_sha256);
    ck('target/audit-pin/'+i,fp(u).bytes===t.audit_bytes&&fp(u).sha256===t.audit_sha256);
    eq('target/source-imports/'+i,imports(s),t.source_imports);eq('target/audit-imports/'+i,imports(u),[t.module]);
    eq('target/whole-current-source/'+i,s,F['reflexivity_source/'+c.source_graft_file]);eq('target/whole-current-audit/'+i,u,F['reflexivity_source/'+c.audit_graft_file]);
    eq('target/whole-genuine-review/'+i,F[a.file],F['reflexivity_source/'+c.review_graft_file]);
    ck('target/genuine-review-pin/'+i,fp(F[a.file]).sha256===a.sha256&&fp(F[a.file]).bytes===a.bytes&&a.review_commit===reviewCommit&&a.candidate_commit===sourceCommit);
    ck('target/public-pin/'+i,fp(F[a.public_file]).sha256===a.public_sha256);
    ck('target/actual-review-schema/'+i,r.schema===1&&r.status==='PASS_UNCOMPILED'&&r.candidate.commit===sourceCommit&&r.static_verification.check_count===a.check_count&&a.check_count===513&&r.native_acceptance===false);
    eq('target/exact-review-scope/'+i,r.exact_source_scope,{new_modules:1,endpoints:1});eq('target/shared-scope/'+i,r.shared_chain_scope,{accepted_inputs:49,new_modules:3,endpoints:3,prospective_native_stages:9});
    eq('target/accepted-boundary/'+i,r.current_accepted_boundary,j('CURRENT_NATIVE_ADMISSION_BINDING.json'));
    const mark='theorem '+t.endpoints[0].split('.').pop(),literal=s.split(mark)[1].split(' := by')[0],auditLiteral=u.split('\nexample')[1].split(' :=')[0],telescope=literal.split(' :\n')[0];
    ck('target/unique-markers/'+i,s.split(mark).length===2&&u.split('\nexample\n').length===2);
    ck('target/initial-LF/'+i,literal.startsWith('\n')&&!literal.startsWith('\n\n')&&auditLiteral.startsWith('\n')&&!auditLiteral.startsWith('\n\n'));
    for(const [key,val]of [['complete_source_type',literal],['complete_literal_audit_type',auditLiteral],['public_telescope',telescope]]){eq('target/review-type/'+i+'/'+key,r[key],val);eq('target/public-type/'+i+'/'+key,p[key],val);}
    eq('target/endpoint-source-type/'+i,e.literal_type,literal);eq('target/endpoint-audit-type/'+i,e.audit_literal_type,auditLiteral);eq('target/endpoint-telescope/'+i,e.public_telescope,telescope);eq('target/audit-telescope/'+i,auditLiteral.split(' :\n')[0],telescope);
    ck('target/type-hashes/'+i,fp(literal).sha256===e.literal_type_sha256&&fp(auditLiteral).sha256===e.audit_literal_type_sha256);
    ck('target/17-14-five/'+i,[r,p,e].every(v=>v.original_binders===17&&v.original_premises===14&&v.conclusion_implications===5));
    ck('target/identity-agreement/'+i,[r,p,e].every(v=>v.module===t.module&&v.endpoint===t.endpoints[0]));
    ck('target/source-audit-review-identities/'+i,r.source.bytes===t.source_bytes&&r.source.sha256===t.source_sha256&&r.audit.bytes===t.audit_bytes&&r.audit.sha256===t.audit_sha256);
    const sa=[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]),aa=[...u.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]);
    ck('target/actual-compile-print-contract/'+i,sa.length===c.compile_print_axioms);eq('target/audit-exact-print/'+i,aa,[t.audit_print_names[t.endpoints[0]]]);
    eq('target/unchanged-old-audit/'+i,u,F['alias_source/'+t.audit_file]);
    if(i>0)eq('target/unchanged-unattempted-source/'+i,s,F['alias_source/'+t.source_file]);
  }
  const oldThirteenth=F['reflexivity_source/ORIGINAL_FAILED_ThirteenthSupport.lean.txt'],newThirteenth=F[targets[0].source_file];
  ck('source/exact-eight-byte-delta',fp(newThirteenth).bytes-fp(oldThirteenth).bytes===8);
  eq('source/exact-reflexivity-inverse',newThirteenth.replace('hB hC hcB hBLow12 hCut (by rw [hB12]; decide) (by rw [hB12]; decide)','hB hC hcB hBLow12 hCut (by rw [hB12]) (by rw [hB12]; decide)'),oldThirteenth);
  for(const [mapName,graftName,pref,count]of [['REFLEXIVITY_SOURCE_BODY_BINDINGS.json','REFLEXIVITY_SOURCE_GRAFT.json','reflexivity_source/',35],['ALIAS_ATTEMPT_BODY_BINDINGS.json','ALIAS_ATTEMPT_GRAFT.json','alias_attempt/',36],['TWELFTH_ADMISSION_BODY_BINDINGS.json','TWELFTH_ADMISSION_GRAFT.json','accepted_twelfth/',3],['ALIAS_SOURCE_BODY_BINDINGS.json','ALIAS_SOURCE_GRAFT.json','alias_source/',112],['CURRENT_REPAIR_BODY_BINDINGS.json','CURRENT_REPAIR_GRAFT.json','current_repair/',191],['CURRENT_SOURCE_BODY_BINDINGS.json','SOURCE_CHAIN_GRAFT.json','source_chain/',131]]){
    const map=j(mapName),g=j(graftName);ck('graft/count/'+pref,map.rows.length===count&&g.files===count&&map.current_prefix===pref);
    eq('graft/complete-paths/'+pref,map.rows.map(r=>pref+r.path).sort(),rows.filter(r=>r.path.startsWith(pref)).map(r=>r.path).sort());
    for(const r of map.rows)eq('graft/identity/'+pref+r.path,index.get(pref+r.path),{path:pref+r.path,mode:r.mode,bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1});
    ck('graft/tree/'+pref,H.buildGitTree(map.rows,H).sha===g.packet_tree);
  }
  const projBlock=between(workflow,'          text_targets={','          try:');
  const projection=[...projBlock.matchAll(/^\s+"([^"]+)":/gm)].map(m=>m[1]);
  ck('workflow/projection21',projection.length===21&&new Set(projection).size===21&&!projection.some(n=>n.includes('OuterElevenTenEightEighteenTwelfthZero.')));
  eq('workflow/projection-policy',j('OUTPUT_AND_PRESERVATION_POLICY.json').projection_paths.slice().sort(),projection.slice().sort());
  const policy=j('OUTPUT_AND_PRESERVATION_POLICY.json');
  eq('workflow/policy-scope',policy.scope,scope);eq('workflow/policy-current-scope',policy.current_scope,scope);
  eq('workflow/policy-order',policy.ordered_new_targets,order);ck('workflow/policy-count49',policy.accepted_inputs===49&&policy.accepted_twelfth_restore_only===true);
  eq('workflow/policy-compile-output',policy.compile_output_contract,contracts.map(c=>({module:c.module,compile_print_axioms:c.compile_print_axioms,audit_print_axioms:1})));
  eq('workflow/policy-historical-seven',policy.historical_seven_prefix_qualifications,j(prefix+'OUTPUT_AND_PRESERVATION_POLICY.json').original_prefix_acceptance_qualifications);
  eq('workflow/policy-twelfth-qualifications',policy.twelfth_prefix_acceptance_qualifications,admission.qualifications);
  for(const t of targets){const n=t.module.split('.').pop();ck('workflow/current-source-spec/'+n,projBlock.includes(JSON.stringify({bytes:t.source_bytes,sha256:t.source_sha256})));ck('workflow/current-audit-spec/'+n,projBlock.includes(JSON.stringify({bytes:t.audit_bytes,sha256:t.audit_sha256})));}
  const allowedLine=workflow.split('\n').find(x=>x.trimStart().startsWith('allowed_objects=')),allowed=[...allowedLine.matchAll(/"([^"]+)"/g)].map(m=>m[1]);
  eq('workflow/only-three-new-objects',allowed,targets.map(t=>'r64-eight18-thirteenth-reflexivity-native/objects/'+t.module.replaceAll('.','/')+'.olean'));
  ck('workflow/unchanged-caps',workflow.includes('meta[\'bytes\']<=16*1024*1024')&&workflow.includes('total>16*1024*1024')&&workflow.includes('timeout-minutes: 360'));
  ck('workflow/sealed-before-projection',workflow.indexOf("with zipfile.ZipFile(out,'w'")<workflow.indexOf('          text_targets={')&&workflow.includes('Projection failure never changes the sealed artifact or native acceptance.'));
  ck('workflow/upload-always',workflow.includes('      - uses: actions/upload-artifact@v4\n        if: always()'));
  ck('workflow/retained-upload-label',workflow.includes('name: f86-eight18-zero-tail-${{ github.run_id }}-${{ github.run_attempt }}'));
  ck('workflow/closed-old-native-routes',workflow.includes('branches: [research/f86-eight18-thirteenth-reflexivity-native-20261225]')&&!workflow.includes('branches: [research/f86-eight18-alias-repair-native-20261225]'));
  const preseedMatch=workflow.match(/TWELFTH_EXPECTED = json.loads\(r'''([^]*?)'''\)/),preseed=preseedMatch&&JSON.parse(preseedMatch[1]);
  eq('workflow/exact-cache-provider-descriptors',preseed,{source:row.source,object:row.object});
  ck('workflow/cache-row48-mode-preserved',workflow.includes('matches[0][0] == 48')&&workflow.includes('expected["original_zip_mode"] == 33188')&&workflow.includes('expected["original_permission_mode"] == expected["original_mode"] == 420'));
  ck('workflow/preseed-no-provider-request',workflow.includes('"schema": "p196-exact-root-accepted-twelfth-cache-preseed-v1"')&&workflow.includes('"native_processes_started": 0, "new_object_admission": False'));
  const fin=j('FINALIZATION_CONTRACT.json');eq('finalization/scope',fin.scope,scope);eq('finalization/two-key-descriptor',fin.operative_review_descriptor_exact_keys,['file','sha256']);
  ck('finalization/root-only',fin.roles.author==='root/audit_existing'&&fin.roles.independent_reviewer==='root/cap_continuation'&&fin.roles.finalizer_activator_original_collector==='root');
  ck('finalization/bounded-pins-edit',fin.allowed_root_finalization.gate_pins.includes('enabled false to true')&&fin.allowed_root_finalization.gate_pins.includes('Every other change requires separately reviewed exact current successor'));
  const omitted=j('PIN_EXPORT_DATA_MODEL.json');eq('export/accepted-object-omissions',omitted.omitted_paths,rows.filter(r=>r.path.endsWith('.olean')).map(r=>r.path).sort());
  ck('export/twelfth-object-omitted',omitted.omitted_paths.includes(component.product_files.object));
  ck('export/counts',omitted.bootstrap_files===rows.length&&omitted.all_pin_rows_checked===rows.length-1&&omitted.present_pin_rows===rows.length-1-omitted.omitted_paths.length);
  const history=j('REFLEXIVITY_BASELINE_AUTHORITY.json');ck('history/old-reports-honest',history.historical_full_author_report.checks===11887&&history.historical_full_author_report.rerun===false&&history.historical_independent_checks===12621);
  const roles=j('REFLEXIVITY_ROLES_AND_HISTORY.json');ck('roles/disclosed',roles.current_source_author==='root'&&roles.current_source_reviewer==='root/audit_existing'&&roles.current_controls_author==='root/audit_existing'&&roles.designated_current_controls_reviewer==='root/cap_continuation');
  const failed=checks.filter(c=>!c.passed);
  return {schema:1,status:failed.length?'FAIL_AUTHOR_THIRTEENTH_REFLEXIVITY49_DATA':'PASS_AUTHOR_THIRTEENTH_REFLEXIVITY49_DATA',scope,check_count:checks.length,failed,checks,qualification:'Pure DATA verification only. Current controller, workflow, helpers, Python AST, Lean, model, original endpoints and refs were not executed. Exact historical unchanged coverage is reused explicitly.',execution:recipe.execution};
}
