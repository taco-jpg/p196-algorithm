function verifyThreeFifteenth56Gate(input,H){
 const {files,rows}=input,checks=[];
 const C=(id,ok)=>checks.push({id,pass:!!ok});
 const eq=(a,b)=>H.canon(a)===H.canon(b),J=n=>JSON.parse(files[n]);
 const rowIndex=Object.fromEntries(rows.map(r=>[r.path,r]));
 const fp=b=>H.fingerprint(b),ids=r=>({mode:r.mode,bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1});
 const scope={accepted_inputs:56,new_modules:2,new_endpoints:2,native_stages:6};
 const limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
 const branch='research/f86-fourteen-three-fifteenth-seventeenth-native-20261225';
 const wfpath='.github/workflows/research-f86-fourteen-three-fifteenth-seventeenth-native-20261225.yml';
 const status='PASS_FOURTEEN_THREE_FIFTEENTH_SEVENTEENTH56_SOURCE_CONTROL_REVIEW_INACTIVE';
 const pins=J('gate_pins.json'),req=J('CONTROL_REVIEW_REQUIREMENTS.json'),recipe=J('DATA_INPUT_RECIPE.json');
 const currentCode=files['run_gate.py'],workflow=files['WORKFLOW.yml'];
 C('rows.unique',Object.keys(rowIndex).length===rows.length);
 C('rows.sorted',eq(rows.map(r=>r.path),rows.map(r=>r.path).sort()));
 C('recipe.scope.count',recipe.current_file_count===rows.length&&req.current_file_count===rows.length);
 C('recipe.whole.count',recipe.whole_text_count===Object.keys(files).length);
 C('recipe.whole.paths',eq(Object.keys(files),recipe.whole_text_paths));
 C('recipe.first.pins',recipe.whole_text_paths[0]==='gate_pins.json');
 C('recipe.only.DATA',eq(recipe.execution,{controller:0,helper:0,Python_AST:0,Lean:0,replay:0,model:0,original_endpoint:0,ref:0}));
 C('pins.disabled',pins.enabled===false);
 C('pins.schema',pins.schema==='p196-r64-fourteen-three-fifteenth-seventeenth-native-v1');
 C('pins.scope',eq(pins.new_scope,scope));C('pins.limits',eq(pins.limits,limits));
 C('pins.route',pins.proposed_branch===branch&&pins.proposed_workflow===wfpath);
 C('pins.blockers',Array.isArray(pins.activation_blockers)&&pins.activation_blockers.length>0);
 C('pins.files.exact',eq(Object.keys(pins.files).sort(),rows.map(r=>r.path).filter(n=>n!=='gate_pins.json').sort()));
 C('pins.counts',req.pin_count===rows.length-1&&req.immutable_approval_count===rows.length-2);
 for(const r of rows){
  C('row.path:'+r.path,r.path&&!r.path.startsWith('/')&&!r.path.includes('\\')&&!r.path.split('/').some(p=>p==='..'||p==='')&&r.path!=='TRANSFER_PRIVATE.json');
  C('row.identity:'+r.path,r.mode==='100644'&&Number.isSafeInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{40}$/.test(r.git_blob_sha1)&&/^[0-9a-f]{64}$/.test(r.sha256));
  C('row.pin:'+r.path,r.path==='gate_pins.json'?eq(ids(r),fp(files[r.path])):pins.files[r.path]===r.sha256);
 }
 for(const n of recipe.whole_text_paths)C('whole:'+n,typeof files[n]==='string'&&!!rowIndex[n]&&eq(fp(files[n]),ids(rowIndex[n])));
 const excluded=['SOURCE_MANIFEST.json','BODY_BINDINGS.json','gate_pins.json','INDEPENDENT_CONTROL_REVIEW.json'];
 const expectedBound=rows.filter(r=>!excluded.includes(r.path));
 for(const n of ['BODY_BINDINGS.json','SOURCE_MANIFEST.json']){const b=J(n);C('map.exclusions:'+n,eq(b.exclusions,excluded));C('map.rows:'+n,eq(b.files,expectedBound));}
 const pending=J('INDEPENDENT_CONTROL_REVIEW.json');
 C('review.pending',pending.schema===1&&pending.status==='PENDING_INDEPENDENT_CURRENT_CONTROL_REVIEW'&&pending.author_is_not_approver===true);
 C('review.no.fake.approvals',['approved_scope','approved_limits','approved_code_sha256','approved_immutable_input_sha256','approved_workflow_sha256','approved_input_handoff_sha256'].every(k=>pending[k]===null));
 C('review.descriptor',eq(pins.control_review,{file:'INDEPENDENT_CONTROL_REVIEW.json',sha256:fp(files['INDEPENDENT_CONTROL_REVIEW.json']).sha256}));
 C('requirements.status',req.required_status===status&&eq(req.approved_scope,scope)&&eq(req.limits,limits));
 C('requirements.descriptor',eq(req.descriptor_exact_keys,['file','sha256'])&&req.immutable_approval_excludes_only==='INDEPENDENT_CONTROL_REVIEW.json');
 C('requirements.handoff',req.approved_handoff_file==='ACCEPTED56_HANDOFF.json');
 const code=['run_gate.py','runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','original54/run_gate.py','original54/original51/run_gate.py','original54/original51/original50/run_gate.py'];
 C('requirements.code.order',eq(req.code_files,code)&&code.length===7);
 C('requirements.code.hashes',eq(req.approved_code_sha256,Object.fromEntries(code.map(n=>[n,pins.files[n]]))));
 for(const n of code)C('code.whole:'+n,typeof files[n]==='string'&&fp(files[n]).sha256===pins.files[n]);
 const claim=J('ACTUAL_NATIVE_CLAIM.json').task;
 C('claim.exact.task',claim.taskId==='p196-r64-fourteen-three-fifteenth-seventeenth-native-56-2-2'&&claim.agentNumber===64&&claim.owner==='bowen');
 C('claim.issuance',claim.fence===1&&pins.native_task_fence===1&&claim.status==='active'&&claim.resultEventId===null&&Number.isSafeInteger(claim.updatedAt)&&claim.expiresAt-claim.updatedAt===900000);
 C('claim.requirements',eq(req.current_claim,claim));
 const fin=J('FINALIZATION_CONTRACT.json');
 C('finalization.snapshot',eq(fin.actual_frozen_claim,claim)&&fin.snapshot_is_not_a_live_lease_claim===true&&fin.claim_recovery_requires_explicit_current_authority_amendment===true);
 C('finalization.roles',fin.root_only_dispatch_and_intake===true&&fin.current_control_review===null&&fin.no_proof_acceptance_from_data_checks===true);
 C('finalization.scope',eq(fin.scope,scope)&&fin.branch===branch&&fin.workflow===wfpath&&fin.required_control_status===status);
 C('finalization.only.approval.excluded',fin.approved_immutable_map_excludes_only==='INDEPENDENT_CONTROL_REVIEW.json');
 const oldRows=J('ACTUAL_BASELINE_ROWS.json'),pres=J('BASELINE54_PRESERVATION.json'),oldPins=J('original54/gate_pins.json');
 const oldIndex=Object.fromEntries(oldRows.map(r=>[r.path,r]));
 C('baseline2522',oldRows.length===2522&&pres.files.length===2522&&pres.baseline_file_count===2522);
 C('baseline.tree',H.buildGitTree(oldRows,H).sha==='a9d3b0db21c7b1607c14842ee01d6695595726ad');
 const currentPriorRows=rows.filter(r=>r.path.startsWith('original54/')).map(r=>({...r,path:r.path.slice(11)}));
 C('baseline.actual.whole.tree',H.buildGitTree(currentPriorRows,H).sha==='a9d3b0db21c7b1607c14842ee01d6695595726ad');
 C('baseline.commit',pres.baseline_commit==='e544234ae062f8cd81dfd683bb16dd33e19eb1bd'&&pres.current_prefix==='original54'&&pres.whole_tree_preserved===true);
 const actualTree=J('author_git/ACTUAL_BASELINE_TREE.json');
 C('baseline.actual.untruncated',actualTree.sha==='a9d3b0db21c7b1607c14842ee01d6695595726ad'&&actualTree.truncated===false);
 const rawOld=Object.fromEntries(actualTree.tree.filter(r=>r.type==='blob').map(r=>[r.path,r]));
 for(const r of pres.files){
  const old=oldIndex[r.original_path],cur=rowIndex[r.current_path],raw=rawOld[r.original_path];
  C('baseline.path:'+r.original_path,r.current_path==='original54/'+r.original_path);
  C('baseline.byte.identity:'+r.original_path,!!cur&&!!old&&eq(ids(cur),ids(old))&&eq(ids(r),ids(old)));
  C('baseline.raw.git:'+r.original_path,!!raw&&raw.sha===old.git_blob_sha1&&raw.mode===old.mode&&raw.size===old.bytes);
  C('baseline.prior.pin:'+r.original_path,r.original_path==='gate_pins.json'?old.sha256===fp(files['original54/gate_pins.json']).sha256:oldPins.files[r.original_path]===old.sha256);
 }
 C('baseline.pins',oldPins.enabled===true&&eq(oldPins.new_scope,{accepted_inputs:54,new_modules:2,new_endpoints:2,native_stages:6})&&oldPins.native_task_fence===1);
 C('baseline.pins.whole',fp(files['original54/gate_pins.json']).bytes===477023&&fp(files['original54/gate_pins.json']).sha256==='e93d805446c5a90cb52b06dc88c8fc58102cadb506d991e7dcce7f0eb68c5b34');
 const oldReview=J('original54/INDEPENDENT_CONTROL_REVIEW.json');
 C('baseline.review.whole',fp(files['original54/INDEPENDENT_CONTROL_REVIEW.json']).bytes===476600&&fp(files['original54/INDEPENDENT_CONTROL_REVIEW.json']).sha256==='af0b43bb76ce5001febf94e919c56d7a0761f601b5015d2abc6b211e2f76aad6');
 C('baseline.review.schema',oldReview.schema===1&&oldReview.status==='PASS_FOURTEEN_THREE_ZERO_CUT54_SOURCE_CONTROL_REVIEW_INACTIVE'&&oldReview.candidate.commit==='99c06bca8c72283cadc982b73c02356ff4798689');
 C('baseline.review.coverage',eq(oldReview.approved_immutable_input_sha256,Object.fromEntries(Object.entries(oldPins.files).filter(([n])=>n!=='INDEPENDENT_CONTROL_REVIEW.json'))));
 C('baseline.review.scope',eq(oldReview.approved_scope,oldPins.new_scope)&&eq(oldReview.approved_limits,limits));
 C('baseline.review.descriptor',eq(oldPins.control_review,{file:'INDEPENDENT_CONTROL_REVIEW.json',sha256:fp(files['original54/INDEPENDENT_CONTROL_REVIEW.json']).sha256}));
 C('baseline.review.handoff',oldReview.approved_input_handoff_sha256===oldPins.files['ACCEPTED54_HANDOFF.json']);
 C('baseline.runtime',eq(pins.runtime,oldPins.runtime)&&eq(pins.limits,oldPins.limits));
 const native=s=>s.slice(s.indexOf('        def stage('),s.indexOf('        need(len(record["targets"])'));
 const nu=native(currentCode),oldNu=native(files['original54/run_gate.py']);
 C('native.whole.exact',nu===oldNu&&fp(nu).bytes===3921&&fp(nu).sha256==='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4');
 C('native.no.second.process.launch',currentCode.split('subprocess.Popen(').length===2&&oldNu.includes('subprocess.Popen('));
 for(const n of ['runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','runtime_manifest.json'])C('helper.runtime.exact:'+n,files[n]===files['original54/'+n]);
 C('limits.unchanged',currentCode.includes('8589934592')&&currentCode.includes('1200')&&currentCode.includes('67108864')&&workflow.includes('timeout-minutes: 150'));
 C('workflow.root.route',workflow.includes('branches: ['+branch+']')&&workflow.includes('refs/heads/'+branch)&&workflow.includes(wfpath));
 C('workflow.attempt.guard',workflow.includes("github.run_attempt == 1")&&workflow.includes("os.environ.get('GITHUB_RUN_ATTEMPT')!='1'"));
 C('workflow.active.identity',workflow.includes("live.read_bytes()!=(packet/'WORKFLOW.yml').read_bytes()"));
 C('controller.current.status',currentCode.includes('"'+status+'"')&&currentCode.includes('"expected_import_count":56'));
 C('controller.strict.claim',currentCode.includes('claim["fence"] == 1')&&currentCode.includes('pins["native_task_fence"] == 1'));
 C('controller.old.authority.only',currentCode.includes('return baseline.validate_original_authority(prior,prior_pins,helper,restore)')&&!currentCode.includes('baseline.main(')&&!currentCode.includes('baseline.preflight('));
 C('controller.initial.old.count',currentCode.includes('len(intake["modules"]) == 56'));
 C('controller.completed.six',currentCode.includes('len(record["targets"]) == 2 and len(record["stages"]) == 6')&&currentCode.includes('record["native_processes_started"] == 6'));
 C('controller.old.none',currentCode.includes('"old_source_compilations": 0, "old_replays": 0')&&currentCode.includes('"canonical_activation": False'));
 C('controller.previous.object.guards',nu.includes('objects[new_object] = digest(path)')&&nu.includes('row["postcheck"] = postcheck('));
 C('controller.source_review.ready',currentCode.includes('CURRENT_SOURCE_REVIEW_COMPLETE = True')&&recipe.source_review_complete===true);
 for(const [n,before,after] of [['CONTROLLER_DELTA.json',files['original54/run_gate.py'],currentCode],['WORKFLOW_DELTA.json',files['original54/WORKFLOW.yml'],workflow]]){
  const d=J(n);C('inverse.before:'+n,eq(d.before,fp(before)));C('inverse.after:'+n,eq(d.after,fp(after)));
  const split=s=>s.match(/[^\n]*\n|[^\n]+$/g)||[];let a=split(before),b=split(after);
  for(const g of [...d.groups].reverse()){const k=split(g.after).length;C('inverse.span:'+n+':'+g.after_line,b.slice(g.after_line,g.after_line+k).join('')===g.after);b.splice(g.after_line,k,...split(g.before));}
  C('inverse.whole:'+n,b.join('')===before&&d.whole_inverse_exact===true);
  for(const g of [...d.groups].reverse()){const k=split(g.before).length;C('forward.span:'+n+':'+g.before_line,a.slice(g.before_line,g.before_line+k).join('')===g.before);a.splice(g.before_line,k,...split(g.after));}
  C('forward.whole:'+n,a.join('')===after);
 }
 const cfg=J('CONFIG_DELTA.json'),oldCfg=Object.fromEntries(Object.entries(oldPins).filter(([n])=>n!=='files')),nowCfg=Object.fromEntries(Object.entries(pins).filter(([n])=>n!=='files'));
 C('config.before.after',eq(cfg.before,oldCfg)&&eq(cfg.after,nowCfg));
 const recovered=JSON.parse(JSON.stringify(nowCfg));for(const g of cfg.groups){if(g.before_present)recovered[g.field]=g.before;else delete recovered[g.field];}
 C('config.whole.inverse',eq(recovered,oldCfg));
 C('config.resource.unchanged',!cfg.groups.some(g=>['limits','runtime','toolchain'].includes(g.field)));
 C('requirements.inverse.counts',req.controller_inverse_groups===J('CONTROLLER_DELTA.json').groups.length&&req.workflow_inverse_groups===J('WORKFLOW_DELTA.json').groups.length&&req.config_inverse_groups===cfg.groups.length);
 const grafts=J('GRAFT_PROVENANCE.json').grafts;
 for(const g of grafts){
  C('graft.count:'+g.prefix,g.rows.length===g.file_count);
  C('graft.tree:'+g.prefix,H.buildGitTree(g.rows,H).sha===g.packet_tree);
  const actual=rows.filter(r=>r.path.startsWith(g.prefix+'/')).map(r=>({...r,path:r.path.slice(g.prefix.length+1)}));
  C('graft.actual.tree:'+g.prefix,H.buildGitTree(actual,H).sha===g.packet_tree);
  for(const r of g.rows)C('graft.identity:'+g.prefix+'/'+r.path,!!rowIndex[g.prefix+'/'+r.path]&&eq(ids(r),ids(rowIndex[g.prefix+'/'+r.path])));
 }
 const sb=J('SOURCE_CURRENT_BINDINGS.json'),endpoints=J('ENDPOINTS.json').endpoints,contracts=J('TARGET_CONTRACTS.json').targets;
 C('sources.complete',sb.status==='TWO_GENUINE_SOURCE_REVIEWS_NATIVE_PENDING'&&sb.grafts.length===4&&fin.source_review_still_required===false);
 C('sources.authorities',eq(sb.source_authorities,pins.source_authorities)&&eq(req.source_authorities,pins.source_authorities));
 C('sources.order',pins.targets.length===2&&endpoints.length===2&&contracts.length===2&&eq(sb.target_order,pins.targets.map(t=>t.module)));
 C('sources.history',sb.native_acceptance===null&&sb.historical_pending_labels_unchanged===true);
 const leanImports=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
 const printNames=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]);
 for(let i=0;i<pins.targets.length;i++){
  const t=pins.targets[i],e=endpoints[i],c=contracts[i],a=pins.source_authorities[t.module];
  const source=files[t.source_file],audit=files[t.audit_file],marker='theorem '+t.endpoints[0].split('.').at(-1);
  C('source.identity:'+i,fp(source).bytes===t.source_bytes&&fp(source).sha256===t.source_sha256&&pins.files[t.source_file]===t.source_sha256);
  C('audit.identity:'+i,fp(audit).bytes===t.audit_bytes&&fp(audit).sha256===t.audit_sha256&&pins.files[t.audit_file]===t.audit_sha256);
  C('source.imports:'+i,eq(leanImports(source),t.source_imports));C('audit.imports:'+i,eq(leanImports(audit),[t.module])&&eq(t.audit_imports,[t.module]));
  C('source.endpoint.unique:'+i,source.split(marker).length===2&&audit.split('\nexample\n').length===2&&t.endpoints.length===1);
  const st=source.split(marker)[1].split(' := by')[0],at=audit.split('\nexample')[1].split(' :=')[0];
  C('source.full.contract:'+i,c.complete_source_type===st&&c.complete_literal_audit_type===at&&c.module===t.module&&c.endpoint===t.endpoints[0]);
  C('source.full.endpoint:'+i,e.literal_type===st&&e.audit_literal_type===at&&e.full_declaration===marker+st&&e.module===t.module&&e.endpoint===t.endpoints[0]);
  C('source.full.hashes:'+i,e.literal_type_sha256===fp(st).sha256&&e.audit_literal_type_sha256===fp(at).sha256);
  C('source.telescope:'+i,st.startsWith(e.public_telescope)&&at.startsWith(e.public_telescope)&&c.public_telescope===e.public_telescope&&e.public_telescope.startsWith('\n'));
  const names=[...e.public_telescope.matchAll(/\(([^()\n:]+)\s*:/g)].flatMap(x=>x[1].trim().split(/\s+/));
  C('source.full17:'+i,names.length===17&&e.explicit_arguments===17&&e.proof_premises===14&&e.conclusion_implications===5&&c.original_binders===17&&c.original_premises===14&&c.conclusion_implications===5);
  C('source.no.strengthened.premise:'+i,e.additional_public_premises===0&&c.whole_prior_conclusion_retained===true&&e.native_acceptance===null&&c.native_acceptance===null);
  C('source.prints:'+i,eq(printNames(source),[t.endpoints[0].split('.').at(-1)])&&eq(printNames(audit),[t.endpoints[0]])&&eq(t.audit_print_names,{[t.endpoints[0]]:t.endpoints[0]}));
  if(!a.file||!files[a.file]){C('source.genuine.review.present:'+i,false);continue;}
  const r=J(a.file),b=J(a.bindings_file);
  C('source.genuine.review.present:'+i,true);
  C('source.review.identity:'+i,fp(files[a.file]).bytes===a.bytes&&fp(files[a.file]).sha256===a.sha256&&fp(files[a.file]).git_blob_sha1===a.git_blob_sha1);
  C('source.review.companion:'+i,fp(files[a.bindings_file]).bytes===a.bindings_bytes&&fp(files[a.bindings_file]).sha256===a.bindings_sha256&&fp(files[a.bindings_file]).git_blob_sha1===a.bindings_git_blob_sha1);
  C('source.review.schema:'+i,r.schema===1&&r.status==='PASS_UNCOMPILED'&&eq(r.exact_source_scope,{new_modules:1,endpoints:1}));
  C('source.review.candidate:'+i,r.candidate.commit===a.candidate_commit&&eq(r.candidate,b.candidate));
  C('source.review.module:'+i,r.module===t.module&&r.endpoint===t.endpoints[0]);
  C('source.review.full.types:'+i,r.complete_source_type===r.full_type&&r.full_type===st&&r.complete_literal_audit_type===r.full_literal_type&&r.full_literal_type===at);
  C('source.review.telescope:'+i,eq(r.public_telescope,a.public_telescope_schema)&&a.public_telescope_kind===(i===0?'object_text':'string')&&(i===0?r.public_telescope.text:r.public_telescope)===e.public_telescope);
  const reviewImportFields=Object.fromEntries(['source_imports','audit_imports'].filter(k=>Object.hasOwn(r,k)).map(k=>[k,r[k]]));
  C('source.review.actual.import.schema:'+i,eq(reviewImportFields,a.review_import_fields)&&eq(Object.keys(reviewImportFields),i===0?['source_imports','audit_imports']:[])&&Object.entries(reviewImportFields).every(([k,v])=>eq(v,t[k])));
  C('source.review.original.scope:'+i,r.original_binders===17&&r.original_premises===14&&r.original_conclusion_implications===5);
  C('source.review.imports:'+i,i===0?(eq(r.source_imports,t.source_imports)&&eq(r.audit_imports,t.audit_imports)):(!Object.hasOwn(r,'source_imports')&&!Object.hasOwn(r,'audit_imports')));
  C('source.review.checks:'+i,r.static_verification.check_count===a.check_count&&r.static_verification.failed===0);
  C('source.review.native.pending:'+i,r.native_acceptance===null&&r.new_object===null);
  for(const role of ['source','audit']){const body=files[t[role+'_file']],ri=r[role];C('source.review.product:'+i+':'+role,eq(ri,a['review_'+role])&&eq(ids(ri),fp(body)));}
 }
 C('source.first.genuine.not.copied.LF',pins.source_authorities[pins.targets[0].module].file==='first_review/INDEPENDENT_SOURCE_REVIEW.json'&&fp(files['first_review/INDEPENDENT_SOURCE_REVIEW.json']).bytes===33951&&fp(files['first_review/INDEPENDENT_SOURCE_REVIEW.json']).sha256==='16e54dc2edfd10f5f0531fa659ad4d10304846318772c367cc1633fff4f4c9d8');
 C('source.first.genuine.commit',pins.source_authorities[pins.targets[0].module].review_commit==='c5af71e85a981f36c2637736b7a00b943dac03da');
 C('source.first.root.auth',J('FIRST_SOURCE_ROOT_AUTHENTICATION.json').root_authentication_commit==='84ca76758c5ef95f680d7ffe73740d4002908ddf');
 const admission=J('accepted_pair/ROOT_NATIVE_ACCEPTANCE.json'),component=J('TWO_ACCEPTED_COMPONENTS.json');
 const nativePrefix='accepted_custody/selected_originals/r64-fourteen-three-zero-cut-native/';
 const run=J(nativePrefix+'evidence/run.json');
 C('admission.whole',fp(files['accepted_pair/ROOT_NATIVE_ACCEPTANCE.json']).bytes===59474&&fp(files['accepted_pair/ROOT_NATIVE_ACCEPTANCE.json']).sha256==='452f4541cbfc80857650e75844b45e45605e5a744abeff5f9ce30491a837023e');
 C('admission.genuine.counts',admission.schema===1&&admission.status==='GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION'&&admission.accepted_modules===2&&admission.accepted_endpoints===2&&admission.accepted_inputs_before===54&&admission.branch_closure_count_after===56&&admission.global_union_count_claimed===false);
 C('admission.scope',eq(admission.admitted_scope,oldPins.new_scope));
 C('admission.authority',admission.source_control_authorities.genuine_source_review==='51bed36f2cf291672eae2a2e5a7cc9bea2bc8aa2'&&admission.source_control_authorities.genuine_control_review==='0cfaeaba335357d126ce502ca893867a3999cbbc'&&admission.source_control_authorities.control_sha256===oldPins.files['INDEPENDENT_CONTROL_REVIEW.json']);
 C('admission.generic.owner',admission.source_control_authorities.generic_author===179&&admission.source_control_authorities.first_generic_native_owner===64&&admission.source_control_authorities.generic_first_native_delegation_event===9935);
 const original=admission.original_run,custody=admission.original_selected_custody;
 C('admission.actual.run',original.run===52024986989&&original.job===160857813308&&original.attempt===1&&original.head==='e544234ae062f8cd81dfd683bb16dd33e19eb1bd'&&original.workflow_id===469705660&&original.status==='success');
 C('admission.original.slots',original.log_attempts===0&&original.artifact_attempts===1&&original.artifact_closed===true&&original.artifact_id===17941874139);
 C('admission.outer',original.outer_bytes===38385050&&original.outer_sha256==='5bf72e87f76272d7add2f3e736b4df8d53a642b74ff3696a8b51fca8767f2f30');
 C('admission.inner',original.inner_bytes===39265868&&original.inner_sha256==='803c4cdaac14feae6dd412a09eb220a661e9c0362ade6e1e336240d7125df9ba');
 C('admission.selected.custody',custody.commit==='f84bbee48b2bf3d121ede4c70256819d95c1e66d'&&custody.packet_tree==='8bad6e6ab841ad2f05e32f685ab01bda2a5f947b'&&custody.selected_members===18);
 C('admission.carrier.qualification',custody.whole_outer_and_inner_carriers_preserved===true&&custody.full_carriers_in_this_Git_commit===false&&custody.Library.version===8);
 C('admission.original.DATA',admission.root_data_review.checks===13123&&admission.root_data_review.root_actual_reproduction_exact===true&&admission.root_data_review.native_execution_by_verifier===0&&admission.root_data_review.raw_report_git_upload_claimed===false);
 C('admission.old.export.qualification',admission.original_evidence_qualifications.old_import_object_roots_not_exported===true&&admission.original_evidence_qualifications.old_objects_not_rehashed_by_this_verifier===true&&admission.original_evidence_qualifications.no_raw_job_log_acquisition===true);
 C('admission.historical.nulls',admission.original_compiler_binary_sha256===null&&admission.original_full_std_inventory===null);
 C('component.root.exact',component.root_acceptance_commit==='c05c9a2afab3c2f199f21abbe0805d3099344787'&&eq(component.root_acceptance,admission)&&component.rows.length===2);
 C('component.scope',eq(component.selected_modules,admission.targets.map(t=>t.module))&&component.status==='GENUINE_ACCEPTED_GENERIC_THREE_ZERO_CUT_RESTORE_ONLY');
 C('original.receipt.whole',fp(files[nativePrefix+'evidence/run.json']).bytes===64743&&fp(files[nativePrefix+'evidence/run.json']).sha256==='acb6572ec42233fd96b9093fd1a20cdee8234664d1e21c00f8b6d04b8229e020');
 C('original.receipt.schema',run.schema==='p196-r64-fourteen-three-zero-cut-native-v1-receipt'&&run.status==='passed'&&run.source_commit===original.head&&run.pins_sha256===fp(files['original54/gate_pins.json']).sha256);
 C('original.receipt.scope',eq(run.scope,oldPins.new_scope)&&run.targets.length===2&&run.stages.length===6&&run.native_processes_started===6&&run.native_launch_attempts===6);
 C('original.receipt.no.old.execution',run.old_source_compilations===0&&run.old_replays===0&&run.version_probes===0&&run.canonical_key_updates===0&&run.canonical_activation===false);
 C('original.receipt.runtime',eq(run.runtime,pins.runtime)&&run.original_compiler_binary_sha256===null&&run.original_full_std_inventory===null&&run.original_unknown_runtime_fields_preserved===true);
 const oldManifest=J('original54/accepted_imports.json'),manifest=J('accepted_imports.json');
 const modulePath=(m,s)=>m.replaceAll('.','/')+s;
 C('original.accepted54.snapshot',eq(run.accepted_import_snapshot,Object.fromEntries(oldManifest.imports.map(r=>[modulePath(r.module,'.olean'),r.object.sha256]))));
 const expectedGraph=Object.fromEntries(oldManifest.imports.map(r=>[r.module,r.imports]));
 C('original.whole.graph',eq(run.source_graph,{...expectedGraph,...Object.fromEntries(admission.targets.map(t=>[t.module,t.source_imports]))}));
 C('original.last.guard',eq(run.latest_postcheck,run.stages.at(-1).postcheck));
 const three=['propext','Classical.choice','Quot.sound'];
 const parseAxioms=s=>Object.fromEntries([...s.matchAll(/'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]/g)].map(m=>[m[1],m[2].split(/[,\s]+/).filter(Boolean)]));
 for(let i=0;i<admission.targets.length;i++){
  const t=admission.targets[i],r=component.rows[i],actual=run.targets[i],endpoint=t.endpoints[0];
  const expectedAxioms={[endpoint]:i===0?['propext','Quot.sound']:three};
  C('original.target.module:'+i,actual.module===t.module&&r.module===t.module&&t.endpoints.length===1&&actual.status==='passed');
  C('original.target.products:'+i,actual.source_sha256===t.source_sha256&&actual.audit_sha256===t.audit_sha256&&actual.object_sha256===t.object.sha256);
  C('original.target.axioms:'+i,eq(actual.endpoint_axioms,expectedAxioms)&&eq(t.endpoint_axioms,expectedAxioms));
  C('original.target.nulls:'+i,actual.trace_sha256===null&&actual.canonical_replay_key===null&&t.trace_sha256===null&&t.canonical_replay_key===null);
  C('original.target.signature:'+i,eq([t.original_binders,t.original_premises,t.conclusion_implications,t.additional_public_premises],i===0?[16,11,0,0]:[17,14,5,0]));
  C('original.target.resolver.aliases:'+i,eq(r.source,{...t.source,git_blob:t.source.git_blob_sha1})&&eq(r.object,{...t.object,git_blob:t.object.git_blob_sha1}));
  const p=r.original_acceptance;
  C('original.target.full.record:'+i,eq(p.original_target_record,t)&&eq(p.original_target,actual)&&eq(p.stages,run.stages.slice(3*i,3*i+3)));
  C('original.target.full.provenance:'+i,p.commit===component.root_acceptance_commit&&p.sha256===fp(files['accepted_pair/ROOT_NATIVE_ACCEPTANCE.json']).sha256&&eq(p.receipt,component.receipt_provider)&&eq(p.source_control_authorities,admission.source_control_authorities)&&eq(p.original_run,original)&&eq(p.original_selected_custody,custody));
  C('original.target.qualifications:'+i,eq(p.qualifications,admission.qualifications)&&eq(p.original_evidence_qualifications,admission.original_evidence_qualifications)&&p.trace_sha256===null&&p.canonical_replay_key===null);
  C('original.target.full.type.provenance:'+i,p.full_public_type===t.complete_source_type&&p.full_audit_type===t.complete_literal_audit_type&&p.public_telescope===t.public_telescope&&eq(p.audit,t.audit));
  let text={};
  for(const role of ['source','audit','object']){
   const provider=t[role],prefix=custody.root+'/',path='accepted_custody/'+provider.path.slice(prefix.length),row=rowIndex[path];
   C('original.product.provider:'+i+':'+role,provider.kind==='repository_file'&&provider.repository==='taco-jpg/p196-algorithm'&&provider.commit===custody.commit&&provider.path.startsWith(prefix));
   C('original.product.modes:'+i+':'+role,provider.mode==='100644'&&provider.original_zip_mode===33188&&provider.original_permission_mode===420);
   C('original.product.git:'+i+':'+role,!!row&&eq(ids(provider),ids(row)));
   if(role!=='object'){text[role]=files[path];C('original.product.whole.text:'+i+':'+role,typeof files[path]==='string'&&eq(fp(files[path]),ids(provider)));}
  }
  const marker='theorem '+endpoint.split('.').at(-1);
  C('original.full.literal.types:'+i,text.source.split(marker)[1].split(' := by')[0]===t.complete_source_type&&text.audit.split('\nexample')[1].split(' :=')[0]===t.complete_literal_audit_type);
  C('original.source.imports:'+i,eq(leanImports(text.source),t.source_imports)&&eq(r.imports,t.source_imports)&&eq(leanImports(text.audit),[t.module]));
 }
 const stageOrder=admission.targets.flatMap(t=>['compile','official_replay','imported_audit'].map(s=>[t.module,s]));
 C('original.stages.order',eq(run.stages.map(s=>[s.module,s.stage]),stageOrder));
 for(let i=0;i<run.stages.length;i++){
  const s=run.stages[i],t=admission.targets[Math.floor(i/3)],pc=s.postcheck,log=files[nativePrefix+'evidence/'+s.log];
  const exact=admission.exact_native_commands[i];
  C('original.stage.command:'+i,eq(Object.fromEntries(Object.keys(exact).map(k=>[k,s[k]])),exact));
  C('original.stage.passed:'+i,s.status==='passed'&&s.returncode===0&&Number.isFinite(s.seconds)&&s.seconds>=0);
  C('original.stage.whole.log:'+i,typeof log==='string'&&fp(log).sha256===s.log_sha256);
  C('original.stage.axioms:'+i,s.stage==='official_replay'?log==='':eq(parseAxioms(log),t.endpoint_axioms)&&!log.includes('sorryAx'));
  C('original.stage.accepted54:'+i,pc.status==='passed'&&pc.accepted_import_count===54&&pc.actual_link_count===54&&eq(pc.restored_objects,{status:'passed',count:54})&&eq(pc.failures,[])&&eq(pc.mode_failures,[]));
  C('original.stage.cumulative.objects:'+i,eq(pc.new_object_hashes,Object.fromEntries(admission.targets.slice(0,Math.floor(i/3)+1).map(t=>[modulePath(t.module,'.olean'),t.object.sha256]))));
  C('original.stage.runtime5151:'+i,pc.runtime.status==='passed'&&pc.runtime.actual_entries===5151&&pc.runtime.declared_records===5145&&pc.runtime.manifest_sha256==='7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9');
  C('original.stage.runtime.hash:'+i,pc.runtime.expected_records_sha256==='8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229'&&pc.runtime.actual_records_sha256===pc.runtime.expected_records_sha256&&eq(pc.runtime.missing,[])&&eq(pc.runtime.extra,[])&&eq(pc.runtime.changed,[]));
 }
 const binary=input.binary||[],bi=Object.fromEntries(binary.map(r=>[r.path,r]));
 C('accepted.two.binary.reads',binary.length===2&&Object.keys(bi).length===2);
 for(const t of admission.targets){const p='accepted_custody/'+t.object.path.slice(custody.root.length+1),b=bi[p];C('accepted.binary.whole:'+t.module,!!b&&eq(ids(b),ids(t.object))&&b.crc32===t.object.crc32&&b.complete_local_read===true);}
 C('manifest56.count',manifest.imports.length===56&&manifest.enabled===true&&manifest.schema===oldManifest.schema);
 C('manifest54.old.rows.exact',eq(manifest.imports.slice(0,54),oldManifest.imports));
 C('manifest56.new.rows.exact',eq(manifest.imports.slice(54),component.rows));
 C('manifest54.providers.records.exact',eq(manifest.providers,oldManifest.providers)&&eq(manifest.records,oldManifest.records));
 C('manifest56.roots',eq(manifest.accepted_roots,[component.rows[1].module])&&eq(manifest.pending_roots,[])&&eq(manifest.pending_producers,[])&&eq(manifest.context_conflicts,[]));
 C('manifest56.extension',eq(manifest.pair_extension_authority,component.authority)&&eq(manifest.authority,{...oldManifest.authority,historical54_authority_unchanged:true,current_extension:'pair_extension_authority'}));
 const changed=new Set(['purpose','accepted_roots','imports','authority','pair_extension_authority']);
 C('manifest.other.fields.exact',eq(Object.fromEntries(Object.entries(manifest).filter(([k])=>!changed.has(k))),Object.fromEntries(Object.entries(oldManifest).filter(([k])=>!changed.has(k)))));
 const closure=J('EXACT_SOURCE_CLOSURE.json'),tg=Object.fromEntries(pins.targets.map(t=>[t.module,t.source_imports])),ag=Object.fromEntries(manifest.imports.map(r=>[r.module,r.imports])),fg={...ag,...tg};
 C('closure.exact.graphs',eq(closure.accepted_graph,ag)&&eq(closure.target_graph,tg)&&eq(closure.graph,fg));
 C('closure.exact.counts',closure.accepted_inputs===56&&closure.pending_inputs===0&&closure.pending_admission_inputs===0&&closure.new_modules===2&&closure.endpoints===2&&closure.native_stages===6&&closure.total_nodes===58&&Object.keys(fg).length===58);
 C('closure.edges',closure.project_edges===95&&closure.standard_edges===5&&Object.values(fg).flat().filter(x=>x.startsWith('P196.')||x.startsWith('P196Research13.')).length===95&&Object.values(fg).flat().filter(x=>x==='Std').length===5);
 let reached=new Set(),active=new Set(),topo=[],bad=[];
 function visit(n){if(n==='Std')return;if(!(n in fg)||active.has(n)){bad.push(n);return;}if(reached.has(n))return;active.add(n);for(const c of fg[n])visit(c);active.delete(n);reached.add(n);topo.push(n);}
 visit(pins.targets.at(-1).module);
 C('closure.reachable.no.cycles',bad.length===0&&reached.size===58&&eq([...reached].sort(),Object.keys(fg).sort()));
 C('closure.topological.order',eq(topo,closure.topological_order));
 const available=new Set(Object.keys(ag));
 for(const t of pins.targets){C('closure.sequential:'+t.module,!available.has(t.module)&&t.source_imports.every(n=>available.has(n)));available.add(t.module);}
 C('closure.no.new.acceptance',closure.native_acceptance===null&&closure.new_object===null);
 const handoff=J('ACCEPTED56_HANDOFF.json'),resolution=J('DEPENDENCY_ADMISSION_RESOLUTION.json');
 C('handoff.actual56',handoff.status==='GENUINE_ACCEPTED56_INPUT_BINDING'&&handoff.original54_head==='e544234ae062f8cd81dfd683bb16dd33e19eb1bd'&&handoff.original54_manifest_sha256===fp(files['original54/accepted_imports.json']).sha256&&handoff.accepted56_manifest_sha256===fp(files['accepted_imports.json']).sha256);
 C('handoff.restore.only',handoff.root_pair_acceptance_commit===component.root_acceptance_commit&&handoff.original54_records_and_providers_unchanged===true&&handoff.new_consumers_accepted===false&&handoff.accepted_pair_restore_only===true&&handoff.old_source_compilations===0&&handoff.old_replays===0);
 C('resolution.exact',resolution.status==='EXPLICIT_PAIR_NATIVE_ADMISSION_TWO_NEW_SOURCE_ONLY'&&resolution.current_accepted_input_count===56&&eq(resolution.current_accepted_rows,component.rows)&&eq(resolution.current_new_source_order,pins.targets.map(t=>t.module)));
 C('resolution.historical',resolution.historical_source_freeze_labels_unchanged===true&&resolution.source_reviews_are_not_native_admission===true&&resolution.native_acceptance_of_new_targets===null);
 const policy=J('OUTPUT_AND_PERMISSION_POLICY.json'),binding=J('NATIVE_AND_RESTORATION_BINDINGS.json');
 C('native.binding',eq(binding.native_stage_body,fp(nu))&&binding.native_stage_body_exact_old===true&&eq(binding.runtime,pins.runtime)&&eq(binding.limits,limits));
 C('native.stage.order',eq(binding.ordered_native_stages,pins.targets.flatMap(t=>['compile','official_replay','imported_audit'].map(stage=>({module:t.module,stage})))));
 C('native.invariants',binding.previous_new_objects_preserved_after_every_later_stage===true&&binding.stop_on_first_failure===true&&binding.accepted_source_compilations===0&&binding.accepted_replays===0&&binding.admitted_generic_and_three_zero_cut_restore_only===true);
 C('projection15',policy.projection_member_count===15&&Object.keys(policy.projection_members).length===15&&eq(policy.scope,scope));
 C('projection.bounds.unchanged',policy.per_member_projection_limit===16777216&&policy.aggregate_projection_limit===16777216&&workflow.includes('total>16*1024*1024')&&workflow.includes("meta['bytes']<=16*1024*1024"));
 C('projection.after.seal',policy.complete_zip_sealed_before_projection===true&&workflow.indexOf("with zipfile.ZipFile(out,'w'")<workflow.indexOf('text_targets=')&&workflow.indexOf('text_targets=')<workflow.indexOf("'kind':'projection_error'"));
 C('projection.no.acceptance',policy.projection_failure_does_not_change_sealed_archive===true&&workflow.includes("'native_acceptance_claimed':False")&&workflow.includes("'projected_partial_objects_are_not_accepted':True"));
 C('projection.always.upload',policy.upload_always===true&&workflow.includes('uses: actions/upload-artifact@v4\n        if: always()'));
 C('projection.original.owner',policy.root_sole_original_intake===true&&policy.original_log_artifact_slots_separate===true&&policy.current_original_slots===null);
 const bname='r64-fourteen-three-fifteenth-seventeenth',paths={[bname+'-bootstrap.log']:null};
 for(const t of pins.targets){const short=t.module.split('.').at(-1);paths[bname+'-native/objects/'+modulePath(t.module,'.olean')]=null;paths[bname+'-native/lean/'+modulePath(t.module,'.lean')]={bytes:t.source_bytes,sha256:t.source_sha256};paths[bname+'-native/lean/Audits/'+short+'.lean']={bytes:t.audit_bytes,sha256:t.audit_sha256};for(const s of ['compile','official_replay','imported_audit'])paths[bname+'-native/evidence/'+short+'.'+s+'.log']=null;}
 paths[bname+'-native/evidence/run.json']=null;paths[bname+'-native-export-manifest.json']=null;
 C('projection.exact.paths',eq(policy.projection_members,paths));
 for(const n of Object.keys(paths))C('projection.workflow.path:'+n,workflow.includes(n));
 const omission=J('PIN_EXPORT_DATA_MODEL.json'),omitted=rows.filter(r=>r.path.endsWith('.olean')).map(r=>r.path).sort();
 C('export.omission.paths',eq(omission.omitted_paths,omitted)&&omission.omitted_pin_rows===omitted.length);
 C('export.omission.counts',omission.bootstrap_files===rows.length&&omission.pin_rows===rows.length-1&&omission.present_pin_rows===rows.length-1-omitted.length);
 C('export.omission.honest',omission.native_execution===0&&omission.archive_execution===0&&policy.accepted_bootstrap_olean_copies_omitted===true&&policy.old_import_roots_exported===false&&policy.runtime_binary_archive_exported===false);
 const roles=J('AUTHORITY_AND_ROLES.json');
 C('roles.authors',roles.current_controls_author==='audit_existing'&&roles.current_source_authors.first==='audit_existing'&&roles.current_source_authors.second==='uniform_gluing');
 C('roles.independent',roles.current_controls_independent_reviewer==='root/cap_continuation'&&roles.genuine_first_source_reviewer==='cap_continuation'&&roles.self_approval_claimed===false);
 C('roles.execution',eq(roles.execution,{controller:0,helper:0,Python_AST:0,Lean:0,replay:0,model:0,original_endpoint:0,ref:0}));
 const failed=checks.filter(r=>!r.pass);
 return {schema:1,status:failed.length?'FAIL_THREE_FIFTEENTH56_AUTHOR_DATA':'PASS_THREE_FIFTEENTH56_AUTHOR_DATA',scope,checks,check_count:checks.length,failed,whole_text_count:Object.keys(files).length,current_file_count:rows.length,original_baseline_files:2522,binary_original_reads:binary.length,source_and_native_status:'Two genuinely source-reviewed but uncompiled new targets; exact56 admitted inputs restore-only.',execution:{controller:0,helper:0,Python_AST:0,Lean:0,replay:0,model:0,original_endpoint:0,ref:0}};
}
