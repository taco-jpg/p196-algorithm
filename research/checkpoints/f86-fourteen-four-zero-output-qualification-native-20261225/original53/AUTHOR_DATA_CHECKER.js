function verifyFifteenth53Gate(files,H) {
  const checks=[];
  const ck=(name,pass)=>checks.push({name,pass:!!pass});
  const J=n=>JSON.parse(files[n]);
  const eq=(a,b)=>H.canon(a)===H.canon(b);
  const fp=s=>H.fingerprint(s);
  const scope={accepted_inputs:53,new_modules:1,new_endpoints:1,native_stages:3};
  const status='PASS_FOURTEEN_FOUR_FIFTEENTH53_SOURCE_CONTROL_REVIEW_INACTIVE';
  const pins=J('gate_pins.json'),oldpins=J('original51/gate_pins.json'),req=J('CONTROL_REVIEW_REQUIREMENTS.json');
  const map=J('BODY_BINDINGS.json'),rows=map.rows,by=Object.fromEntries(rows.map(r=>[r.path,r]));
  const base=J('BASELINE51_PRESERVATION.json'),source=J('SOURCE_CURRENT_BINDINGS.json');
  const git=J('ACTUAL_GIT_INPUTS.json'),oldgit=Object.fromEntries(git.baseline.packet.tree.filter(r=>r.type==='blob').map(r=>[r.path,r]));
  const sourcegit=Object.fromEntries(git.source.packet.tree.filter(r=>r.type==='blob').map(r=>[r.path,r]));
  const claim=J('ACTUAL_NATIVE_CLAIM.json').task,code=req.code_files;
  ck('disabled_current_scope',pins.enabled===false&&eq(pins.new_scope,scope));
  ck('pending_current_independent_review',J('INDEPENDENT_CONTROL_REVIEW.json').status==='PENDING_INDEPENDENT_SOURCE_CONTROL_REVIEW');
  ck('strict_current_review_status',req.required_status===status&&files['run_gate.py'].includes('review.get("status") == "'+status+'"'));
  ck('same_resource_limits',eq(pins.limits,oldpins.limits)&&eq(pins.limits,req.limits)&&eq(pins.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864}));
  ck('same_runtime',eq(pins.runtime,oldpins.runtime));
  ck('actual_f1_snapshot',claim.taskId==='p196-r64-fourteen-four-fifteenth-native-53-1-1'&&claim.agentNumber===64&&claim.owner==='bowen'&&claim.fence===1&&pins.native_task_fence===1&&claim.status==='active'&&claim.resultEventId===null&&claim.updatedAt===1798322716267&&claim.expiresAt===1798323616267);
  ck('strict_fence_literals',files['run_gate.py'].includes('claim["fence"] == 1')&&files['run_gate.py'].includes('pins["native_task_fence"] == 1'));
  ck('exact_claim_in_requirements',eq(req.current_claim,claim));
  ck('disabled_blockers_present',pins.activation_blockers.length===2);
  ck('new_route',pins.proposed_branch==='research/f86-fourteen-four-fifteenth-native-20261225'&&pins.proposed_workflow==='.github/workflows/research-f86-fourteen-four-fifteenth-native-20261225.yml');
  ck('descriptor_exact_two_keys',eq(Object.keys(pins.control_review).sort(),['file','sha256'])&&pins.control_review.file==='INDEPENDENT_CONTROL_REVIEW.json'&&pins.control_review.sha256===pins.files['INDEPENDENT_CONTROL_REVIEW.json']);
  ck('map_exclusions',eq(map.excluded,['SOURCE_MANIFEST.json','BODY_BINDINGS.json','gate_pins.json']));
  ck('same_whole_maps',files['BODY_BINDINGS.json']===files['SOURCE_MANIFEST.json']);
  ck('unique_map_rows',Object.keys(by).length===rows.length);
  ck('map_exact_pin_paths',eq(rows.map(r=>r.path).sort(),Object.keys(pins.files).filter(p=>!['BODY_BINDINGS.json','SOURCE_MANIFEST.json'].includes(p)).sort()));
  for(const r of rows) ck('current_map_pin:'+r.path,r.mode==='100644'&&Number.isInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{64}$/.test(r.sha256)&&/^[0-9a-f]{40}$/.test(r.git_blob_sha1)&&pins.files[r.path]===r.sha256);
  for(const [n,s]of Object.entries(files)) {
    if(n==='gate_pins.json'||['BODY_BINDINGS.json','SOURCE_MANIFEST.json'].includes(n))continue;
    const r=by[n],p=fp(s);
    ck('supplied_whole_body:'+n,!!r&&['bytes','sha256','git_blob_sha1','mode'].every(k=>r[k]===p[k])&&pins.files[n]===p.sha256);
  }
  ck('file_counts',req.current_file_count===Object.keys(pins.files).length+1&&req.pin_count===Object.keys(pins.files).length&&req.immutable_approval_count===Object.keys(pins.files).length-1);
  ck('review_map_exclusion',req.immutable_approval_excludes_only==='INDEPENDENT_CONTROL_REVIEW.json'&&req.approved_handoff_file==='ACCEPTED53_HANDOFF.json');
  ck('six_executed_code_bindings',code.length===6&&eq(req.approved_code_sha256,Object.fromEntries(code.map(n=>[n,pins.files[n]]))));
  for(const n of code)ck('code_body:'+n,fp(files[n]).sha256===pins.files[n]);
  for(const n of ['runtime_helpers.py','restore_imports.py','consumer_runtime_hydrate.py','runtime_manifest.json'])ck('unchanged_helper_runtime:'+n,files[n]===files['original51/'+n]);
  ck('actual_baseline_commit',git.baseline.commit.sha==='cfda06fa3779c6067bacbcefa00816abbfbdb824'&&git.baseline.packet.sha==='08972354fc6233d505e7478869e0ecee3512d046'&&!git.baseline.packet.truncated);
  ck('baseline_full2392',base.files.length===2392&&Object.keys(oldgit).length===2392&&Object.keys(oldpins.files).length===2391);
  for(const r of base.files){const g=oldgit[r.original_path],c=by[r.current_path];ck('original51_complete_identity:'+r.original_path,r.current_path==='original51/'+r.original_path&&!!g&&!!c&&g.mode===r.mode&&g.size===r.bytes&&g.sha===r.git_blob_sha1&&['mode','bytes','sha256','git_blob_sha1'].every(k=>r[k]===c[k])&&r.sha256===(r.original_path==='gate_pins.json'?fp(files['original51/gate_pins.json']).sha256:oldpins.files[r.original_path]));}
  const prior=J('original51/INDEPENDENT_CONTROL_REVIEW.json');
  ck('genuine_baseline_control',prior.status==='PASS_FOURTEEN_FOURTH_PRUNING_FIFTH51_SOURCE_CONTROL_REVIEW_INACTIVE'&&prior.candidate.commit==='f487785ca322247a5619571dd81078dc2d433a60'&&fp(files['original51/INDEPENDENT_CONTROL_REVIEW.json']).sha256==='0d2a917ac9a5de61481a90542d785d83babb6f7b362bba1fa9942e02487d5a43');
  ck('genuine_baseline_immutable_map',eq(prior.approved_immutable_input_sha256,Object.fromEntries(Object.entries(oldpins.files).filter(([n])=>n!=='INDEPENDENT_CONTROL_REVIEW.json'))));
  for(const [file,delta]of [['run_gate.py','CONTROLLER_DELTA.json'],['WORKFLOW.yml','WORKFLOW_DELTA.json']]){
    const d=J(delta);let forward=files['original51/'+file],back=files[file];
    for(const [i,g]of d.groups.entries()){const count=forward.split(g.before).length-1;ck('forward_count:'+file+':'+i,count===g.occurrences);forward=forward.split(g.before).join(g.after);ck('delta_before_hash:'+file+':'+i,eq(fp(g.before),g.before_identity));ck('delta_after_hash:'+file+':'+i,eq(fp(g.after),g.after_identity));}
    for(const [i,g]of [...d.groups].reverse().entries()){ck('inverse_count:'+file+':'+i,back.split(g.after).length-1===g.occurrences);back=back.split(g.after).join(g.before);}
    ck('whole_forward:'+file,forward===files[file]);ck('whole_inverse:'+file,back===files['original51/'+file]);
    ck('whole_delta_hashes:'+file,eq(d.before,fp(back))&&eq(d.after,fp(forward)));
  }
  const dcfg=J('CONFIG_DELTA.json');let inverse={...pins};delete inverse.files;
  for(const g of [...dcfg.groups].reverse()){ck('config_after:'+g.key,!!g.had_after===Object.prototype.hasOwnProperty.call(inverse,g.key)&&(!g.had_after||eq(inverse[g.key],g.after)));if(g.had_before)inverse[g.key]=g.before;else delete inverse[g.key];}
  const oldwithout={...oldpins};delete oldwithout.files;ck('whole_config_inverse',eq(inverse,oldwithout));
  const unit=s=>s.slice(s.indexOf('        def stage('),s.indexOf('        need(len(record["targets"])'));
  const native=unit(files['run_gate.py']);ck('native_unit_byte_exact',native===unit(files['original51/run_gate.py'])&&fp(native).bytes===3921&&fp(native).sha256==='cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4');
  for(const s of ['proc.wait(timeout=WALL_SECONDS)','os.killpg(proc.pid, signal.SIGKILL)','preexec_fn=limits','-DwarningAsError=true','-DautoImplicit=false','-DElab.async=false','-s65536','stage(target, "official_replay"','stage(target, "imported_audit"'])ck('native_preserved:'+s,native.includes(s));
  ck('full_restoration_postguards',files['run_gate.py'].includes('and len(intake["modules"]) == 53')&&files['run_gate.py'].includes('stat.S_IMODE(source.stat().st_mode) == stat.S_IMODE(obj.stat().st_mode) == 0o444')&&files['run_gate.py'].includes('need(set(snapshot) == set(plan)')&&files['run_gate.py'].includes('original_unknown_runtime_fields_preserved=True'));
  ck('complete_final_scope',files['run_gate.py'].includes('len(record["targets"]) == 1 and len(record["stages"]) == 3')&&files['run_gate.py'].includes('record["native_processes_started"] == 3 and record["native_launch_attempts"] == 3')&&files['run_gate.py'].includes('and len(objects) == 1'));
  const old=J('original51/accepted_imports.json'),manifest=J('accepted_imports.json'),comp=J('FOURTH_PRUNING_ACCEPTED_COMPONENTS.json'),a=J('admitted_fourth_pruning/ROOT_NATIVE_ACCEPTANCE.json'),run=J('admitted_fourth_pruning/run.json');
  ck('root_admission_exact_bytes',fp(files['admitted_fourth_pruning/ROOT_NATIVE_ACCEPTANCE.json']).bytes===94096&&fp(files['admitted_fourth_pruning/ROOT_NATIVE_ACCEPTANCE.json']).sha256==='a76e9fd4eae66995badc2e44fc30368d69cac6b597141600fa6ecf9188e020d8');
  ck('root_admission_real_schema',a.status==='GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION'&&a.accepted_modules===3&&a.accepted_endpoints===3&&a.accepted_inputs_before===51&&a.branch_closure_count_after===54&&a.global_union_count_claimed===false);
  ck('pair_component_authority',eq(comp.root_acceptance,a)&&comp.root_acceptance_commit==='f2127f41d18ac88a128ac2e1d67f8c4a5ad375d3'&&comp.Fifth_dependency===false&&eq(comp.selected_modules,a.targets.slice(0,2).map(t=>t.module)));
  ck('old51_records_exact',eq(manifest.imports.slice(0,51),old.imports)&&eq(manifest.providers,old.providers)&&eq(manifest.records,old.records));
  const changed=['purpose','accepted_roots','imports','authority','fourth_pruning_extension_authority'];
  ck('only_manifest_extension_fields',eq(Object.fromEntries(Object.entries(manifest).filter(([k])=>!changed.includes(k))),Object.fromEntries(Object.entries(old).filter(([k])=>!changed.includes(k)))));
  ck('only_two_admitted_rows',manifest.imports.length===53&&eq(manifest.imports.slice(51),comp.rows)&&comp.rows.length===2&&eq(manifest.accepted_roots,[comp.rows[1].module]));
  for(let i=0;i<51;i++)ck('historical51_record:'+i,eq(manifest.imports[i],old.imports[i]));
  for(let i=0;i<2;i++){
    const r=comp.rows[i],t=a.targets[i],v=r.original_acceptance;
    ck('pair_exact_source_provider:'+i,eq(r.source,t.source));ck('pair_exact_object_provider:'+i,eq(r.object,t.object));
    ck('pair_exact_module_imports:'+i,r.module===t.module&&eq(r.imports,t.source_imports));
    ck('pair_full_original_scope:'+i,t.original_binders===17&&t.original_premises===14&&t.conclusion_implications===5&&t.additional_public_premises===0);
    ck('pair_shared_receipt_counts:'+i,v.accepted_modules===3&&v.accepted_endpoints===3&&v.selected_target_index===i&&eq(v.original_run,a.original_run)&&eq(v.original_target,run.targets[i])&&eq(v.stages,run.stages.slice(i*3,i*3+3)));
    ck('pair_nulls_and_types:'+i,v.trace_sha256===null&&v.canonical_replay_key===null&&v.full_public_type===t.complete_source_type&&v.full_audit_type===t.complete_literal_audit_type&&v.public_telescope===t.public_telescope&&eq(v.qualifications,a.qualifications));
    for(const role of ['source','object','audit']){const p=t[role];ck('original_two_mode_fields:'+i+':'+role,p.kind==='repository_file'&&p.commit==='995217f497f6863b875322cf1db2f0be5c6da6e3'&&p.original_zip_mode===33188&&p.original_permission_mode===420&&p.mode==='100644');}
    const src=files['admitted_fourth_pruning/sources/'+t.label+'.lean.txt'],aud=files['admitted_fourth_pruning/audits/'+t.label+'.lean.txt'];
    ck('accepted_source_whole:'+i,fp(src).sha256===t.source.sha256&&fp(src).bytes===t.source.bytes&&fp(src).git_blob_sha1===t.source.git_blob_sha1);
    ck('accepted_audit_whole:'+i,fp(aud).sha256===t.audit.sha256&&fp(aud).bytes===t.audit.bytes&&fp(aud).git_blob_sha1===t.audit.git_blob_sha1);
    ck('accepted_complete_source_type:'+i,src.split('theorem '+t.endpoints[0].split('.').pop())[1].split(' := by')[0]===t.complete_source_type);
    ck('accepted_complete_literal_audit_type:'+i,aud.split('\nexample')[1].split(' :=')[0]===t.complete_literal_audit_type);
  }
  ck('original_run_binding',run.source_commit==='cfda06fa3779c6067bacbcefa00816abbfbdb824'&&run.pins_sha256===fp(files['original51/gate_pins.json']).sha256&&fp(files['admitted_fourth_pruning/run.json']).sha256===a.native_receipt.sha256&&run.status==='passed'&&run.native_processes_started===9&&run.native_launch_attempts===9&&run.targets.length===3&&run.stages.length===9);
  ck('original_acquisition_qualifications',a.original_run.log_attempts===1&&a.original_run.artifact_attempts===1&&a.original_run.artifact_id===17936834861&&a.original_run.artifact_closed===true&&a.original_run.log_outcome==='Transport closed, no complete raw log string; no retry.');
  ck('original_runtime_and_unknowns',eq(run.runtime,pins.runtime)&&eq(a.runtime,pins.runtime)&&run.original_compiler_binary_sha256===null&&run.original_full_std_inventory===null&&run.original_unknown_runtime_fields_preserved===true);
  for(let i=0;i<run.stages.length;i++){
    const s=run.stages[i],t=a.targets[Math.floor(i/3)],pc=s.postcheck,log=files['admitted_fourth_pruning/logs/'+s.log];
    const expected=Object.fromEntries(a.targets.slice(0,Math.floor(i/3)+1).map(t=>[t.module.replaceAll('.','/')+'.olean',t.object.sha256]));
    ck('original_stage_exact_command:'+i,eq(Object.fromEntries(Object.keys(a.exact_native_commands[i]).map(k=>[k,s[k]])),a.exact_native_commands[i]));
    ck('original_stage_success:'+i,s.module===t.module&&s.stage===['compile','official_replay','imported_audit'][i%3]&&s.returncode===0&&s.status==='passed');
    ck('original_stage_log:'+i,fp(log).sha256===s.log_sha256&&(i%3!==1||log==='')&&!log.includes('sorryAx'));
    ck('original_stage_postguard:'+i,pc.status==='passed'&&pc.accepted_import_count===51&&pc.actual_link_count===51&&eq(pc.new_object_hashes,expected)&&eq(pc.restored_objects,{status:'passed',count:51})&&pc.failures.length===0&&pc.mode_failures.length===0);
    ck('original_runtime5151:'+i,pc.runtime.status==='passed'&&pc.runtime.actual_entries===5151&&pc.runtime.declared_records===5145&&pc.runtime.missing.length===0&&pc.runtime.extra.length===0&&pc.runtime.changed.length===0&&pc.runtime.expected_records_sha256===pc.runtime.actual_records_sha256);
  }
  ck('full_current_source_tree',source.files.length===42&&source.complete_candidate_files===34&&source.complete_review_additions===8&&source.review_commit==='88779732c1e0cfe8334961c7ffa4f8dec2fcc33a'&&git.source.packet.sha==='3a914b8486b5d7e6d1436b9b1b2e11ba7762ae46'&&Object.keys(sourcegit).length===42);
  for(const r of source.files){const g=sourcegit[r.path],p=fp(files[r.current_path]);ck('current_source_exact:'+r.path,r.current_path==='source_current/'+r.path&&!!g&&g.sha===r.git_blob_sha1&&g.size===r.bytes&&g.mode===r.mode&&['sha256','bytes','git_blob_sha1','mode'].every(k=>r[k]===p[k]));}
  const target=pins.targets[0],ep=J('ENDPOINTS.json').endpoints,contract=J('CURRENT_ENDPOINT_CONTRACT.json'),sr=J('source_current/INDEPENDENT_SOURCE_REVIEW.json');
  const sourceText=files[target.source_file],auditText=files[target.audit_file],short=target.endpoints[0].split('.').pop();
  const type=sourceText.split('theorem '+short)[1].split(' := by')[0],atype=auditText.split('\nexample')[1].split(' :=')[0];
  ck('one_full_current_endpoint',pins.targets.length===1&&ep.length===1&&eq(ep[0],contract)&&target.module===contract.module&&eq(target.endpoints,[contract.endpoint]));
  ck('unchanged_current_source',fp(sourceText).bytes===16321&&fp(sourceText).sha256==='355417f57566cd8866c35595f420408ef2d5e22a7bd367ab11ab35b655f7bd3c');
  ck('unchanged_current_audit',fp(auditText).bytes===8295&&fp(auditText).sha256==='fc93bacd6c155bfe6013f1270893316f2069e660ccee7c2423f43c414f0ad1c1');
  ck('genuine_current_source_review',sr.schema===1&&sr.status==='PASS_UNCOMPILED'&&sr.candidate.commit==='82be700eac045dd95701d657bbb0c2463ad88db1'&&sr.module===target.module&&sr.endpoint===contract.endpoint&&eq(sr.exact_source_scope,{new_modules:1,endpoints:1})&&sr.static_verification.check_count===963&&sr.static_verification.current_whole_files===34&&sr.native_acceptance===null);
  ck('full_source_type_exact',type===contract.literal_type&&type===sr.complete_source_type&&contract.full_declaration==='theorem '+short+type&&fp(type).sha256===contract.literal_type_sha256);
  ck('full_literal_audit_type_exact',atype===contract.audit_literal_type&&atype===sr.complete_literal_audit_type&&fp(atype).sha256===contract.audit_literal_type_sha256);
  ck('original17_14_five',sr.original_binders===17&&sr.original_premises===14&&sr.conclusion_implications===5&&contract.original_binders===17&&contract.original_premises===14&&contract.conclusion_implications===5&&(contract.public_telescope.match(/\([A-Za-z][A-Za-z0-9_]* :/g)||[]).length===17&&(contract.public_telescope.match(/\(h[A-Za-z0-9_]* :/g)||[]).length===14);
  ck('complete_public_telescope',contract.public_telescope===sr.public_telescope&&type.startsWith(contract.public_telescope)&&atype.startsWith(contract.public_telescope));
  ck('retained_full_pruning',contract.retained_entire_pruning_conclusion===true&&contract.additional_public_premises===0&&contract.native_acceptance===null&&eq(contract.literal_support,J('original51/ENDPOINTS.json').endpoints[0].literal_support));
  ck('actual_compile_and_audit_print_contract',eq([...sourceText.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]),[short])&&eq([...auditText.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]),target.endpoints));
  const closure=J('EXACT_SOURCE_CLOSURE.json'),frozen=J('source_current/EXACT_SOURCE_CLOSURE.json'),res=J('DEPENDENCY_ADMISSION_RESOLUTION.json');
  const graph=Object.fromEntries(manifest.imports.map(r=>[r.module,r.imports])),tg={[target.module]:target.source_imports};
  ck('exact53_minimal_closure',eq(closure.accepted_graph,graph)&&eq(closure.target_graph,tg)&&eq(closure.graph,{...graph,...tg})&&closure.accepted_inputs===53&&closure.pending_inputs===0&&closure.pending_admission_inputs===0&&closure.new_modules===1&&closure.endpoints===1&&closure.native_stages===3&&closure.total_nodes===54&&closure.project_edges===90&&closure.standard_edges===5);
  ck('historical_pending_closure_preserved',frozen.accepted_inputs===51&&frozen.pending_inputs===2&&frozen.native_acceptance===null&&frozen.new_object===null&&eq(frozen.graph,closure.graph)&&eq({...frozen.accepted_graph,...frozen.pending_graph},graph)&&eq(res.historical_fifteenth_source_closure,frozen));
  ck('separate_actual_admission_resolution',res.current_native_admission.commit===comp.root_acceptance_commit&&eq(res.current_accepted_rows,comp.rows)&&res.historical_source_freeze_labels_unchanged===true&&res.native_acceptance_of_new_targets===null&&res.Fifth_dependency===false);
  ck('Fifth_outside_dependency_cone',!Object.hasOwn(closure.graph,a.targets[2].module));
  const reached=new Set(),active=new Set();let valid=true,order=[];
  function visit(n){if(!n.startsWith('P196.')){valid=valid&&n==='Std';return;}if(active.has(n)||!Object.hasOwn(closure.graph,n)){valid=false;return;}if(reached.has(n))return;active.add(n);for(const d of closure.graph[n])visit(d);active.delete(n);reached.add(n);order.push(n);}
  visit(target.module);ck('exact_reachable_acyclic_cone',valid&&reached.size===54&&eq([...reached].sort(),Object.keys(closure.graph).sort()));
  const edge=Object.values(closure.graph).flat();ck('actual_edge_counts',edge.filter(x=>x.startsWith('P196.')).length===90&&edge.filter(x=>x==='Std').length===5);
  const out=J('OUTPUT_AND_PRESERVATION_POLICY.json'),wf=files['WORKFLOW.yml'];
  ck('workflow_native_scope',wf.includes('timeout-minutes: 150')&&wf.includes('cancel-in-progress: false')&&wf.includes('github.run_attempt == 1')&&wf.includes('--check')&&wf.includes('persist-credentials: false'));
  ck('workflow_exact_one_object',out.exact_new_object_paths.length===1&&wf.includes('allowed_objects={'+JSON.stringify(out.exact_new_object_paths[0])+'}'));
  ck('workflow_current_projection',out.post_seal_projection_paths.length===9&&out.post_seal_projection_paths.every(n=>wf.includes(JSON.stringify(n)))&&wf.includes('"bytes":16321,"sha256":"355417f57566cd8866c35595f420408ef2d5e22a7bd367ab11ab35b655f7bd3c"')&&wf.includes('"bytes":8295,"sha256":"fc93bacd6c155bfe6013f1270893316f2069e660ccee7c2423f43c414f0ad1c1"'));
  ck('honest_old_binary_export_omissions',out.old_objects_omitted_only_from_future_export.length===4&&out.old_objects_omitted_only_from_future_export.every(x=>x.packet_path.startsWith('original51/')&&by[x.packet_path]?.sha256===x.sha256));
  ck('root_only_finalization',J('FINALIZATION_CONTRACT.json').root_only_dispatch_and_intake===true&&J('READINESS.json').native_acceptance===null);
  ck('safe_input_recipe',J('AUTHOR_DATA_INPUT_RECIPE.json').paths.every(n=>Object.hasOwn(files,n))&&!Object.keys(files).some(n=>n.includes('TRANSFER_PRIVATE')));
  return {schema:1,status:checks.every(x=>x.pass)?'PASS_AUTHOR_FIFTEENTH53_DATA_ONLY':'FAIL_AUTHOR_FIFTEENTH53_DATA_ONLY',check_count:checks.length,checks,failed:checks.filter(x=>!x.pass),scope,execution:{Lean:0,controller:0,project_helper:0,AST:0,model:0,provider:0,ref:0},coverage:'Supplied whole text bodies and full actual original51/source Git identity maps; four deliberately omitted historical binary bodies are preserved by exact existing Git-tree reuse, not claimed as fresh local whole reads.'};
}
