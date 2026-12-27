function verifyCase59Preparation(files,H){
  const records=[];const check=(id,pass)=>{records.push({id,pass:pass===true});};const J=n=>JSON.parse(files[n]);const eq=(a,b)=>H.canon(a)===H.canon(b);
  const recipe=J("PREPARATION_DATA_INPUT_RECIPE.json");
  for(const row of recipe.inputs){const actual=H.fingerprint(files[row.path]);check("whole_recipe_text:"+row.path,actual.bytes===row.bytes&&actual.sha256===row.sha256&&actual.git_blob_sha1===row.git_blob_sha1);}
  const scope=J("PREPARATION_SCOPE.json"),target=J("TARGETS.json").targets[0],authority=J("TARGETS.json").source_authorities[target.module],ep=J("ENDPOINTS.json").endpoints[0],sig=J("TARGETS.json").signature;
  check("explicit_blocked_status",scope.status==="BLOCKED_PENDING_GENUINE_EIGHTEENTH_ADMISSION"&&scope.current_accepted_inputs===58&&scope.provider_interface_complete===false);
  check("exact_prospective_scope",eq(scope.proposed_scope,{accepted_inputs:59,new_modules:1,new_endpoints:1,native_stages:3}));
  check("expected_graph_only",eq(scope.expected_graph,{nodes:60,project_edges:97,standard_edges:5}));
  check("no_execution_or_ref",scope.originals_reacquired===false&&scope.native_processes===0&&scope.model_execution===false&&scope.refs_changed===0);
  const code=files["run_gate.py"],work=files["WORKFLOW.yml"];
  check("explicit_provider_implementation_stop",code.includes("CURRENT_PROVIDER_INTERFACE_COMPLETE = False")&&code.includes("ADMISSION_COMMIT = None")&&code.includes('raise RuntimeError("Pending explicit actual Eighteenth admission/provider implementation; this preparation cannot run")'));
  for(const [label,current,delta,prior] of [["controller",code,J("CONTROLLER_DELTA.json"),files["original58/run_gate.py"]],["workflow",work,J("WORKFLOW_DELTA.json"),files["original58/WORKFLOW.yml"]]]){
    check(label+"_baseline_identity",H.fingerprint(prior).sha256===delta.baseline.sha256);
    check(label+"_current_identity",H.fingerprint(current).sha256===delta.current.sha256);
    let value=prior;for(const g of delta.groups){const count=g.occurrences===undefined?1:g.occurrences;check(label+"_forward_count:"+g.id,value.split(g.before).length-1===count);value=value.split(g.before).join(g.after);}check(label+"_whole_forward",value===current);
    for(const g of [...delta.groups].reverse()){const count=g.occurrences===undefined?1:g.occurrences;check(label+"_inverse_count:"+g.id,value.split(g.after).length-1===count);value=value.split(g.after).join(g.before);}check(label+"_whole_inverse",value===prior);
  }
  const ns=code.indexOf("        def stage("),ne=code.indexOf('        need(len(record["targets"])',ns),native=H.fingerprint(code.slice(ns,ne));
  check("native3921_unchanged",native.bytes===3921&&native.sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
  check("restore59_count",code.includes('and len(intake["modules"]) == 59, "Fifty-nine original inputs were not restored")'));
  check("one_added_restore_counter",code.includes("accepted_three_fifteenth_count=1, accepted_seventeenth_count=1, accepted_eighteenth_count=1,"));
  const claim=J("ACTUAL_NATIVE_CLAIM.json").task;
  check("actual_owned_claim",eq(claim,{taskId:"p196-r64-eighteenth-case-exclusion-native-59-1-1",agentNumber:64,owner:"bowen",fence:1,status:"active",resultEventId:null,updatedAt:1798350601692,expiresAt:1798351501692}));
  check("claim_is_snapshot",J("ACTUAL_NATIVE_CLAIM.json").snapshot_is_not_live_authority===true);
  check("strict_current_claim_guard",code.includes('NATIVE_FENCE = 1')&&code.includes('claim["fence"] == NATIVE_FENCE')&&code.includes('pins["native_task_fence"] == NATIVE_FENCE'));
  const source=files[target.source_file],audit=files[target.audit_file],review=J(authority.file),bindings=J(authority.bindings_file),root=J("case_root_authentication/ROOT_SOURCE_AUTHENTICATION.json");
  for(const role of ["source","audit"]){const raw=role==="source"?source:audit,pin=H.fingerprint(raw);check("exact_"+role,pin.bytes===target[role+"_bytes"]&&pin.sha256===target[role+"_sha256"]&&pin.sha256===review[role].sha256&&pin.git_blob_sha1===review[role].git_blob_sha1);}
  check("source_review_whole",H.fingerprint(files[authority.file]).sha256===authority.sha256&&H.fingerprint(files[authority.file]).bytes===authority.bytes);
  check("source_review_bindings_whole",H.fingerprint(files[authority.bindings_file]).sha256===authority.bindings_sha256&&H.fingerprint(files[authority.bindings_file]).bytes===authority.bindings_bytes);
  check("genuine_source_scope",review.schema===1&&review.status==="PASS_UNCOMPILED"&&review.candidate.commit===scope.source_commit&&eq(review.exact_source_scope,{new_modules:1,endpoints:1}));
  check("actual_reduced_companion_candidate",eq(bindings.candidate,authority.bindings_candidate)&&eq(bindings.candidate,{commit:review.candidate.commit,root:review.candidate.root,packet_tree:review.candidate.packet_tree}));
  check("controller_uses_actual_reduced_companion",code.includes('pair_bindings["candidate"] == authority["bindings_candidate"]')&&code.includes('set(pair_bindings["candidate"]) == {"commit","root","packet_tree"}'));
  check("full17_14_five",review.original_binders===17&&review.original_premises===14&&review.conclusion_implications===5&&eq(review.additional_public_premises,[])&&sig.explicit_arguments===17&&sig.proof_premises===14&&sig.conclusion_implications===5);
  const short=target.endpoints[0].split(".").at(-1),marker="theorem "+short,stype=source.split(marker)[1].split(" := by")[0],atype=audit.split("\nexample")[1].split(" :=")[0];
  check("complete_source_type",stype===review.complete_source_type&&stype===review.full_type&&stype===ep.literal_type&&H.fingerprint(stype).sha256===ep.literal_type_sha256);
  check("complete_literal_audit",atype===review.complete_literal_audit_type&&atype===review.full_literal_type&&atype===ep.audit_literal_type&&H.fingerprint(atype).sha256===ep.audit_literal_type_sha256);
  check("original_telescope_exact",review.public_telescope===ep.public_telescope&&stype.startsWith(ep.public_telescope)&&atype.startsWith(ep.public_telescope));
  const im=s=>[...s.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);check("source_direct_supplier",eq(im(source),target.source_imports)&&target.source_imports.length===1&&target.source_imports[0].endsWith(".OuterElevenTenEightSeventeenFourteenThreeNineEighteenthSupport"));
  check("audit_only_current_target",eq(im(audit),[target.module]));
  const prints=s=>[...s.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]);check("exact_source_print",eq(prints(source),sig.source_print_names));check("exact_audit_print",eq(prints(audit),sig.audit_print_names));
  check("actual_root_source_authentication",root.status==="PASS_ROOT_COMPLETE_SOURCE_AUTHENTICATION"&&root.candidate.commit===review.candidate.commit&&root.genuine.commit===scope.source_review_commit&&root.compiled===false&&root.native_acceptance===null&&root.approved_for_native===false);
  check("historical_source_scope_preserved",eq(root.scope,{accepted_inputs:57,pending_inputs:2,new_modules:1,endpoints:1,nodes:60,project_edges:97,standard_edges:5,original_binders:17,original_premises:14,conclusion_implications:5,additional_public_premises:[]}));
  check("root_exact_prior_reproduction_counts",eq(root.reproduction.results.map(x=>[x.name,x.check_count,x.failed,x.byte_exact]),[["independent",5084,0,true],["author",2673,0,true],["schema",34,0,true]]));
  const sb=J("SOURCE_CURRENT_BINDINGS.json");check("three_exact_source_grafts",sb.grafts.length===3&&eq(sb.graft_prefixes,["case_source","case_review","case_root_authentication"]));
  for(const g of sb.grafts){check("source_graft_count:"+g.prefix,g.rows.length===g.file_count);check("source_graft_tree:"+g.prefix,H.buildGitTree(g.rows,H).sha===g.packet_tree);for(const row of g.rows)check("source_graft_row:"+g.prefix+"/"+row.path,row.mode==="100644"&&Number.isSafeInteger(row.bytes)&&/^[0-9a-f]{64}$/.test(row.sha256)&&/^[0-9a-f]{40}$/.test(row.git_blob_sha1));}
  const bp=J("BASELINE58_PRESERVATION.json"),oldpins=J("original58/gate_pins.json"),oldreview=J("original58/INDEPENDENT_CONTROL_REVIEW.json"),oldmanifest=J("original58/accepted_imports.json");
  check("actual_active58_ancestry",bp.actual_head==="5612974443bd9191dcbc5f43bc05e3c87a273f20"&&bp.actual_packet_tree==="1674a4b75ca961547330a4408e3d18c21d5d7263"&&bp.actual_rows.length===3373&&bp.file_count===3373);
  check("actual_active58_packet",H.buildGitTree(bp.actual_rows,H).sha===bp.actual_packet_tree);
  check("actual58_native_scope",oldpins.enabled===true&&eq(oldpins.new_scope,{accepted_inputs:58,new_modules:1,new_endpoints:1,native_stages:3})&&oldpins.native_task_fence===2);
  check("genuine_prior_controls",oldreview.status==="PASS_EIGHTEENTH_CARRY_MODULO58_SOURCE_CONTROL_REVIEW_INACTIVE"&&eq(oldreview.approved_scope,oldpins.new_scope));
  check("actual_old58_manifest",oldmanifest.imports.length===58&&new Set(oldmanifest.imports.map(x=>x.module)).size===58);
  check("new_case_absent_from_accepted58",!oldmanifest.imports.some(x=>x.module===target.module));
  const obs=J("OBSERVED_EIGHTEENTH_ORIGINAL.json"),orig=J("observed_eighteenth/ROOT_ORIGINAL_NATIVE_DATA.json"),run=J("observed_eighteenth/selected_originals/r64-eighteenth-carry-modulo-native/evidence/run.json");
  check("observed_original_only",obs.root_native_admission===null&&obs.accepted_input_promotion===false&&orig.root_native_admission===false&&orig.independent_review_pending===true);
  check("actual_successful_supplier_run",run.status==="passed"&&run.source_commit===bp.actual_head&&run.accepted_import_count===58&&run.stages.length===3&&run.targets.length===1&&run.targets[0].status==="passed");
  check("actual_three_ordered_stages",eq(run.stages.map(x=>[x.stage,x.status,x.returncode]),[["compile","passed",0],["official_replay","passed",0],["imported_audit","passed",0]]));
  check("actual_object_mode_identity",eq(obs.object,orig.new_object)&&obs.object.bytes===8725072&&obs.object.sha256==="7a0acc21bc0a073102f3e4aa07975d5467702081d188ff696831d50747422411"&&obs.object.git_blob_sha1==="a4d8337cf3f6da712fdadad1b9d1af91a48ee42a"&&obs.object.original_zip_mode===420&&obs.object.original_zip_mode_raw===33188);
  check("no_full_zip_claim",obs.whole_inner_archive_digest_recomputed===false&&obs.full_original_zip_acquisition===false&&orig.artifact_provider_requests===0);
  const projection=J("CURRENT_PROJECTION_CONTRACT.json");check("nine_current_projection_paths",projection.expected_paths.length===9&&new Set(projection.expected_paths).size===9&&projection.expected_paths.every(p=>work.includes(p)));
  check("exact_source_projection",projection.source.bytes===target.source_bytes&&projection.source.sha256===target.source_sha256&&work.includes("'bytes': "+target.source_bytes+", 'sha256': '"+target.source_sha256+"'"));
  check("exact_audit_projection",projection.audit.bytes===target.audit_bytes&&projection.audit.sha256===target.audit_sha256&&work.includes("'bytes': "+target.audit_bytes+", 'sha256': '"+target.audit_sha256+"'"));
  check("future_object_fields_unknown",projection.object.bytes===null&&projection.object.sha256===null&&projection.run_id===null&&projection.job_id===null&&projection.head===null);
  check("archive_before_projection",work.indexOf("with zipfile.ZipFile(out,'w'")<work.indexOf("# Read-only byte projection after the original archive has been sealed.")&&work.includes("Projection failure never changes the sealed artifact or native acceptance."));
  check("compact_bounds_unchanged",projection.raw_total_bound===16777216&&projection.compressed_total_bound===4194304&&projection.chunk_bytes===24576);
  check("review_pending",J("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_CURRENT_INDEPENDENT_REVIEW"&&J("INDEPENDENT_CONTROL_REVIEW.json").native_execution_approved===false);
  return {schema:1,status:records.every(x=>x.pass)?"PASS_BLOCKED_CASE59_PREPARATION_DATA":"FAIL_BLOCKED_CASE59_PREPARATION_DATA",check_count:records.length,failed:records.filter(x=>!x.pass).length,records,execution:{pure_javascript_data:true,Python:false,AST:false,controller:false,helper:false,Lean:false,model:false,native:false,provider_originals:0,refs:0},qualification:"The prior genuine suites are bound as immutable historical facts and were not rerun. Successful original Eighteenth is observed; Root admission remains pending. This is author preparation DATA, not independent current controls."};
}
