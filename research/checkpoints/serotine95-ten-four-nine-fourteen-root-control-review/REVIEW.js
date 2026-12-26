function reviewTenFourNineGate(I,U,P) {
  const checks=[];
  const ck=(name,pass,detail={})=>{checks.push({name,pass:!!pass,...detail});if(!pass)throw Error("Root control review: "+name);};
  const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;
  const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
  const hash=s=>U.sha256(U.utf8encode(s));
  const bytes=s=>U.utf8encode(s).length;
  const file=n=>I.files[n];
  const J=n=>JSON.parse(file(n).content);
  const pin=(label,f,p)=>{ck(label+"_bytes",bytes(f.content)===p.bytes);ck(label+"_sha256",hash(f.content)===p.sha256);ck(label+"_git",f.sha===(p.git_blob||p.git_blob_sha1));};
  const scope=J("scope.json"),contract=J("CONTROL_REVIEW_CONTRACT.json"),manifest=J("INPUT_MANIFEST.json"),project=J("PROJECT_CLOSURE.json");
  const controller=file("prepare_ten_four_nine_fourteen_gate.py").content;
  const workflow=file("research-serotine95-ten-four-nine-fourteen.yml.txt").content;
  const baseline=J("BASELINE_BINDINGS.json"),delta=J("CONTROL_DELTA.json"),functions=J("FUNCTION_BINDINGS.json");
  pin("original_baseline_controller",I.baselineController,baseline.controller);
  pin("original_baseline_workflow",I.baselineWorkflow,baseline.workflow);
  pin("genuine_original_control_peer",I.baselinePeer,baseline.genuine_control_baseline);
  ck("original_control_peer_pass",JSON.parse(I.baselinePeer.content).status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
  ck("six_control_roles",Object.keys(contract.roles).length===6);
  for(const [name,p] of Object.entries(contract.roles)){
    ck(name+"_current_packet_path",p.path.startsWith(I.prefix+"/"));
    pin(name,file(p.path.slice(I.prefix.length+1)),p);
    ck(name+"_manifest_binding",eq(manifest.roles[name],p));
  }
  const transform=(label,before,after,patches,count)=>{
    ck(label+"_fixed_patch_count",patches.length===count);
    let forward=before;
    for(const [i,p] of patches.entries()){
      ck(label+"_forward_occurrences_"+i,forward.split(p.before).length-1===p.occurrences,{id:p.id});
      forward=forward.split(p.before).join(p.after);
    }
    ck(label+"_complete_forward",forward===after);
    let back=after;
    for(const [i,p] of patches.slice().reverse().entries()){
      ck(label+"_inverse_occurrences_"+i,back.split(p.after).length-1===p.occurrences,{id:p.id});
      back=back.split(p.after).join(p.before);
    }
    ck(label+"_complete_inverse",back===before);
  };
  transform("controller",I.baselineController.content,controller,delta.controller.ordered_substitutions,25);
  transform("workflow",I.baselineWorkflow.content,workflow,delta.workflow.ordered_substitutions,7);
  pin("current_controller_delta",file("prepare_ten_four_nine_fourteen_gate.py"),delta.controller.current);
  pin("current_workflow_delta",file("research-serotine95-ten-four-nine-fourteen.yml.txt"),delta.workflow.current);
  const repair=J("SUMMARY_REPAIR.json"),fix=repair.correction;
  ck("identified_original_summary_defect",I.previousController.content.includes(fix.before));
  ck("exact_summary_fix_forward",I.previousController.content.split(fix.before).join(fix.after)===controller);
  ck("exact_summary_fix_inverse",controller.split(fix.after).join(fix.before)===I.previousController.content);
  ck("summary_matches_three_three_nine",controller.includes('"strict_compilations":3,"official_same_object_replays":3,"native_processes":9'));
  const oldRegions=P(I.baselineController.content),currentRegions=P(controller);
  ck("complete_region_names_unchanged",eq(oldRegions.map(x=>[x.name,x.kind]),currentRegions.map(x=>[x.name,x.kind])));
  ck("function_inventory_complete",functions.regions.length===currentRegions.length);
  for(const r of functions.regions){
    const old=oldRegions.find(x=>x.name===r.name),cur=currentRegions.find(x=>x.name===r.name);
    ck("region_"+r.name+"_before",!!old&&bytes(old.body)===r.before.bytes&&hash(old.body)===r.before.sha256);
    ck("region_"+r.name+"_after",!!cur&&bytes(cur.body)===r.after.bytes&&hash(cur.body)===r.after.sha256);
    ck("region_"+r.name+"_identity_flag",r.byte_identical===(old.body===cur.body));
  }
  const nested=["NativeGate.stage.kill_group","NativeGate.stage.interrupt"];
  const callables=currentRegions.filter(x=>x.kind==="def"&&!nested.includes(x.name));
  const changed=callables.filter(x=>x.body!==oldRegions.find(y=>y.name===x.name).body).map(x=>x.name);
  ck("thirty_two_whole_callables",callables.length===32);
  ck("only_five_changed_callables",eq(changed,["load_scope","bind_control_review","preflight","NativeGate.execute","collect"]));
  ck("twenty_seven_unchanged_callables",callables.length-changed.length===27);
  for(const n of nested)ck("unchanged_nested_"+n,currentRegions.find(x=>x.name===n).body===oldRegions.find(x=>x.name===n).body);
  for(const n of ["review_bytes","restore_original_imports","prepare","native_limits","child_limits","observed_axioms","NativeGate.require_integrity","NativeGate.direct_dependencies","NativeGate.stage"])
    ck("unchanged_critical_"+n,currentRegions.find(x=>x.name===n).body===oldRegions.find(x=>x.name===n).body);

  const F="P196.Foundations.LychrelDigitSums",N="P196.Actual196NongrowthAdjacency.";
  const expectedModules=[N+"TenFourSurvivingParentIncomingProfile",N+"NineFourteenTenNineIncomingProfile",N+"ReturnedFourthParentBitZero"];
  const expectedEndpoints=[
    [expectedModules[0]+".actual196_ten_four_surviving_parent_incoming_profile"],
    [expectedModules[1]+".actual196_nine_fourteen_ten_nine_incoming_profile"],
    [expectedModules[2]+".actual196_row_cannot_have_ten_thirteen_six_returned_fourth_prefix",
     expectedModules[2]+".actual196_row_cannot_have_ten_thirteen_fifteen_returned_fourth_prefix",
     expectedModules[2]+".actual196_returned_fourth_affine_parent_first_bit_zero"]];
  ck("fixed_three_targets",eq(scope.targets.map(t=>t.module),expectedModules));
  ck("fixed_five_endpoints",eq(scope.targets.map(t=>t.endpoints),expectedEndpoints));
  ck("fixed_three_five_nine_one_counts",scope.new_module_count===3&&scope.new_endpoint_count===5&&scope.new_native_stages===9&&scope.old_module_count===1);
  ck("descriptor_matches_actual_targets",hash(JSON.stringify(sort(scope.targets)))==="6eb37f4767bb325fdb15b0f58876e556dc544b42f6770c0b2eb5fb956a93add5");
  ck("descriptor_in_controller",controller.includes('TARGET_DESCRIPTOR_SHA="6eb37f4767bb325fdb15b0f58876e556dc544b42f6770c0b2eb5fb956a93add5"'));
  ck("scope_still_inactive",scope.status==="UNFROZEN"&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
  ck("reserved_branch_exact",scope.activation_branch==="research/serotine95-ten-four-nine-fourteen-native-20261224");
  for(const k of ["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"])ck("zero_"+k,scope[k]===0);
  ck("no_unselected_scope",scope.pending119_dependencies.length===0&&scope.canonical_verifier_invoked===false);
  ck("source_preservation_flags",scope.target_sources_unchanged===true&&scope.authentic_original_receipt_binding===true);
  ck("project_exact_counts",project.old_module_count===1&&project.new_module_count===3&&project.new_endpoint_count===5&&project.new_native_stages===9);
  ck("project_order",eq(project.project_order,[F,...expectedModules]));
  ck("one_original_foundation",project.old_modules.length===1&&project.old_modules[0].module===F&&project.old_modules[0].new_native_calls===0);
  ck("original_foundation_object_identity",project.old_modules[0].object_bytes===13922984&&project.old_modules[0].object_sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4");
  ck("original_foundation_source_identity",project.old_modules[0].source_bytes===218799&&project.old_modules[0].source_sha256==="ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57");
  ck("no_other_project_dependencies",project.unselected_dependencies.length===0&&project.native_reexecution_of_old===0);
  ck("exact_new_project_nodes",eq(project.new_modules,scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}))));
  const intake=J("INTAKE.json"),grafts=J("ORIGINAL_GIT_BINDINGS.json");
  ck("intake_foundation_only",eq(intake.selected_old_modules,[F]));
  ck("intake_zero_old_native",intake.old_module_builds===0&&intake.old_module_replays===0&&intake.synthetic_trace_files===0&&intake.synthetic_ledger_entries===0);
  ck("four_original_grafts_no_download",grafts.grafts.length===4&&grafts.original_payload_downloads===0);
  for(const g of grafts.grafts){const d=I.directory.find(x=>x.name===g.path);ck("graft_metadata_"+g.path,!!d&&d.sha===g.git_blob&&d.size===g.bytes,{method:"Original Git metadata only; no original payload acquisition."});}
  const closure=I.directory.find(x=>x.name==="minimal-dependency-closure.json");
  ck("unchanged_minimal_closure",closure.sha==="972c878632bfa1c254125b0b30098a9bd23f99af"&&closure.size===4268);
  const inventory=J("FULL_TYPE_INVENTORY.json");
  ck("full_type_inventory_scope",inventory.new_module_count===3&&inventory.new_endpoint_count===5&&inventory.modules.length===3);
  ck("inventory_pinned_in_controller",controller.includes('"sha256": "'+hash(file("FULL_TYPE_INVENTORY.json").content)+'"'));
  const allTypes={};
  for(const [i,t] of scope.targets.entries()){
    ck("target_"+i+"_foundation_only",eq(t.imports,[F]));
    ck("target_"+i+"_unchanged_sources",t.source_or_audit_edited===false);
    const src=file(t.source_path.slice(I.prefix.length+1)),aud=file(t.audit_path.slice(I.prefix.length+1));
    for(const [role,f] of [["source",src],["audit",aud]])pin("target_"+i+"_"+role,f,{bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]});
    if(I.originSources[i]!==null)ck("target_"+i+"_prior_original_source_readback",src.content===I.originSources[i]);
    if(I.originAudits[i]!==null)ck("target_"+i+"_prior_original_audit_readback",aud.content===I.originAudits[i]);
    const peerFile=file(t.original_source_review.local_file),peer=JSON.parse(peerFile.content);
    pin("target_"+i+"_genuine_peer",peerFile,t.original_source_review);
    ck("target_"+i+"_peer_original_copy",peerFile.content===I.originalPeers[i].content&&peerFile.sha===I.originalPeers[i].sha);
    ck("target_"+i+"_peer_pass",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.blockers.length===0&&peer.checks_failed===0&&peer.native_acceptance===false);
    ck("target_"+i+"_peer_identity",peer.reviewed_commit===t.source_origin_commit&&peer.module===t.module&&eq(peer.endpoints,t.endpoints));
    for(const role of ["source","audit"]){
      const q=peer[role];
      ck("target_"+i+"_"+role+"_peer_origin",q.commit===t[role+"_origin_commit"]&&q.path===t[role+"_origin_path"]&&q.bytes===t[role+"_bytes"]&&q.sha256===t[role+"_sha256"]&&q.git_blob_sha1===t[role+"_git_blob"]);
    }
    const pubs={},expanded={};
    for(const m of src.content.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const start=m.index+m[0].length;pubs[t.module+"."+m[1]]=src.content.slice(start,src.content.indexOf(":=",start)).trim();}
    const examples=[...aud.content.matchAll(/^example\b/gm)];
    ck("target_"+i+"_full_example_count",examples.length===t.endpoints.length&&t.explicit_imported_types===t.endpoints.length);
    for(const [j,m] of examples.entries()){const start=m.index+m[0].length;expanded[t.endpoints[j]]=aud.content.slice(start,aud.content.indexOf(":=",start)).trim();}
    ck("target_"+i+"_full_public_inventory",eq(Object.keys(pubs),t.endpoints));
    ck("target_"+i+"_full_imported_equal",eq(pubs,expanded));
    ck("target_"+i+"_peer_full_types",eq(peer.full_public_types,pubs)&&eq(peer.full_expanded_types,expanded)&&peer.full_expanded_audit_matches_public_type_byte_for_byte===true);
    const inv=inventory.modules.find(x=>x.module===t.module);
    ck("target_"+i+"_runtime_full_inventory",!!inv&&eq(inv.full_public_types,pubs)&&eq(inv.full_expanded_types,expanded)&&eq(inv.endpoints,t.endpoints));
    ck("target_"+i+"_actual_imports",eq(src.content.split("\n").filter(x=>x.trim().startsWith("import ")).map(x=>x.trim().slice(7)),[F]));
    ck("target_"+i+"_audit_import",eq(aud.content.split("\n").filter(x=>x.trim().startsWith("import ")).map(x=>x.trim().slice(7)),[t.module]));
    ck("target_"+i+"_no_holes_custom_axioms",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(src.content+"\n"+aud.content));
    const prints=[...src.content.matchAll(/^#print axioms (.+)$/gm)];
    ck("target_"+i+"_exact_source_prints",eq(prints.map(x=>x[1]),t.source_axiom_commands));
    ck("target_"+i+"_prints_inside_namespace",prints.every(x=>x.index>src.content.indexOf("namespace "+t.module+"\n")&&x.index<src.content.lastIndexOf("end "+t.module)));
    ck("target_"+i+"_audit_prints",eq([...aud.content.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),t.endpoints));
    Object.assign(allTypes,pubs);
  }
  ck("all_five_full_types",Object.keys(allTypes).length===5);

  ck("one_cpu_strict_flags",controller.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'));
  ck("unchanged_memory_time_caps",controller.includes("CAP=8*1024**3")&&controller.includes("BUDGET=1200"));
  ck("only_standard_axioms",controller.includes('ALLOWED={"propext","Classical.choice","Quot.sound"}'));
  ck("workflow_one_thread",workflow.includes('LEAN_NUM_THREADS: "1"')&&workflow.includes('KERNEL_REPLAY_JOBS: "1"'));
  ck("workflow_bounded_process",workflow.includes("ulimit -v 8388608")&&workflow.includes("ulimit -t 1200")&&workflow.includes("timeout --signal=TERM --kill-after=10s 1200"));
  ck("workflow_read_only_permissions",workflow.includes("contents: read")&&workflow.includes("actions: read")&&!workflow.includes("contents: write"));
  ck("workflow_exact_branch",workflow.includes("branches: [research/serotine95-ten-four-nine-fourteen-native-20261224]"));
  ck("only_three_fresh_module_stages",controller.includes("assert len(self.receipts)==9 and len(self.accepted)==3"));
  ck("source_original_peer_guard_preserved",currentRegions.find(x=>x.name==="review_bytes").body.includes('assert path.read_bytes()==raw'));
  ck("prior_evidence_ancestry_preserved",I.evidenceAncestry.behind_by===0&&I.evidenceAncestry.merge_base_commit.sha==="e75529fe446749731c3ac83bdc7cb91315e59272");
  const unchangedPaths=[
    "original_provider.py","research-serotine95-ten-four-nine-fourteen.yml.txt","PROJECT_CLOSURE.json","INTAKE.json","ORIGINAL_GIT_BINDINGS.json","FULL_TYPE_INVENTORY.json",
    ...scope.targets.flatMap(t=>[t.source_path.slice(I.prefix.length+1),t.audit_path.slice(I.prefix.length+1),t.original_source_review.local_file])];
  const changedPaths=I.repairComparison.files.map(x=>x.filename);
  for(const p of unchangedPaths)ck("repair_preserves_"+p,!changedPaths.includes(I.prefix+"/"+p));
  ck("repair_no_main_build_paths",changedPaths.every(p=>p.startsWith(I.prefix+"/")));
  const FD=JSON.parse(I.finalFiles["FINAL_BINDING_DELTA.json"].content);
  ck("final_binding_exact_core",FD.core_commit===I.core&&FD.required_reviewed_commit===I.core&&FD.documentary_only===true);
  ck("five_documents_seven_fields",FD.changed_documents===5&&FD.changed_fields===7&&FD.frames.length===5);
  let totalFields=0;
  for(const frame of FD.frames){
    const before=file(frame.path),after=I.finalFiles[frame.path];
    pin("final_before_"+frame.path,before,frame.before);pin("final_after_"+frame.path,after,frame.after);
    ck("final_exact_raw_frame_"+frame.path,before.content===frame.before.text&&after.content===frame.after.text);
    let forward=before.content;
    for(const c of frame.changes){
      ck("final_field_"+frame.path+"_"+c.path.join("."),c.path.length===1&&c.before===null&&c.after===I.core);
      const from='"'+c.path[0]+'": null',to='"'+c.path[0]+'": "'+I.core+'"';
      ck("final_field_unique_"+frame.path+"_"+c.path[0],forward.split(from).length-1===1);
      forward=forward.replace(from,to);totalFields++;
    }
    ck("final_raw_forward_"+frame.path,forward===after.content);
    let back=after.content;
    for(const c of frame.changes.slice().reverse())back=back.replace('"'+c.path[0]+'": "'+I.core+'"','"'+c.path[0]+'": null');
    ck("final_raw_inverse_"+frame.path,back===before.content);
  }
  ck("seven_actual_bound_fields",totalFields===7);
  const finalScope=JSON.parse(I.finalFiles["scope.json"].content),finalContract=JSON.parse(I.finalFiles["CONTROL_REVIEW_CONTRACT.json"].content);
  ck("final_scope_bound_inactive",finalScope.source_commit===I.core&&finalScope.status==="UNFROZEN"&&finalScope.activation_base===null&&finalScope.root_control_review===null&&finalScope.independent_control_review===null);
  ck("final_scope_targets_unchanged",eq(finalScope.targets,scope.targets));
  ck("final_contract_roles_unchanged",eq(finalContract.roles,contract.roles));
  ck("final_contract_actual_core",finalContract.reviewed_commit===I.core&&finalContract.source_snapshot===I.core);
  const finalAllowed=["scope.json","CONTROL_REVIEW_CONTRACT.json","INPUT_MANIFEST.json","PREPARATION_MANIFEST.json","READINESS.json","FINAL_BINDING_DELTA.json","SOURCE_READBACK_RECEIPT.json","PUBLICATION_READBACK.json"];
  ck("only_final_documentary_paths",I.finalComparison.behind_by===0&&I.finalComparison.files.length===8&&I.finalComparison.files.every(x=>finalAllowed.includes(x.filename.slice(I.prefix.length+1))&&x.filename.startsWith(I.prefix+"/")));
  return {
    schema:"p196-r95-ten-four-nine-fourteen-control-review-v1",status:"CONTROL_SOURCE_PASS_NATIVE_PENDING",
    reviewer:"root95",reviewed_commit:I.core,reviewed_source_snapshot:I.core,prepared_final:I.final,
    new_module_count:3,new_endpoint_count:5,old_module_count:1,new_native_stages:9,
    target_descriptor_sha256:"6eb37f4767bb325fdb15b0f58876e556dc544b42f6770c0b2eb5fb956a93add5",
    source_api_reviews_preserved:true,source_audit_changed:false,blockers:[],...contract.roles,
    checks,checks_passed:checks.length,checks_failed:0,complete_full_public_types:allTypes,
    resolved_findings:[{id:"stale_accepted_summary",original_core:"cfaf1d37b6f08d8595c91b40958fcd4e220d4a1f",actual_correction_core:I.core,before:"2 compilations /2 replays /6 stages",after:"3 compilations /3 replays /9 stages",qualification:"Single contiguous receipt-summary correction; commands, caps, parsers, workflow and proof sources unchanged."}],
    execution_limits:{cpu:1,address_space_bytes:8589934592,seconds:1200},
    original_proof_reexecutions:0,original_payload_requests:0,native_actions_by_reviewer:0,
    qualifier:"Fixed-cohort source/control review, not native theorem acceptance. Genuine source/API peers remain authoritative for mathematical review. Root authors NineFourteen; its independent peer is separately authenticated.",
    original196_status:"UNDECIDED"
  };
}

