function verifySevenAncestorFinalMetadata(I,U,D) {
  const checks=[];
  const check=(id,ok,detail)=>checks.push({id,status:ok?"PASS":"FAIL",...(detail===undefined?{}:{detail})});
  const canonical=v=>JSON.stringify(v);
  const eq=(a,b)=>canonical(a)===canonical(b);
  const hash=t=>{const b=U.utf8encode(t),g=D.gitCreate(b.length);D.update(g,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:D.finish(g)};};
  const pinMatches=(t,p)=>{const h=hash(t);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob;};
  const treeMap=new Map(I.tree.tree.map(e=>[e.path,e]));
  const treeMatches=(name,p)=>{const e=treeMap.get(name);return !!e&&e.type==="blob"&&e.mode==="100644"&&e.size===p.bytes&&e.sha===p.git_blob;};
  const source=I.sourceSnapshot, prefix=I.prefix+"/";
  const delta=I.delta, manifest=I.manifest,contract=I.contract,receipt=I.receipt;
  check("final_tree_complete",I.tree.sha==="19bb92bfe3789d719f3dd1127b8e0570c0880850"&&I.tree.truncated===false&&I.tree.tree.length===219);
  check("final_tree_unique_paths",treeMap.size===I.tree.tree.length);
  check("final_source_snapshot_identity",source==="b3eba4ef3a3939357b7df414a48cbca5b8cd2c6c"&&delta.source_snapshot===source&&manifest.source_snapshot===source&&receipt.source_commit===source);
  check("final_delta_baseline_tree",delta.baseline_tree==="cfc4c729bdaf5af7280ae68f55bd2b4f9aedf2ba"&&receipt.source_tree===delta.baseline_tree);
  check("final_delta_exact_five_changed_files",eq(Object.keys(delta.changed_files).sort(),["scope.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json","CHECKPOINT.md","SEVEN_ANCESTOR_PREPARATION_MANIFEST.json"].sort()));
  const reconstructions=[];
  for(const [name,d] of Object.entries(delta.changed_files)){
    let v=I.core[name],before=v,ok=d.patches.length===d.patch_count;
    check("document_baseline_identity:"+name,pinMatches(before,d.baseline));
    for(let i=0;i<d.patches.length;i++){const p=d.patches[i];ok=ok&&p.sequence===i+1&&U.utf8encode(v.slice(0,p.offset_utf16)).length===p.offset_utf8&&v.slice(p.offset_utf16,p.offset_utf16+p.before.length)===p.before;v=v.slice(0,p.offset_utf16)+p.after+v.slice(p.offset_utf16+p.before.length);}
    check("document_forward:"+name,ok&&v===I.final[name]&&pinMatches(v,d.result));
    for(const p of [...d.patches].reverse()){ok=ok&&v.slice(p.offset_utf16,p.offset_utf16+p.after.length)===p.after;v=v.slice(0,p.offset_utf16)+p.before+v.slice(p.offset_utf16+p.after.length);}
    check("document_inverse:"+name,ok&&v===before);
    check("document_actual_tree:"+name,treeMatches(name,d.result));
    reconstructions.push({path:name,patches:d.patch_count,forward_exact:ok&&I.final[name]!==undefined,inverse_exact:ok&&v===before});
  }
  for(const [name,t] of Object.entries(I.final)){
    const h=hash(t);
    check("fresh_final_readback_git:"+name,h.git_blob===I.finalApiPins[name]);
    check("fresh_final_readback_tree:"+name,treeMatches(name,h));
  }
  const expectedFinalPaths=[...Object.keys(delta.changed_files),"SEVEN_ANCESTOR_FINAL_BINDING_DELTA.json","SEVEN_ANCESTOR_READBACK_RECEIPT.json"].map(n=>prefix+n).sort();
  check("actual_final_child_compare",I.finalCompare.base===source&&I.finalCompare.head===I.finalCommit&&I.finalCompare.ahead_by===1&&I.finalCompare.behind_by===0&&I.finalCompare.too_large!==true);
  check("actual_final_child_exact_seven_paths",eq(I.finalCompare.files.map(x=>x.filename).sort(),expectedFinalPaths));
  check("actual_final_child_statuses",I.finalCompare.files.every(x=>x.status===(Object.hasOwn(delta.changed_files,x.filename.slice(prefix.length))?"modified":"added")));
  check("actual_final_compare_no_executable_changes",I.finalCompare.files.every(x=>!x.filename.endsWith(".py")&&!x.filename.endsWith(".yml.txt")&&!x.filename.includes("/sources/")&&!x.filename.includes("/reviews/")));
  const expectedAllPaths=[...new Set([...I.coreCompare.files.map(x=>x.filename),prefix+"SEVEN_ANCESTOR_FINAL_BINDING_DELTA.json",prefix+"SEVEN_ANCESTOR_READBACK_RECEIPT.json"])].sort();
  check("actual_baseline_to_final_compare",I.baselineCompare.base===I.baselineCommit&&I.baselineCompare.head===I.finalCommit&&I.baselineCompare.ahead_by===2&&I.baselineCompare.behind_by===0&&I.baselineCompare.too_large!==true);
  check("actual_baseline_to_final_exact_nineteen_paths",I.baselineCompare.files.length===19&&eq(I.baselineCompare.files.map(x=>x.filename).sort(),expectedAllPaths));
  check("all_mutations_within_single_gate_prefix",I.baselineCompare.files.every(x=>x.filename.startsWith(prefix)));
  check("no_active_workflow_or_other_cohort_mutation",I.baselineCompare.files.every(x=>!x.filename.startsWith(".github/")&&!x.filename.includes("head312-fourth-incoming4-gate")));
  const oldScope=JSON.parse(I.core["scope.json"]),scope=JSON.parse(I.final["scope.json"]);
  const scopeCopy=JSON.parse(JSON.stringify(scope));scopeCopy.source_commit=oldScope.source_commit;
  check("scope_exact_single_freeze_field_update",oldScope.source_commit===null&&scope.source_commit===source&&eq(scopeCopy,oldScope));
  check("scope_still_inactive",scope.status==="UNFROZEN"&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
  check("scope_exact_current_counts",scope.new_module_count===1&&scope.new_endpoint_count===4&&scope.new_native_stages===3&&scope.old_module_count===7&&scope.targets.length===1&&scope.targets[0].endpoints.length===4);
  check("scope_no_old_or_proof_actions",scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.new_trace_files===0&&scope.new_ledger_entries===0&&scope.canonical_verifier_invoked===false);
  const oldContract=JSON.parse(I.core["CONTROL_REVIEW_CONTRACT.json"]),contractCopy=JSON.parse(JSON.stringify(contract));contractCopy.reviewed_commit=null;contractCopy.source_snapshot_commit=null;
  check("contract_exact_snapshot_binding_only",oldContract.reviewed_commit===null&&oldContract.source_snapshot_commit===null&&contract.reviewed_commit===source&&contract.source_snapshot_commit===source&&eq(contractCopy,oldContract));
  check("contract_existing_schema_status",contract.required_review_schema==="p196-r95-head312-fourth-incoming-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
  check("contract_exact_count_digest",contract.new_module_count===1&&contract.new_endpoint_count===4&&contract.new_native_stages===3&&contract.old_module_count===7&&contract.target_descriptor_sha256===I.coreResult.target_descriptor_sha256);
  check("contract_genuine_pending_reviews",contract.actual_review_received===false&&contract.required_root_review===null&&contract.required_independent_review===null);
  check("contract_source_preservation_flags",contract.source_api_reviews_preserved===true&&contract.source_audit_changed===false&&eq(contract.blockers,[])&&contract.generic_review_schema_changed===false);
  check("contract_five_actual_roles",eq(Object.keys(contract.required_roles).sort(),["controller","adapter","workflow","project_closure","original_import_bindings"].sort()));
  for(const [role,p]of Object.entries(contract.required_roles)){
    const name=p.path.slice(prefix.length);
    const t=I.core[name]??I.baseline[name];
    check("role_fresh_complete_text_identity:"+role,p.path===prefix+name&&typeof t==="string"&&pinMatches(t,p));
    check("role_final_tree_identity:"+role,treeMatches(name,p));
    check("role_manifest_agreement:"+role,eq(manifest.roles[role],p));
    check("role_unchanged_in_final_commit:"+role,!I.finalCompare.files.some(x=>x.filename===p.path));
  }
  check("manifest_counts_and_digest",eq(manifest.counts,{new_module_count:1,new_endpoint_count:4,new_native_stages:3,old_module_count:7})&&manifest.target_descriptor_sha256===contract.target_descriptor_sha256);
  check("manifest_unchanged_targets",eq(manifest.targets,scope.targets));
  check("manifest_pending_approvals",manifest.root_control_review===null&&manifest.independent_control_review===null&&manifest.native_calls===0&&manifest.old_validator_invocations===0&&manifest.original_artifact_requests===0&&manifest.original_log_requests===0);
  check("manifest_exact_original_grafts",manifest.original_graft_count===59&&eq(manifest.original_grafts,I.originalGrafts)&&manifest.all_original_grafts_retained===true);
  for(const g of I.originalGrafts){
    check("original_graft_final_metadata:"+g.path,treeMatches(g.path,g));
    check("original_graft_absent_from_all_diffs:"+g.path,!I.baselineCompare.files.some(f=>f.filename===prefix+g.path));
  }
  check("manifest_original_metadata_count",manifest.original_graft_metadata_verified===59&&manifest.full_source_readbacks===17);
  check("manifest_exact_source_diff",eq(manifest.exact_core_changed_paths,I.coreCompare.files.map(f=>f.filename).sort()));
  for(const [name,p] of Object.entries(manifest.files)){
    const t=I.final[name]??I.core[name]??I.baseline[name];
    check("manifest_fresh_text_identity:"+name,typeof t==="string"&&pinMatches(t,p));
    check("manifest_actual_tree_identity:"+name,treeMatches(name,p));
  }
  const executableBlock=I.core["prepare_head749_filter_arithmetic_gate.py"].match(/EXECUTABLE_INPUT_FILES=\(([\s\S]*?)\)\n/)[1];
  const executableFiles=[...executableBlock.matchAll(/"([^"]+)"/g)].map(m=>m[1]);
  check("sixteen_pinned_executable_inputs",executableFiles.length===16&&new Set(executableFiles).size===16);
  for(const name of executableFiles){
    const t=I.core[name]??I.baseline[name],g=I.originalGrafts.find(x=>x.path===name);
    const p=typeof t==="string"?hash(t):g;
    check("executable_input_final_identity:"+name,!!p&&treeMatches(name,p)&&!I.finalCompare.files.some(f=>f.filename===prefix+name));
  }
  check("source_audit_review_final_tree_preserved",["sources/SevenAncestorSeventeenResidueZeroWitness.lean.txt","sources/SevenAncestorImportedAudit.lean.txt","reviews/SevenAncestor.COMBINED_REVIEW.json"].every(n=>treeMatches(n,hash(I.core[n]))));
  check("receipt_exact_source_count",receipt.source_readbacks.length===17&&receipt.checks_passed===97&&receipt.checks_failed===0);
  for(const r of receipt.source_readbacks){
    const name=r.path.slice(prefix.length);check("author_source_receipt_crosscheck:"+name,r.path===prefix+name&&r.full_text_equal===true&&typeof I.core[name]==="string"&&pinMatches(I.core[name],r));
  }
  check("receipt_exact_original_graft_observations",receipt.original_graft_metadata.length===59&&receipt.original_graft_metadata.every(x=>{const g=I.originalGrafts.find(y=>y.path===x.path);return !!g&&x.bytes===g.bytes&&x.git_blob===g.git_blob&&x.verified===true;}));
  check("receipt_qualifies_source_snapshot_only",receipt.source_commit===source&&receipt.qualification.includes("source snapshot")&&receipt.binary_body_reads===0&&receipt.native_calls===0&&receipt.original_validator_invocations===0);
  check("delta_receipt_identity",pinMatches(I.final["SEVEN_ANCESTOR_READBACK_RECEIPT.json"],delta.added_files["SEVEN_ANCESTOR_READBACK_RECEIPT.json"]));
  check("delta_controller_and_workflow_unchanged",pinMatches(I.core["prepare_head749_filter_arithmetic_gate.py"],delta.controller_unchanged)&&pinMatches(I.core["research-serotine95-head749-filter-arithmetic.yml.txt"],delta.workflow_unchanged)&&delta.source_audit_and_review_unchanged===true&&delta.all_original_grafts_unchanged===true&&delta.native_calls===0);
  const failures=checks.filter(x=>x.status==="FAIL");
  return{schema:"p196-seven-ancestor-control-final-metadata-checks-v1",status:failures.length?"FAIL":"PASS",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,blockers:failures,reconstructions,reviewed_commit:source,final_packet:I.finalCommit,actual_packet_subtree:I.tree.sha,final_tree_entries:I.tree.tree.length,original_graft_metadata_count:I.originalGrafts.length,exact_final_documentary_paths:expectedFinalPaths,exact_total_changed_paths:expectedAllPaths,native_calls:0,python_execution:false,original_binary_body_reads:0,original_log_requests:0,original_validator_invocations:0,core_checks_repeated:false};
}
