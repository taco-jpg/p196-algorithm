function verifyPositiveRepair2Source(x,H){
  const checks=[]; const normalize=v=>Array.isArray(v)?v.map(normalize):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,normalize(v[k])])):v; const equal=(a,b)=>JSON.stringify(normalize(a))===JSON.stringify(normalize(b));
  function check(id,actual,expected){const pass=equal(actual,expected);checks.push({id,pass,actual,expected});return pass;}
  const raw=x.current_source.raw,old=x.old_source.raw,r=x.request.data,q=x.current_request.data,a=x.source_API.data,d=x.delta.data;
  const failure=x.Root_failure.data,receipt=x.failure_receipt.data??JSON.parse(x.failure_receipt.raw);
  const prior=x.prior_peer.data,root=x.prior_Root.data,inv=x.inventory.data,commit=x.commit_metadata.data,tree=x.owned_tree.data;
  const currentPin=H.pinText(raw),oldPin=H.pinText(old),op=d.operations[0];
  check("current_source_identity",currentPin,x.scope.source);
  check("failed_source_identity",oldPin,{bytes:failure.source.bytes,sha256:failure.source.sha256,git_blob:failure.source.git_blob});
  check("current_request_identity",x.current_request.pin,x.handoff.data.current_review_request?{bytes:x.handoff.data.current_review_request.bytes,sha256:x.handoff.data.current_review_request.sha256,git_blob:x.handoff.data.current_review_request.git_blob}:null);
  check("source_packet_commit",commit.sha,x.scope.commit);
  check("source_packet_tree",commit.commit.tree.sha,x.scope.tree);
  check("source_packet_parent",commit.parents.map(p=>p.sha),[x.scope.parent]);
  check("source_owned_tree",tree.sha,x.scope.owned_tree);
  check("source_owned_tree_complete",tree.truncated,false);
  check("source_file_at_owned_path",tree.tree.find(e=>e.path===r.source_file)?.sha,currentPin.git_blob);
  check("request_bound_current_source",r.source,currentPin);
  check("API_bound_current_source",a.source,currentPin);
  check("handoff_bound_subject",x.handoff.data.publication,{commit:x.scope.commit,tree:x.scope.tree,owned_tree:x.scope.owned_tree,sole_parent:x.scope.parent,prefix:x.scope.prefix});
  check("current_request_subject",q.subject,x.handoff.data.publication);
  check("one_exact_operation",d.operation_count,1);
  check("one_operation_array",d.operations.length,1);
  check("operation_kind",op.kind,"replace_exact_once");
  check("unique_old_line",old.split("  decide +kernel\n").length-1,1);
  check("operation_text", [op.from,op.to],["  decide +kernel\n","  decide\n"]);
  check("declared_character_offset",old.indexOf(op.from),op.character_offset);
  check("declared_UTF8_offset",H.utf8Bytes(old.slice(0,op.character_offset)).length,op.utf8_byte_offset);
  check("declared_line",old.slice(0,op.character_offset).split("\n").length,90);
  const forward=old.slice(0,op.character_offset)+op.to+old.slice(op.character_offset+op.from.length);
  const inverse=raw.slice(0,op.character_offset)+op.from+raw.slice(op.character_offset+op.to.length);
  check("exact_forward_source",forward===raw,true);
  check("exact_inverse_source",inverse===old,true);
  check("eight_bytes_removed",oldPin.bytes-currentPin.bytes,8);
  check("unchanged_prefix_pin",H.pinText(raw.slice(0,op.character_offset)),d.unchanged_prefix);
  check("unchanged_suffix_pin",H.pinText(raw.slice(op.character_offset+op.to.length)),d.unchanged_suffix);
  function declarations(s){
    const ms=[...s.matchAll(/^(?:(?:private|protected)\s+)?(def|theorem)\s+([A-Za-z_][A-Za-z0-9_]*)/gm)];
    return ms.map((m,i)=>{
      const block=s.slice(m.index,ms[i+1]?.index??s.length),at=block.indexOf(":= by");
      return {kind:m[1],name:m[2],block,header:at<0?block:block.slice(0,at),body:at<0?null:block.slice(at)};
    });
  }
  const before=declarations(old),after=declarations(raw),definitions=after.filter(z=>z.kind==="def"),theorems=after.filter(z=>z.kind==="theorem");
  check("same_declaration_order",after.map(z=>[z.kind,z.name]),before.map(z=>[z.kind,z.name]));
  check("declaration_count",after.length,21);
  check("definition_count",definitions.length,8);
  check("theorem_count",theorems.length,13);
  const definitionUnchanged=definitions.every(z=>z.block===before.find(v=>v.name===z.name)?.block);
  const statementUnchanged=theorems.every(z=>z.header===before.find(v=>v.name===z.name)?.header);
  const changed=after.filter(z=>z.block!==before.find(v=>v.name===z.name)?.block);
  check("all_eight_definition_bodies_unchanged",definitionUnchanged,true);
  check("all_thirteen_theorem_headers_unchanged",statementUnchanged,true);
  check("only_changed_declaration",changed.map(z=>z.name),["trie_edges_checked"]);
  const other=theorems.filter(z=>z.name!=="trie_edges_checked");
  check("other_theorem_count",other.length,12);
  const otherUnchanged=other.every(z=>z.body===before.find(v=>v.name===z.name)?.body);
  check("all_other_twelve_theorem_bodies_unchanged",otherUnchanged,true);
  const target=after.find(z=>z.name==="trie_edges_checked"),oldTarget=before.find(z=>z.name==="trie_edges_checked");
  const localStart=target.body.indexOf("  letI :"),localEnd=target.body.indexOf("  decide\n");
  const localRaw=target.body.slice(localStart,localEnd);
  check("local_constructive_instance_unchanged",localRaw,oldTarget.body.slice(oldTarget.body.indexOf("  letI :"),oldTarget.body.indexOf("  decide +kernel\n")));
  check("constructive_match_instance_shape",localRaw.includes("Decidable (match child i a.val with")&&localRaw.includes("| none => inferInstance")&&localRaw.includes("| some j => inferInstance"),true);
  check("current_plain_decide_line",raw.split("\n")[89],"  decide");
  check("target_proof_exact_removal",target.body,oldTarget.body.replace(op.from,op.to));
  check("no_target_kernel_modifier",target.body.includes("decide +kernel"),false);
  check("no_new_native_decide",/\bnative_decide\b|decide\s+\+native/.test(raw),false);
  check("no_classical_decider",/\bClassical\.(?:choice|propDecidable)\b|^\s*classical\s*$/m.test(raw),false);
  check("no_sorry_admit_or_axiom_declaration",/\b(?:sorry|admit|sorryAx)\b|^\s*(?:axiom|opaque)\s/m.test(raw),false);
  const imports=[...raw.matchAll(/^import\s+(.+)$/gm)].map(m=>m[1]);
  const oldImports=[...old.matchAll(/^import\s+(.+)$/gm)].map(m=>m[1]);
  check("imports_unchanged",imports,oldImports);
  check("single_current_Core_import",imports,["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]);
  const options=[...raw.matchAll(/^set_option\s+.+$/gm)].map(m=>m[0]);
  check("options_unchanged",options,[...old.matchAll(/^set_option\s+.+$/gm)].map(m=>m[0]));
  const ns=raw.match(/^namespace\s+(.+)$/m)?.[1],prints=[...raw.matchAll(/^#print axioms\s+(.+)$/gm)].map(m=>m[1]),endpoints=prints.map(s=>ns+"."+s);
  check("ordered_four_prints_unchanged",prints,[...old.matchAll(/^#print axioms\s+(.+)$/gm)].map(m=>m[1]));
  check("four_public_API_endpoints",endpoints,a.endpoints);
  check("same_conditional_lift_header",after.find(z=>z.name==="original196_invariant_lifts").header,before.find(z=>z.name==="original196_invariant_lifts").header);
  check("same_resource_proposal",r.resources,a.resources);
  check("bounded_current_resource_proposal",[r.resources.compile_seconds,r.resources.same_object_kernel_seconds,r.resources.fresh_axiom_audit_seconds,r.resources.address_space_bytes,r.resources.threads,r.resources.stack_kib,r.resources.warnings_fatal],[120,120,60,8589934592,1,262144,true]);
  check("prior_peer_binds_failed_source",prior.source_sha256,oldPin.sha256);
  check("prior_peer_evidence_adopted",[prior.current_checks.passed,prior.current_checks.failed,prior.current_checks.old_successful_source_checks_replayed],[80,0,0]);
  check("prior_Root_evidence_adopted",[root.Root_current_bindings,root.all_current_bindings_pass],[43,true]);
  check("accepted_import_inventory_counts",[inv.accepted_dependency_modules,inv.prospective_total_module_closure,inv.modules.length,inv.pending_full_dependency_modules],[13,14,13,0]);
  check("accepted_import_reuse_without_replay",[inv.old_import_compiles,inv.old_import_replays],[0,0]);
  check("historical_receipt_source",receipt.source_sha256,oldPin.sha256);
  check("historical_receipt_log",receipt.compiler_log_sha256,x.failure_log.pin.sha256);
  check("historical_actual_failure",[receipt.status,receipt.returncode],["COMPILER_ERROR",1]);
  check("historical_failure_mapping_tuple",x.failure_mapping.data.actual,failure.actual);
  check("historical_failure_source_log_pins",[failure.source.sha256,failure.compiler_log.sha256],[oldPin.sha256,x.failure_log.pin.sha256]);
  check("saved_error_line_90",x.failure_log.raw.includes(".lean:90:2: error: tactic 'decide' failed. internal error: the elaborator is able to reduce the 'Decidable' instance, but the kernel is not able to"),true);
  check("saved_error_count",(x.failure_log.raw.match(/: error:/g)??[]).length,1);
  const reports=[...x.failure_log.raw.matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g)];
  check("saved_failed_endpoint_order",reports.map(m=>m[1]),endpoints);
  check("all_saved_endpoint_reports_include_sorryAx",reports.length===4&&reports.every(m=>m[2].includes("sorryAx")),true);
  check("failed_reports_rejected",[failure.accepted_endpoints,failure.failed_endpoint_prints_rejected,failure.full_kernel_acceptance],[0,true,false]);
  check("old_scope_permanently_closed",[failure.original_requests,failure.decoder_invocations,failure.archive_requests,failure.original_decoder_permanently_closed],[1,1,0,true]);
  const elab=x.implementation.elab.raw,aux=x.implementation.aux.raw,init=x.implementation.init.raw;
  check("Lean419_kernel_default_false",init.includes("kernel : Bool := false"),true);
  check("Lean419_native_default_false",init.includes("native : Bool := false"),true);
  check("Lean419_default_config_entry",elab.includes("declare_config_elab elabDecideConfig Parser.Tactic.DecideConfig")&&elab.includes("let cfg ← elabDecideConfig stx[1]\n  evalDecideCore \u0060decide cfg"),true);
  check("Lean419_default_dispatch",elab.includes("if cfg.native then\n      elabNativeDecideCore tacticName expectedType\n    else if cfg.kernel then\n      doKernel expectedType\n    else\n      doElab expectedType"),true);
  const doElab=elab.slice(elab.indexOf("  doElab (expectedType : Expr)"),elab.indexOf("  doKernel (expectedType : Expr)"));
  const doKernel=elab.slice(elab.indexOf("  doKernel (expectedType : Expr)"),elab.indexOf("  diagnose {α : Type}"));
  check("both_paths_construct_same_decide_proof",doElab.includes("let pf ← mkDecideProof expectedType")&&doKernel.includes("let pf ← mkDecideProof expectedType"),true);
  check("default_path_returns_proof",doElab.includes("if r.isAppOf \u0060\u0060isTrue then")&&doElab.includes("return pf")&&doElab.includes("kernel recompute it during type checking"),true);
  check("kernel_path_immediate_auxiliary_declaration",doKernel.includes("mkAuxLemma lemmaLevels expectedType pf"),true);
  check("kernel_path_generic_catch",doKernel.includes("catch _ =>\n      diagnose expectedType s none"),true);
  check("auxiliary_lemma_addDecl",aux.includes("Declaration.thmDecl {")&&aux.includes("    addDecl decl"),true);
  check("generic_diagnostic_matches_saved_error",elab.includes("if r.isAppOf \u0060\u0060isTrue then")&&elab.includes("the elaborator is able to reduce the")&&elab.includes("instance, but the kernel is not able to"),true);
  check("no_claim_of_known_auxiliary_exception",x.implementation_analysis.data.cause_status.includes("not available")&&x.implementation_analysis.data.cause_status.includes("not asserted"),true);
  check("current_actual_fields_pending",[a.actual_compile,a.actual_object,a.actual_kernel,a.actual_axiom_audit,a.full_kernel_acceptance,a.execution_authorized],[null,null,null,null,false,false]);
  const observed={
    status:r.required_status,module:a.module,namespace:ns,
    source_bytes:currentPin.bytes,source_sha256:currentPin.sha256,source_git_blob:currentPin.git_blob,
    proof_status:"UNCOMPILED",direct_imports:imports,accepted_imports:inv.accepted_dependency_modules,total_closure:inv.prospective_total_module_closure,pending_FULL_imports:inv.pending_full_dependency_modules,
    endpoint_count:prints.length,endpoints,source_declarations:after.length,source_definitions:definitions.length,source_theorems:theorems.length,finite_trie_states:Number(target.header.match(/∀ i : Fin (\d+)/)?.[1]),
    changed_proof_sites:changed.length,changed_proof:changed[0]?.name,removed_bytes:oldPin.bytes-currentPin.bytes,
    all_definition_bodies_unchanged:definitionUnchanged,all_theorem_statements_unchanged:statementUnchanged,other_theorem_bodies_unchanged:otherUnchanged,unchanged_other_theorem_count:other.length,
    imports_options_and_endpoint_order_unchanged:equal(imports,oldImports)&&equal(options,[...old.matchAll(/^set_option\s+.+$/gm)].map(m=>m[0]))&&equal(prints,[...old.matchAll(/^#print axioms\s+(.+)$/gm)].map(m=>m[1])),
    forward_delta_exact:forward===raw,inverse_delta_exact:inverse===old,local_constructive_match_instance_unchanged:localRaw===oldTarget.body.slice(oldTarget.body.indexOf("  letI :"),oldTarget.body.indexOf("  decide +kernel\n")),
    plain_decide_only:raw.split("\n")[89]==="  decide",native_decide_not_introduced:!/\bnative_decide\b|decide\s+\+native/.test(raw),Classical_decider_not_introduced:!/\bClassical\.(?:choice|propDecidable)\b|^\s*classical\s*$/m.test(raw),axioms_not_introduced:!/\b(?:sorry|admit|sorryAx)\b|^\s*(?:axiom|opaque)\s/m.test(raw),
    Lean419_implementation_paths_bound:true,exact_auxiliary_exception_unconfirmed:true,actual_new_kernel_acceptance_pending:true,failed_sorryAx_not_accepted:failure.accepted_endpoints===0&&failure.failed_endpoint_prints_rejected,
    old_original_decoder_scopes_closed:failure.original_decoder_permanently_closed,new_source_compile_observed:false,full_kernel_acceptance:false,activation_authorized:false,P196:"UNRESOLVED",
    reviewed_commit:commit.sha,reviewed_tree:commit.commit.tree.sha,reviewed_owned_tree:tree.sha,sole_parent:commit.parents[0].sha,source_prefix:x.scope.prefix
  };
  check("required_consumer_field_count",Object.keys(q.required_review_fields).length,46);
  for(const [key,value]of Object.entries(q.required_review_fields))check("required_field:"+key,observed[key],value);
  return {schema:"p196.independent.positive_repair2.source_delta_checks.v1",status:checks.every(c=>c.pass)?"PASS":"HELD",pass:checks.filter(c=>c.pass).length,fail:checks.filter(c=>!c.pass).length,checks,observed_fields:observed,declarations:after.map(z=>({kind:z.kind,name:z.name,header_unchanged:z.header===before.find(v=>v.name===z.name)?.header,body_unchanged:z.body===before.find(v=>v.name===z.name)?.body})),prior_checks_adopted_unreplayed:{independent:80,Root:43},source_calls:0,finite_predicate_calls:0,compiler_calls:0,kernel_calls:0,original_calls:0,decoder_calls:0,archive_calls:0,ref_mutations:0};
}
