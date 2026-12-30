function checkIncomingNativePackage(I,H,U) {
  const checks=[];
  function ck(name,condition,detail){checks.push({name,pass:!!condition,...(detail===undefined?{}:{detail})});if(!condition)throw new Error(name);}
  const compact=s=>s.replace(/\s+/g,"");
  try {
    for(const [name,r] of Object.entries(I.records)){
      const p=H.textPin(r.raw);ck("pin:"+name,p.git_blob===r.pin.git_blob&&p.sha256===r.pin.sha256&&p.bytes===r.pin.bytes);
    }
    const R=I.records,A=JSON.parse(R.archive.raw),C=JSON.parse(R.callers.raw),D=JSON.parse(R.findings.raw),N=JSON.parse(R.handoff.raw);
    const F=JSON.parse(R.foundation_authority.raw),T=JSON.parse(R.runtime_descriptor.raw),M=JSON.parse(R.source_author_metadata.raw);
    const s=R.source.raw,a=R.audit.raw;
    const imports=x=>[...x.matchAll(/^import\s+(.+)$/gm)].map(m=>m[1]);
    const names=[...s.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]);
    ck("source:exact_selected",R.source.pin.git_blob==="1536928b34a1da06eb275c0d854b9d8a664fe80a");
    ck("audit:exact_selected",R.audit.pin.git_blob==="16f360be0dbc7d1f6f8a2bf1a171b13b451d134e");
    ck("source:only_foundation_import",JSON.stringify(imports(s))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
    ck("audit:only_selected_import",JSON.stringify(imports(a))===JSON.stringify(["P196.Direct196Nongrowth.IncomingOneSevenSixteen"]));
    ck("source:exact_one_public",JSON.stringify(names)===JSON.stringify(["incoming_one_seven_sixteen_fourth_bound"]));
    ck("source:private_count",(s.match(/^private theorem /gm)||[]).length===8);
    ck("source:no_placeholders",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s));
    ck("source:no_print_reports",!/^#print axioms /m.test(s));
    const sig=U.signature(s,names[0]),fq="P196.Direct196Nongrowth.IncomingOneSevenSixteen."+names[0];
    ck("callers:full_five",sig.names.length===5&&JSON.stringify(sig.names)===JSON.stringify(["p","N","hp","hN","hPrefix"]));
    ck("callers:type_exact",C.public_endpoints.length===1&&C.public_endpoints[0].type===sig.source_type);
    ck("callers:header_exact",C.public_endpoints[0].header===sig.header);
    ck("callers:fqn_exact",C.public_endpoints[0].fqn===fq);
    const auditSig=U.signature(a.replace(/^example\b/m,"theorem imported_example"),"imported_example");
    ck("audit:entire_example_type",compact(auditSig.source_type)===compact(sig.source_type));
    ck("audit:full_applied_args",a.includes("exact @"+fq+"\n    p N hp hN hPrefix"));
    ck("audit:one_complete_query",JSON.stringify([...a.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]))===JSON.stringify([fq]));
    ck("archive:two_exact_files",A.files.length===2&&A.files[0].raw===s&&A.files[1].raw===a);
    for(let j=0;j<A.files.length;j++)ck("archive:hash:"+j,H.textPin(A.files[j].raw).git_blob===A.files[j].git_blob);
    ck("archive:proposed_source_path",A.files[0].path==="work/P196/Direct196Nongrowth/IncomingOneSevenSixteen.lean");
    ck("archive:actual_wrapper_excluded",A.actual_wrapper_included===false&&N.actual_wrapper.included===false);
    ck("handoff:one_module_five",N.scope.new_modules===1&&N.scope.public_endpoints===1&&N.scope.explicit_arguments===5&&JSON.stringify(N.scope.full_arguments)==="[5]");
    ck("handoff:three_proposed_stages",N.scope.maximum_proposed_stages===3&&JSON.stringify(N.scope.stages)===JSON.stringify(["source_compile","same_resulting_object_kernel_replay","complete_imported_audit"]));
    ck("handoff:existing_owner",N.preparer===388&&N.requested_by===370&&N.proposed_owner===365&&N.existing_reviewer===295);
    ck("handoff:pending_peer",N.independent.reviewer===387&&N.independent.status==="ASSIGNED_PENDING"&&N.independent.report===null&&N.independent.reproduction===null);
    for(const [key,value] of Object.entries(N.native_bindings))ck("inactive:null_"+key,value===null);
    ck("inactive:uninstalled_paths",N.module.path_status==="PROPOSED_ONLY_NOT_INSTALLED");
    ck("inactive:runtime_unbound",N.runtime_identity.current_selection===null&&N.runtime_identity.current_copy_receipt===null);
    ck("inactive:queue_reconciliation",N.existing_queue.status==="UNBOUND_REQUIRES_EXISTING_OWNER365_295_REGISTRY_RECONCILIATION");
    ck("context:only_foundation",N.context.length===1&&N.context[0].module==="P196.Foundations.LychrelDigitSums");
    ck("context:exact_source",N.context[0].source.git_blob===F.source.git_blob&&F.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
    ck("context:exact_accepted_object",JSON.stringify(N.context[0].accepted_object)===JSON.stringify(F.object)&&F.object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3");
    ck("context:copy_authority",N.context[0].copy_authority.git_blob===R.foundation_authority.pin.git_blob);
    ck("context:historical_runtime_identity",N.runtime_identity.lean_sha256===F.runtime.lean_sha256&&N.runtime_identity.checker_sha256===F.runtime.checker_sha256&&N.runtime_identity.manifest_sha256===F.runtime.manifest_sha256);
    ck("history:author_pair_exact",M.sources.generic.git_blob===R.source.pin.git_blob&&M.audits.generic.git_blob===R.audit.pin.git_blob);
    ck("history:author_receipt_reused",N.author.report.git_blob===M.author.report.git_blob&&N.author.checks===238&&N.author.findings===14&&N.author.replayed_here===false);
    ck("history:source_builds_and_failures",N.preserved_history.source_build_count===2&&N.preserved_history.checker_boundary_failure_count===2&&N.preserved_history.selected_author_pass_count===1);
    ck("history:no_proof_type_audit_edits",N.preserved_history.source_proof_type_audit_corrections===0&&D.source_changes===0);
    ck("history:whole_result_undecided",N.whole_P196==="UNDECIDED");
    const prefix=T.modules.find(x=>x.module==="P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction");
    ck("dependency:exact_historical_prefix_source",prefix.source_sha256===R.prefix_source.pin.sha256&&prefix.source_bytes===R.prefix_source.pin.bytes);
    ck("dependency:exact_historical_prefix_record",JSON.stringify(prefix)===JSON.stringify(D.historical_prefix_context.record));
    ck("dependency:historical_not_current",D.historical_prefix_context.current_copy_receipt===null&&D.historical_prefix_context.current_native_admission===null);
    for(const name of ["positive_step_one_seven_sixteen_fourth_bound","actual196_one_seven_sixteen_fourth_bound"]){
      const as=U.signature(R.actual_source.raw,name);ck("dependency:public_predicate_"+name,as.source_type.includes("DecimalPrefixObstruction.Prefix"));
    }
    ck("dependency:actual_pair_unchanged",N.actual_wrapper.source.git_blob===R.actual_source.pin.git_blob&&N.actual_wrapper.audit.git_blob===R.actual_audit.pin.git_blob);
    ck("dependency:recovered_incoming_still_imports_prefix",JSON.stringify(imports(R.recovered_incoming.raw))===JSON.stringify(["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
    ck("dependency:no_new_math_or_native",D.new_proofs===0&&D.native_execution===null&&D.activation===null);
    return {schema:"p196-incoming-native-packaging-report-v1",status:"PASS_INACTIVE_PACKAGING_ONLY",checks:checks.length,items:checks,scope:"Source identity, complete caller/audit packaging, exact historical dependency and null owner bindings only. No source proof, author suite, independent proof review, Lean, native or old dependency replay.",source:R.source.pin,audit:R.audit.pin};
  } catch(e) {
    return {schema:"p196-incoming-native-packaging-report-v1",status:"FAIL_PACKAGING_ONLY",checks:checks.length,items:checks,error:String(e),native:null};
  }
}
