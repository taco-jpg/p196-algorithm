function compareSeededClosedRepair(i,pinText){
const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),q=JSON.parse(i.request),p=JSON.parse(i.preparation),inv=JSON.parse(i.inventory),statements=JSON.parse(i.statements),rootFailure=JSON.parse(i.root_failure),old=i.old_source,current=i.current_source,from="(hc : Closed M)",to="(hc : Agent104.DFASafety.FinitePrefixCertificate.Closed M)";
ck("source/request_pin",same(pinText(current),q.source));
ck("source/failed_source_pin",same(pinText(old),q.previous_source));
ck("source/preparation_pin",same(q.source,p.source)&&same(q.previous_source,p.failed_source));
ck("source/old_single_occurrence",old.split(from).length-1===1);
ck("source/new_single_occurrence",current.split(to).length-1===1);
ck("source/exact_forward",old.replace(from,to)===current);
ck("source/exact_inverse",current.replace(to,from)===old);
ck("source/only_line123",old.split("\n").length===current.split("\n").length&&old.split("\n").every((s,n)=>n===122||s===current.split("\n")[n]));
ck("source/line123_qualified",current.split("\n")[122]==="    "+to);
ck("source/imports_identical",same(old.split("\n").filter(x=>x.startsWith("import ")),current.split("\n").filter(x=>x.startsWith("import "))));
ck("source/definitions_identical",same(old.match(/^def [^\n]+/gm),current.match(/^def [^\n]+/gm)));
ck("source/theorem_names_identical",same(old.match(/^theorem [^\s]+/gm),current.match(/^theorem [^\s]+/gm)));
const suffix=" := by",theoremNames=["checked_constructor_labels","checked_seeded_edge_trace"];
for(let n=0;n<theoremNames.length;n++){
 const name=theoremNames[n],startOld=old.indexOf("theorem "+name+" "),startNew=current.indexOf("theorem "+name+" "),proofOld=old.indexOf(suffix,startOld),proofNew=current.indexOf(suffix,startNew);
 ck("statement/"+name,statements[n].name==="Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace."+name&&current.slice(startNew,proofNew).trim()===statements[n].statement);
 const stopOld=n+1<theoremNames.length?old.indexOf("theorem "+theoremNames[n+1]+" ",proofOld):old.length,stopNew=n+1<theoremNames.length?current.indexOf("theorem "+theoremNames[n+1]+" ",proofNew):current.length;
 ck("proof_suffix/"+name,old.slice(proofOld,stopOld)===current.slice(proofNew,stopNew));
}
ck("predicate/Core_exact_pin",pinText(i.core).git_blob===p.namespace_definition.source_git_blob&&pinText(i.core).sha256===p.namespace_definition.source_sha256&&pinText(i.core).bytes===p.namespace_definition.source_bytes);
ck("predicate/Core_namespace",i.core.includes("namespace Agent104.DFASafety.FinitePrefixCertificate\n"));
ck("predicate/Core_exact_definition",i.core.includes("def Closed {N : Nat} (M : DFA N) : Prop :=\n  ∀ L q, Admissible L q → M.accepts (foldPrefix L q) →\n    M.accepts (foldPrefix (nextWidth q L) (nextColumns q L))"));
ck("predicate/FiniteTrace_opens_exact_namespace",i.finite_trace.includes("namespace Agent104.DFASafety.NativeCNF.NativeFiniteTraceLabelAgreement\n")&&i.finite_trace.includes("open FinitePrefixCertificate PrefixAcceptanceContinuation EdgeAcceptanceContinuation\n"));
ck("predicate/FiniteTrace_Closed_M_argument",i.finite_trace.includes("theorem checked_labeled_cache_trace {N : Nat} (M : DFA N)\n    (hc : Closed M)"));
ck("predicate/existing_exact_call_same_M",current.includes("  exact checked_labeled_cache_trace M hc rc x pool label\n")&&old.includes("  exact checked_labeled_cache_trace M hc rc x pool label\n"));
ck("predicate/no_new_binder",old.replace(from,to)===current&&current.includes("(M : DFA N)\n    "+to));
ck("semantics/original_seed_acceptance_preserved",current.includes("(hseed : M.accepts (⟨[7], some 18⟩ : Word))")&&old.includes("(hseed : M.accepts (⟨[7], some 18⟩ : Word))"));
ck("semantics/original_constructor_same_assignment",current.includes("  have hconstructor := Seed196Constructor.constructor196_same_assignment\n    M rc x hseed (constructorPool pool) label\n")&&current.endsWith("    hconstructor\n\nend Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace\n"));
ck("semantics/no_custom_axioms_sorry_or_execution",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe)\b/m.test(current));
ck("imports/40_41_exact",inv.modules.length===40&&inv.accepted_dependency_modules===40&&inv.prospective_total_module_closure===41&&p.accepted_imports===40&&p.total_closure===41);
const coreRow=inv.modules.find(x=>x.module==="P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"),traceRow=inv.modules.find(x=>x.module==="P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeFiniteTraceLabelAgreement");
ck("imports/Core_is_exact_accepted_dependency",coreRow.source_sha256===pinText(i.core).sha256&&coreRow.source_git_blob===pinText(i.core).git_blob);
ck("imports/FiniteTrace_is_exact_accepted_dependency",traceRow.source_sha256===pinText(i.finite_trace).sha256&&traceRow.source_git_blob===pinText(i.finite_trace).git_blob);
ck("history/failure_actual_tuple",same(rootFailure.actual,i.actual)&&same(p.failed_candidate,i.actual)&&same(q.failure.actual,i.actual));
ck("history/failed_source_receipt_bound",rootFailure.compiler_status==="COMPILER_ERROR"&&rootFailure.returncode===1&&rootFailure.diagnostic.line===123&&rootFailure.diagnostic.column===10&&same(rootFailure.source,pinText(old)));
ck("history/independent_failure_bound",i.independent_failure.status==="PASS_NATIVE_SEEDED_EDGE_TRACE_ORIGINAL_FAILURE_EVIDENCE"&&i.independent_failure.current_independent_checks===244&&i.independent_failure.all_checks_pass===true);
ck("history/root_failure_metadata_exact",same(q.failure,rootFailure)&&p.failed_evidence==="22068a3fd8668284cbe5a7e37f15dba9c3e0a35d");
ck("uncompiled/current_source_only",q.source_only===true&&q.execution_authorized===false&&p.source_compiler_calls===0&&p.actual_object===null&&p.full_kernel_acceptance===false);
ck("request/required_status",q.required_status==="PASS_NATIVE_SEEDED_EDGE_TRACE_CLOSED_NAMESPACE_REPAIR1_SOURCE_API");
ck("request/exact_required_fields",q.required_fields.source_sha256===pinText(current).sha256&&q.required_fields.source_bytes===7569&&q.required_fields.exact_source_edits===1&&q.required_fields.qualified_Closed_predicate==="Agent104.DFASafety.FinitePrefixCertificate.Closed"&&q.required_fields.endpoint_count===2&&same(q.required_fields.endpoints,p.endpoints));
return {schema:"p196-seeded-closed-namespace-repair-independent-comparisons-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,source_compiler_calls:0,old_source_proof_reviews_replayed:0,original_calls:0,decoder_calls:0,ref_mutations:0};
}
return compareSeededClosedRepair;
