
function checkEightControlReport(I,R,S,H){
const C=I.current_runtime,K=C.bound_contract,checks=[],same=(a,b)=>stable(a)===stable(b);
function stable(v){return Array.isArray(v)?"["+v.map(stable).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}":JSON.stringify(v);}
const check=(id,p)=>checks.push({id,pass:!!p});
check("report-schema",R.schema===K.required_report_schema);check("report-status",R.status===K.required_status);
check("current-reviewed-core",R.reviewed_commit===C.core_metadata.sha&&R.actual_source_tree===C.core_metadata.tree.sha&&R.actual_author_binding===C.binding.commit&&R.actual_author_final===C.author_final.metadata.sha);
for(const k of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])check("contract-value:"+k,R[k]===K[k]);
for(const [k,v]of Object.entries(K.required_literals))check("contract-literal:"+k,same(R[k],v));
for(const [k,v]of Object.entries(K.roles))check("contract-role:"+k,same(R[k],v));
check("positive-independent-result",S.status==="PASS"&&R.checks_passed===S.checks_passed&&R.checks_failed===0&&S.checks_failed===0);
check("reviewer-distinct-author",R.reviewer==="R134 / verification_access: independent EIGHT runtime integration review"&&R.source_participation.current_runtime_author==="Incoming");
check("no-native-claim",R.native_acceptance===false&&R.activation_performed===false&&R.native_executions===0&&Object.values(R.operations).every(x=>x===0));
check("native-count-exact",R.new_native_stages===3*R.new_module_count&&R.new_endpoint_count===8&&R.old_module_count===93);
check("212-complete-version-bindings",R.complete_text_version_bindings===212&&R.current_core_texts===155&&R.current_binding_text_versions===10&&R.current_author_receipts===1);
check("all24-role-pins",Object.keys(K.roles).length===24&&R.complete_current_roles===24);
check("current-finding-closed",R.current_qualified_print_revision.exact_byte_delta===53&&R.current_qualified_print_revision.mathematical_source_changes===0&&R.current_qualified_print_revision.audit_changes===0&&R.current_qualified_print_revision.observed_native_failure===false);
check("original-finding-historical",R.prior_failure_preserved.original_status==="FAILED_STATIC_PREFLIGHT_CHECK"&&R.prior_failure_preserved.initial_original_runtime.checks_failed===1&&R.prior_failure_preserved.historical_candidate==="2c70f5ea86ed28953f46d38aba8fc8cd14861585");
check("author-results-separate",R.author_reproductions.current_namespace.checks===103&&R.author_reproductions.current_binding.checks===204&&R.author_reproductions.original_runtime.checks===624&&R.author_reproductions.original_binding.checks===38);
check("actual-partial-outcome",same(R.preceding_native_outcome,K.actual_preceding_nine_result)&&R.preceding_native_outcome.partition.accepted.length===3&&R.preceding_native_outcome.partition.failed.length===1&&R.preceding_native_outcome.partition.unattempted.length===5);
const F=C.author_final,meta=F.metadata;
check("actual-final-metadata",meta.sha==="7bcca2c7c9d0120ae561e83c4748ed7c4c8dd28d"&&same(meta.parents.map(p=>p.sha),[C.binding.commit])&&meta.tree.sha===F.path.chain[0].tree.sha);
let root=meta.tree.sha;
for(const [i,x]of F.path.chain.entries()){check("actual-final-path:"+i,x.tree.sha===root&&x.tree.tree.some(e=>same(e,x.entry))&&x.entry.type==="tree"&&x.entry.mode==="040000");root=x.entry.sha;}
check("actual-final-prefix-tree",F.path.tree.sha===root&&F.path.tree.truncated===false);
const old=new Map(C.binding.path.tree.tree.filter(e=>e.type==="blob").map(e=>[e.path,e])),now=new Map(F.path.tree.tree.filter(e=>e.type==="blob").map(e=>[e.path,e]));
const added=[...now.keys()].filter(p=>!old.has(p));
check("receipt-only-final",same(added,["runtime_namespace_revision/PUBLICATION_READBACK.json"])&&[...old].every(([p,e])=>now.get(p)?.sha===e.sha));
const p=H(F.receipt.body),leaf=now.get(added[0]);
check("complete-final-receipt-pin",same(p,F.receipt.pin)&&leaf.sha===p.git_blob&&leaf.size===p.bytes&&p.bytes===260140);
check("report-parent-final",R.report_parent===meta.sha&&R.current_root_control===null&&R.activation_base===null);
return {schema:"p196-eight-independent-report-contract-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAILED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,source_or_runtime_mutations:0,native_processes:0,original_requests:0,ref_mutations:0};
}
