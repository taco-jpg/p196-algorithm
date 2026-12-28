"use strict";
function canon(x){if(Array.isArray(x))return x.map(canon);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]));return x;}
function eq(a,b){return JSON.stringify(canon(a))===JSON.stringify(canon(b));}
function run(R,I,H,M){
 const out=[];const check=(name,pass)=>out.push({name,pass:!!pass});
 const K=JSON.parse(I.bound["CONTROL_REVIEW_CONTRACT.json"].content);
 check("exact current report schema",R.schema===K.required_report_schema);
 check("exact current pending-native status",R.status===K.required_status);
 check("actual executable identity",R.reviewed_commit===I.core&&K.reviewed_commit===I.core&&I.metadata.coreCommit.sha===I.core);
 check("actual executable tree",R.source_tree===I.metadata.coreCommit.tree.sha);
 check("actual documentary binding",R.binding_commit===I.binding&&I.metadata.bindingCommit.sha===I.binding);
 check("actual author-final ancestry",R.author_final===I.authorFinal&&I.metadata.authorCommit.sha===I.authorFinal);
 for(const f of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])check("contract literal "+f,eq(R[f],K[f]));
 for(const [f,v] of Object.entries(K.required_literals))check("required literal "+f,eq(R[f],v));
 for(const f of K.required_positive_fields)check("positive field "+f,Number.isInteger(R[f])&&R[f]>0);
 for(const f of K.required_nonempty_fields)check("nonempty field "+f,typeof R[f]==="string"&&R[f].trim().length>0);
 for(const [name,pin] of Object.entries(K.roles))check("complete exact role "+name,eq(R[name],pin));
 check("77 complete operative roles",Object.keys(K.roles).length===77);
 check("current independent count separate from author",R.checks_passed===1230&&R.checks_failed===0&&R.author_suite_executions===0&&R.prior_control_suite_executions===0);
 check("four source authority records",R.source_api_authority.length===4&&R.source_api_authority.reduce((n,a)=>n+a.endpoints.length,0)===9);
 check("nine imported caller vectors",R.source_api_authority.every(a=>a.explicit_imported_types===a.endpoints.length&&a.endpoints.every(e=>a.argument_order[e].length===a.explicit_argument_counts[e])));
 check("original audit origins retained",R.source_api_authority.slice(2).every(a=>a.audit.commit==="73a8bf32ce92db3c55d6422f5129e7f403a3f6b7"));
 check("exact selected scope",eq(R.current_scope,{modules:4,endpoints:9,native_stages:12,retained_providers:126,prospective_selected_providers:130,graph_nodes:130,graph_edges:247,task33_selected:false,task42_selected:false}));
 check("actual complete cache",R.actual_cache.addresses===529&&R.actual_cache.original_commits===123&&R.actual_cache.opaque_members===48&&R.actual_cache.tree===I.metadata.cacheTree.sha&&R.actual_cache.new_ordinary_addresses===12);
 check("complete current findings",R.findings_count===18&&R.findings.length===18&&R.findings.every(f=>f.status==="CURRENT_SOURCE_CONTROL_VERIFIED"));
 check("observer-only corrections retained",R.reviewer_corrections.length===3&&R.initial_current_checker_result.passed===1229&&R.initial_current_checker_result.failed===1&&!R.current_source_correction_requested&&!R.current_source_changed);
 check("current roles preserved through author-final",I.metadata.coreFinalDiff.every(d=>!Object.values(K.roles).some(p=>p.path===d.path)&&!d.path.includes("/source-reviews/")&&!d.path.includes("/sources/")));
 check("five-field freeze exact",eq(K.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"])&&K.controls_required.length===2&&K.distinct_reviewer_strings_required===true);
 for(const f of ["original_requests","original_log_reads","original_parser_invocations","archive_requests","opaque_body_reads","native_processes","lean_compiler_executions","accepted_proof_replays","author_suite_executions","prior_control_suite_executions","synthetic_transcript_suite_executions","ref_mutations","workflow_mutations"])check("no out-of-scope action "+f,R[f]===0);
 check("native acceptance not asserted",R.native_acceptance===false&&R.original196_status==="UNDECIDED");
 check("current contract whole-text pin",eq(R.current_control_contract,{commit:I.binding,path:I.prefix+"/CONTROL_REVIEW_CONTRACT.json",...H(I.bound["CONTROL_REVIEW_CONTRACT.json"].content)}));
 check("complete input manifest count",R.reproduction_inputs.ordinary_reference_count===M.references.length&&M.references.length===152);
 check("complete input manifest bytes",R.reproduction_inputs.ordinary_reference_bytes===M.references.reduce((n,p)=>n+p.bytes,0));
 check("explicit same-body aliases",R.reproduction_inputs.same_body_alias_count===87&&M.same_body_alias_count===87);
 check("metadata pin representation",eq(R.reproduction_inputs.metadata_pin,M.metadata_pin));
 check("reviewer independence qualification present",R.source_author==="Native117 / root-native117_retry"&&R.reviewer!==R.source_author&&R.reviewer_qualification.includes("Native117")&&R.reviewer_qualification.includes("previously authored"));
 return {passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,checks:out};
}
module.exports={run};
