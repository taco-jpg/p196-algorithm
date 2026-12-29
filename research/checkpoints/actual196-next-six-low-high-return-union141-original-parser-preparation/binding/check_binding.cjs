module.exports = function checkBinding(I,H){
 const rows=[],C=(name,pass)=>rows.push({name,pass:pass===true}),J=JSON.parse;
 const B=J(I.binding["ACTUAL_PARSER_BINDING.json"]),K=J(I.binding["binding/PARSER_CONTRACT.json"]),A=J(I.binding["binding/API_BINDINGS.json"]),S=J(I.core["STATIC_INPUTS.json"]),D=J(I.core["PROGRAM_DELTA.json"]),baseK=J(I.core["PARSER_CONTRACT.json"]),baseA=J(I.core["API_BINDINGS.json"]);
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 C("actual_core_identity",B.parser_core==="ad7f3a26cda5b98a3369206731d98cb30cf89999"&&B.parser_tree==="8108d97a4a2a6a8696021c72f1ff6eadddfcf253"&&B.parser_subtree==="7b42509f75631dd351612318a8cd626d227e82a8");
 C("all_source_aliases",B.source_origin===B.parser_core&&B.source_origin_commit===B.parser_core&&B.reviewed_commit===B.parser_core&&K.parser_core===B.parser_core&&A.source_core===B.parser_core);
 C("actual_parent_commit",B.actual_commit.sha===B.parser_core&&B.actual_commit.tree.sha===B.parser_tree&&B.actual_commit.parents.length===1&&B.actual_commit.parents[0].sha===B.source_parent&&B.source_parent==="2bd678cba72f74bfbd70bd51bac12636152c296a");
 C("path_chain_root",B.actual_path_chain[0].current_tree===B.parser_tree&&B.actual_path_chain.length===3&&B.actual_path_chain[2].current_child===B.parser_subtree&&B.actual_path_chain[2].parent_child===null);
 C("actual_prefix_tree",B.actual_recursive_tree.sha===B.parser_subtree&&B.actual_recursive_tree.truncated===false&&B.actual_recursive_tree.tree.length===14&&Object.keys(B.files).length===14);
 for(const [name,b]of Object.entries(B.files)){
  const e=B.actual_recursive_tree.tree.find(x=>x.path===name),actual=I.core[name];C("whole_core_pin_"+name,typeof actual==="string"&&eq(pin(b),H(actual))&&b.commit===B.parser_core&&b.path===B.parser_prefix+"/"+name);
  C("actual_leaf_"+name,e?.mode==="100644"&&e.type==="blob"&&e.sha===b.git_blob&&e.size===b.bytes);
 }
 C("bound_document_pins",eq(B.bound_api_pin,H(I.binding["binding/API_BINDINGS.json"]))&&eq(B.bound_contract_pin,H(I.binding["binding/PARSER_CONTRACT.json"])));
 C("unchanged_parser_static",eq(B.parser_pin,H(I.core["native_transcript_parser.cjs"]))&&eq(B.static_pin,H(I.core["STATIC_INPUTS.json"]))&&eq(B.generic_pin,D.generic_pin));
 const normalK={...K};delete normalK.parser_tree;normalK.status=baseK.status;normalK.parser_core=null;normalK.source_identity_binding_pending=true;
 C("contract_documentary_identity_only",eq(normalK,baseK));
 const normalA={...A};delete normalA.source_tree;normalA.status=baseA.status;normalA.source_core=null;
 C("api_documentary_identity_only",eq(normalA,baseA));
 C("fixed_native_authorities",B.runtime_core==="3522995eb1e6e83402eb7e692ba7d050cfd4e673"&&B.runtime_binding==="b0b2a0beea31c5a1f9f0a64d65b22b1e6621421c"&&B.runtime_core===S.source_core&&K.runtime_core===B.runtime_core&&A.native_core===B.runtime_core);
 C("fixed_counts_6_15_18_141",eq(B.scope,{modules:6,endpoints:15,native_stages:18,retained_providers:141,prospective_modules:147})&&eq(B.scope,S.fixed_counts));
 C("future_identity_null",B.actual_future_identity===null&&K.actual_future_identity===null&&A.actual_future_identity===null);
 C("runtime_and_context_pins",eq(B.runtime_controller_pin,S.controller_pin)&&eq(B.current141_union_pin,S.provider_union_pin)&&eq(B.current_custody_descriptor,K.current_custody_descriptor)&&eq(B.current_root_admission,K.current_root_custody_admission));
 C("metadata_and_source_checks",B.actual_metadata_checks.checks_failed===0&&B.actual_metadata_checks.outside.every(x=>x.outside_literal)&&B.actual_metadata_checks.leaves.every(x=>x.pass)&&B.source_checks.checks_passed===311&&B.source_checks.checks_failed===0);
 C("source_qualification_no_selfapproval",B.distinct_current_review_required===true&&K.required_distinct_current_parser_review===true&&K.boundary.independent_parser_review===false&&K.excluded_current_reviewer===B.current_author);
 C("all_operations_zero",["parser_invocations","synthetic_parser_invocations","old_review_replays","original_requests","archive_requests","opaque_body_reads","native_invocations","ref_mutations"].every(k=>B[k]===0));
 const failed=rows.filter(x=>!x.pass);return{schema:"p196-six-parser-actual-binding-checks-v1",checks:rows,checks_passed:rows.length-failed.length,checks_failed:failed.length,failures:failed,parser_invocations:0,native_invocations:0};
};
