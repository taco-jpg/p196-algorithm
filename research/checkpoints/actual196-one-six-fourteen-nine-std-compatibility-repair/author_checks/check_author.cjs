"use strict";
const {H}=require("./hash_runtime.cjs");
const {checkTask40}=require("./check_source.cjs");
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function checkBinding(x){
 const checks=[],add=(id,ok)=>checks.push({id,ok:!!ok}),a=x.api,b=x.binding,p=x.original_authority,old=x.original_api;
 add("actual-source-origin-string",typeof a.source_origin==="string"&&a.source_origin===b.source_commit&&a.source_origin_commit===b.source_commit);
 add("original-audit-origin-string",typeof a.audit_origin==="string"&&a.audit_origin===p.original_audit.commit&&a.audit_origin_commit===p.original_audit.commit);
 add("source-path-alias",a.source_origin_path===a.source.path&&a.source.path===b.source.path);
 add("audit-path-alias",a.audit_origin_path===a.audit.path&&a.audit.path===p.original_audit.path);
 add("current-source-pin",equal(H(x.source_check_input.current_source),{bytes:a.source.bytes,sha256:a.source.sha256,git_blob:a.source.git_blob}));
 add("original-audit-pin",equal(a.audit,p.original_audit));
 add("actual-core-metadata",b.actual_source_commit_metadata.sha===b.source_commit&&b.actual_source_commit_metadata.tree.sha===b.source_tree);
 add("actual-sole-parent",b.actual_source_commit_metadata.parents.length===1&&b.actual_source_commit_metadata.parents[0].sha===b.source_parent);
 add("seven-numeric-interfaces",a.explicit_imported_types===7&&a.full_type_count===7&&a.full_endpoint_count===7);
 add("exact-endpoint-order",equal(a.endpoints,Object.keys(old.raw_public_types)));
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])add("literal-api:"+key,equal(a[key],old[key]));
 const proof=(tag,row,origin)=>{
  add(tag+":actual-root",row.commit===origin.commit&&typeof row.root_tree==="string");
  add(tag+":path",row.path===origin.path&&row.path_chain.length===origin.path.split("/").length);
  let tree=row.root_tree;const parts=origin.path.split("/");
  row.path_chain.forEach((entry,index)=>{add(tag+":chain:"+index,entry.tree===tree&&entry.path===parts[index]&&(index+1===parts.length?entry.type==="blob"&&entry.mode==="100644":entry.type==="tree"&&entry.mode==="040000"));tree=entry.sha;});
  add(tag+":complete-leaf",row.leaf.sha===origin.git_blob&&row.leaf.size===origin.bytes&&tree===origin.git_blob);
 };
 proof("current-source",b.source_path_proof,a.source);proof("original-audit",b.original_audit_path_proof,a.audit);
 for(const row of b.current_core_leaves){const rr=b.complete_core_readbacks.find(v=>v.path===row.path);add("actual-core-leaf:"+row.path,!!rr&&row.leaf.sha===rr.git_blob&&row.leaf.size===rr.bytes&&rr.whole_read===true);}
 add("all-twelve-current-leaves",b.current_core_leaves.length===12&&b.complete_core_readbacks.length===12);
 add("bound-api-pin",equal(H(JSON.stringify(a,null,2)+"\n"),b.source_api_pin));
 add("no-native-promotion",a.native_acceptance===false&&b.native_acceptance===false&&b.compatibility_failure_measured_in_this_module===false);
 add("whole-genuine-gap-explicit",a.whole_current_mathematical_genuine===null&&b.whole_module_genuine_pending===true);
 return{schema:"p196-task40-current-binding-checks-v1",checks_passed:checks.filter(c=>c.ok).length,checks_failed:checks.filter(c=>!c.ok).length,checks};
}
function checkAuthor(x){const source=checkTask40(x.source_check_input),binding=checkBinding(x);return{schema:"p196-task40-current-author-checks-v1",checks_passed:source.checks_passed+binding.checks_passed,checks_failed:source.checks_failed+binding.checks_failed,source,binding};}
module.exports={checkAuthor,checkBinding};
