"use strict";
const U=require("./review_utils.cjs");
function checkAuthor(I){
 const Q=[],c=(name,p)=>Q.push({name,pass:p===true}),eq=(n,a,b)=>c(n,U.same(a,b));
 const R=JSON.parse(I.author.report),P=JSON.parse(I.author.receipt),M=JSON.parse(I.author.manifest),A=JSON.parse(I.author.metadata),ap=JSON.parse(I.author.author_parent_metadata),F=JSON.parse(I.author.author_final_prefix_tree),S=JSON.parse(I.trees.current_prefix_tree),fm=Object.fromEntries(F.tree.map(x=>[x.path,x])),sm=Object.fromEntries(S.tree.map(x=>[x.path,x])),core=JSON.parse(I.files["CORE_MANIFEST.json"]),C=JSON.parse(I.binding.contract);
 eq("author-current-source",[R.source_commit,P.source_commit,M.source_commit],[I.source_commit,I.source_commit,I.source_commit]);
 eq("author-current-binding",[R.binding_commit,P.binding_commit,M.binding_commit],["b0b2a0beea31c5a1f9f0a64d65b22b1e6621421c","b0b2a0beea31c5a1f9f0a64d65b22b1e6621421c","b0b2a0beea31c5a1f9f0a64d65b22b1e6621421c"]);
 eq("actual-author-final",A.sha,I.author_final);eq("actual-author-receipt-parent",A.parents.map(x=>x.sha),[P.author_commit]);eq("actual-author-parent",ap.sha,P.author_commit);eq("actual-author-binds-current",ap.parents.map(x=>x.sha),["b0b2a0beea31c5a1f9f0a64d65b22b1e6621421c"]);
 eq("author-excluded",R.author,C.excluded_runtime_author_agent);eq("author-counts",[R.counts.new_modules,R.counts.new_endpoints,R.counts.new_native_stages,R.counts.retained_providers,R.counts.current_roles,R.counts.input_pins],[6,15,18,141,102,99]);
 let sha=A.tree.sha;const names=["research","checkpoints",I.prefix.split("/").pop()],docs=[I.author.author_final_root_tree,I.author.author_final_research_tree,I.author.author_final_checkpoints_tree];
 for(let i=0;i<names.length;i++){const t=JSON.parse(docs[i]),leaf=t.tree.find(x=>x.path===names[i]);c("author-path/"+names[i],t.sha===sha&&t.truncated===false&&leaf?.type==="tree");sha=leaf?.sha;}
 eq("actual-author-prefix",sha,F.sha);c("author-prefix-complete",F.truncated===false);
 for(const [role,p]of Object.entries(core.roles)){const x=fm[p.path.slice(I.prefix.length+1)];c("author-preserves-role/"+role,x?.sha===p.git_blob&&x.size===p.bytes&&x.mode==="100644"&&x.type==="blob");}
 for(const p of core.executable_input_files)eq("author-preserves-executable/"+p,fm[p]?.sha,sm[p]?.sha);
 eq("author-control-document-delta",core.control_files.filter(p=>fm[p]?.sha!==sm[p]?.sha).sort(),["CONTROL_REVIEW_CONTRACT.json","READINESS.json"]);
 eq("bound-contract-at-author",fm["CONTROL_REVIEW_CONTRACT.json"].sha,U.H(I.binding.contract).git_blob);
 eq("author-readiness-body",fm["READINESS.json"].sha,U.H(I.author.author_final_readiness).git_blob);
 const ready=JSON.parse(I.author.author_final_readiness);eq("readiness-current-source",ready.actual_source_commit,I.source_commit);c("readiness-awaits-root",ready.native_approval===false&&ready.native_result===null&&ready.current_operational_controls_present===0&&ready.activation_authority==="/root");eq("fresh-original-unspent",ready.original_latch,{run_id:null,job_id:null,acquisitions:0,parser_entries:0});
 eq("author-receipt-leaf",fm["author_checks/PUBLICATION_READBACK.json"].sha,U.H(I.author.receipt).git_blob);eq("author-report-leaf",fm["author_checks/AUTHOR_REPORT.json"].sha,U.H(I.author.report).git_blob);eq("author-input-manifest-leaf",fm["author_checks/INPUTS_MANIFEST.json"].sha,U.H(I.author.manifest).git_blob);
 eq("author-results-attributed",[P.returned_reproduction.source_checks,P.returned_reproduction.binding_checks,P.returned_reproduction.input_pins,P.returned_reproduction.checks_failed],[1669,1352,54,0]);eq("author-input-count",[M.complete_ordinary_input_count,M.total_input_bytes],[54,14883822]);eq("rejected-history-preserved",R.rejected_source.commit,"e5b213e1e1eaaf4dc5d7e466710879c4cb6eb05d");eq("current-objection-attribution",R.rejected_source.identified_by,"/root/verification_access");
 return Q;
}
module.exports={checkAuthor};
