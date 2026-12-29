"use strict";
const {H}=require("./hash_runtime.cjs");
const {raw}=require("./check_source.cjs");
const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
function checkBinding(I){
 const Q=[],c=(name,p)=>Q.push({name,pass:p===true}),eq=(n,a,b)=>c(n,same(a,b)),A=JSON.parse(I.current_api),O=JSON.parse(I.api),B=JSON.parse(I.binding),M=JSON.parse(I.metadata.source_commit),BM=JSON.parse(I.metadata.binding_commit);
 eq("source-actual-commit",M.sha,B.source_commit);eq("source-actual-root",M.tree.sha,B.source_tree);eq("source-parent-measured-result",M.parents.map(x=>x.sha),["5c1333bf249dd87d08f18a2360d6975eeb05eecf"]);eq("actual-binding-parent",BM.parents.map(x=>x.sha),[B.source_commit]);eq("embedded-source-metadata",B.source_commit_metadata,M);
 for(const k of ["source_origin","source_origin_commit","source_snapshot"])eq("actual-source-alias/"+k,A[k],B.source_commit);
 for(const k of ["audit_origin","audit_origin_commit","audit_snapshot"])eq("original-audit-alias/"+k,A[k],"9244e4e053155b33583a17e88ae325a8bb634ffc");
 eq("current-source-pin",H(I.after),Object.fromEntries(Object.entries(A.source).filter(([k])=>["bytes","sha256","git_blob"].includes(k))));eq("original-audit-pin",A.audit,O.audit);
 for(const k of ["endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls","source_axiom_commands","audit_axiom_commands","explicit_imported_types","full_type_count"])eq("literal-complete-API/"+k,A[k],O[k]);
 eq("raw-lengths",A.endpoints.map(e=>H(raw(I.after,e)).bytes),[1364,3731]);eq("caller-counts",A.endpoints.map(e=>A.explicit_argument_counts[e]),[11,11]);eq("numeric-imported-count",A.explicit_imported_types,2);
 eq("binding-source",B.source,A.source);eq("binding-audit",B.audit,A.audit);eq("binding-current-audit-copy",B.current_audit_copy,A.current_audit_copy);
 const tr=JSON.parse(I.metadata.source_tree);eq("actual-source-prefix",tr.sha,B.source_subtree);eq("actual-tree-embedded",tr,B.actual_core_prefix_tree);eq("actual-tree-complete",tr.truncated,false);eq("actual-core-file-count",tr.tree.filter(x=>x.type==="blob").length,9);
 for(const e of tr.tree.filter(x=>x.type==="blob")){const h=H(I.core_files[e.path]);eq("core-leaf/"+e.path,[h.bytes,h.git_blob],[e.size,e.sha]);}
 for(const p of B.actual_path_chain){const t=JSON.parse(I.metadata["tree/"+p.parent_tree]);eq("actual-path/"+p.path,t.tree.find(x=>x.path===p.path)?.sha,p.sha);eq("actual-path-complete/"+p.path,t.truncated,false);}
 eq("measured-private-change",B.declared_repair.changed_private,"two_six_eighteen_profile");eq("repair-counts",[B.declared_repair.frames,B.declared_repair.bytes,B.declared_repair.literal_headers,B.declared_repair.literal_other_declarations,B.declared_repair.literal_public_proofs],[1,71,30,29,2]);eq("current-native-pending",B.native_acceptance,false);eq("current-review-pending",B.independent_review,"PENDING");eq("P196-undecided",B.original196_status,"UNDECIDED");
 return Q;
}
module.exports={checkBinding};
