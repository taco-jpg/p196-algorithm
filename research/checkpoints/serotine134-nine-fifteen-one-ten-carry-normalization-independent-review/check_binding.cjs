"use strict";
const {canonical}=require("./check_core.cjs");
function checkBinding(I,H){
 const rows=[],C=(id,pass)=>rows.push({id,pass:pass===true}),same=(a,b)=>canonical(a)===canonical(b),pin=(s,p)=>{const h=H(s);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob;};
 const cfg=I.identity,A=JSON.parse(I.bound["bound-api"]),B=JSON.parse(I.bound["source-binding"]),A0=JSON.parse(I.core["API_BINDINGS.json"]),D=JSON.parse(I.core["REPAIR_DELTA.json"]),U=JSON.parse(I.bound["author-report"]),V=JSON.parse(I.bound["author-receipt"]);
 for(const e of I.bound_origins)C("binding-reference/"+e.id,pin(I.bound[e.id],e));
 const cm=JSON.parse(I.metadata.core),bm=JSON.parse(I.metadata.binding),am=JSON.parse(I.metadata.author),fm=JSON.parse(I.metadata.final);
 for(const [id,m,sha,parent]of [["binding",bm,cfg.binding,cfg.core],["author",am,cfg.author,cfg.binding],["final",fm,cfg.final,cfg.author]])C("actual-chain/"+id,m.sha===sha&&m.parents.length===1&&m.parents[0].sha===parent);
 C("actual-chain/final-tree",fm.tree.sha===cfg.final_tree);
 for(const which of ["core","final"]){
  const ch=I.path_chains[which],root=JSON.parse(I.metadata[which+"_root"]),r=JSON.parse(I.metadata[which+"_research"]),c=JSON.parse(I.metadata[which+"_checkpoints"]),t=JSON.parse(I.metadata[which+"_subtree"]);
  C("actual-path/"+which,root.sha===(which==="core"?cfg.tree:cfg.final_tree)&&root.tree.some(x=>x.path==="research"&&x.sha===ch[0].sha)&&r.sha===ch[0].sha&&r.tree.some(x=>x.path==="checkpoints"&&x.sha===ch[1].sha)&&c.sha===ch[1].sha&&c.tree.some(x=>x.path===cfg.prefix.split("/").at(-1)&&x.sha===ch[2].sha)&&t.sha===ch[2].sha&&t.truncated===false);
  C("actual-leaves/"+which,t.tree.filter(x=>x.type==="blob").length===(which==="core"?8:38));
 }
 const leaves=JSON.parse(I.metadata.final_subtree).tree.filter(x=>x.type==="blob");
 for(const [p,s0]of Object.entries(I.core)){const s=p==="API_BINDINGS.json"?I.bound["bound-api"]:p==="SOURCE_STATUS.json"?I.bound["bound-status"]:s0,h=H(s),e=leaves.find(x=>x.path===p);C("final-leaf/"+p,!!e&&e.sha===h.git_blob&&e.size===h.bytes&&e.mode==="100644");}
 for(const e of I.bound_origins){const p=e.path.slice(cfg.prefix.length+1),x=leaves.find(x=>x.path===p);C("final-bound/"+e.id,!!x&&x.sha===e.git_blob&&x.size===e.bytes);}
 for(const k of ["source_origin","source_origin_commit"])C("bound-api/"+k,typeof A[k]==="string"&&A[k]===cfg.core);
 for(const k of ["audit_origin","audit_origin_commit"])C("bound-api/"+k,typeof A[k]==="string"&&A[k]===D.original_audit.commit);
 C("bound-api/source_snapshot",same(A.source_snapshot,{commit:cfg.core,path:A.source.path}));
 C("bound-api/audit_snapshot",same(A.audit_snapshot,{commit:D.original_audit.commit,path:A.audit.path}));
 C("bound-api/source",pin(I.refs["current-source"],A.source)&&A.source.path===cfg.prefix+"/sources/NineFifteenOneTenIncoming.lean.txt");
 C("bound-api/audit",pin(I.refs["original-audit"],A.audit)&&A.audit.path===D.original_audit.path&&pin(I.refs["current-audit-copy"],A.audit_copy));
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls","audit_callers","raw_public_type_pins","raw_expanded_type_pins"])C("bound-api/preserved/"+k,same(A[k],A0[k]));
 C("bound-api/counts",A.explicit_imported_types===1&&A.full_endpoint_count===1&&A.full_type_count===1&&A.actual_source_binding_pending===false&&A.native_acceptance===false);
 C("binding/identity",B.source_commit===cfg.core&&B.source_tree===cfg.tree&&B.source_subtree===I.path_chains.core.at(-1).sha&&B.parent_commit===cm.parents[0].sha);
 C("binding/aliases",B.source_origin===cfg.core&&B.source_origin_commit===cfg.core&&B.audit_origin===D.original_audit.commit&&B.audit_origin_commit===D.original_audit.commit);
 C("binding/pins",same(B.source,A.source)&&same(B.audit,A.audit)&&B.audit_copy.commit===cfg.core&&pin(I.refs["current-audit-copy"],B.audit_copy));
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","audit_callers"])C("binding/maps/"+k,same(B[k],A[k]));
 C("binding/audit-authority",B.original_audit_provenance.includes(D.original_audit.commit)&&B.original_audit_provenance.includes("byte-identical"));
 const status=JSON.parse(I.bound["bound-status"]);
 C("binding/status",status.source_origin===cfg.core&&status.audit_origin===D.original_audit.commit&&status.native_acceptance===false);
 C("author/identity",U.source_core===cfg.core&&U.binding_commit===cfg.binding&&U.author_agent==="/root/v1_minimal_review");
 C("author/pins",pin(I.refs["current-source"],U.source)&&U.audit_origin===D.original_audit.commit&&pin(I.refs["original-audit"],U.audit));
 C("author/frames",same(U.exact_changes,D.frames)&&U.delta_bytes===84&&U.source_changes_after_core===0);
 C("author/counts",U.source_checks===129&&U.binding_checks===58&&U.failed===0&&U.portable_reproduction.total===237&&U.portable_reproduction.artifact_checks===50);
 C("author/preservation",same(U.preserved,{declaration_headers:30,other_whole_declarations:28,whole_public_proof:true,raw_public_type_bytes:3357,imported_callers:13,original_audit_bytes:3868}));
 C("author/receipt-identity",V.source_core===cfg.core&&V.binding_commit===cfg.binding&&V.author_commit===cfg.author&&V.audit_origin===D.original_audit.commit);
 C("author/returned",V.returned_reproduction.source_checks===129&&V.returned_reproduction.binding_checks===58&&V.returned_reproduction.input_assembly_checks===50&&V.returned_reproduction.total===237&&V.returned_reproduction.failed===0);
 C("author/native-pending",U.native_acceptance===false&&V.native_acceptance===false&&V.kernel_verified===false&&V.all_source_and_audit_bytes_unchanged_after_core===true);
 const M=JSON.parse(I.bound["author-input-manifest"]);
 C("author/manifest",M.reference_count===17&&M.reference_bytes===808579);
 return{checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,checks:rows};
}
module.exports={checkBinding};
