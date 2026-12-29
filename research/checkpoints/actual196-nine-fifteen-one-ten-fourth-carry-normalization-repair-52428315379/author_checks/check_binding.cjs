"use strict";
function checkBinding(d,H){
 const checks=[];const check=(id,ok)=>checks.push({id,pass:!!ok});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const b=d.binding,e=d.evidence,api=d.api,ctx=d.context;
 const source="3c708690d61553b4b37f4309fd30f759af3d3cd3",binding="abfa501c2e6d80322763c423761659441ecf073b",audit="f7cee212190ab759f1cacf4411a7ac938607b20b";
 check("actual_source_commit",e.source.sha===source&&b.source_commit===source);
 check("actual_core_tree",e.source.tree.sha==="3f770eba87ab87f43d220f4ac459e73761634c91"&&b.source_tree===e.source.tree.sha);
 check("actual_core_parent",e.source.parents.length===1&&e.source.parents[0].sha==="368be0cb04daea719ba63ff5e5e2b009d02275f2"&&b.parent_commit===e.source.parents[0].sha);
 check("actual_bound_commit",ctx.binding_metadata.sha===binding);
 check("actual_binding_tree",ctx.binding_metadata.tree.sha==="fd3e6e81f05adc02a8eda64402689974aeb06510");
 check("actual_binding_parent",ctx.binding_metadata.parents.length===1&&ctx.binding_metadata.parents[0].sha===source);
 for(const key of ["source_origin","source_origin_commit"])check("source_string_alias:"+key,b[key]===source&&api[key]===source);
 for(const key of ["audit_origin","audit_origin_commit"])check("audit_string_alias:"+key,b[key]===audit&&api[key]===audit);
 check("source_path",b.source.path===d.prefix+"/sources/NineFifteenOneTenIncoming.lean.txt"&&api.source.path===b.source.path);
 check("audit_original_path",b.audit.path==="research/checkpoints/actual196-nine-fifteen-one-ten-incoming/sources/ImportedAudit.lean.txt"&&api.audit.path===b.audit.path);
 check("source_pin",b.source.git_blob===H(d.currentSource).git_blob&&b.source.bytes===H(d.currentSource).bytes&&b.source.sha256===H(d.currentSource).sha256);
 check("audit_pin",b.audit.git_blob===H(d.currentAudit).git_blob&&b.audit.bytes===H(d.currentAudit).bytes&&b.audit.sha256===H(d.currentAudit).sha256);
 check("audit_copy_qualified",b.audit_copy.commit===source&&b.audit_copy.path===d.prefix+"/sources/ImportedAudit.lean.txt"&&b.audit_copy.git_blob===b.audit.git_blob);
 check("source_snapshot",api.source_snapshot.commit===source&&api.source_snapshot.path===b.source.path);
 check("audit_snapshot",api.audit_snapshot.commit===audit&&api.audit_snapshot.path===b.audit.path);
 check("binding_resolution_honest",api.actual_source_binding_pending===false&&d.status.actual_source_binding_pending===false&&d.status.source_origin===source);
 const coreRefs=d.references.filter(x=>x.id.startsWith("core:"));check("eight_core_refs",coreRefs.length===8);
 const blobRows=e.source_route.entries.filter(x=>x.type==="blob");check("eight_actual_core_leaves",blobRows.length===8);
 for(const r of coreRefs){
  const path=r.path.slice(d.prefix.length+1),pin=H(r.content),leaf=blobRows.find(x=>x.path===path);
  check("actual_core_leaf:"+path,r.ref===source&&leaf?.sha===pin.git_blob&&leaf?.size===pin.bytes&&leaf?.mode==="100644");
  check("binding_role_pin:"+path,eq(b.exact_source_files[path],pin));
 }
 check("parent_prefix_absent",e.parent_route.missing===d.prefix.split("/").at(-1));
 check("three_route_levels",e.parent_route.route.length===3&&e.source_route.route.length===3);
 for(let i=0;i<3;i++){const filter=r=>r.data.tree.filter(x=>x.path!==r.part).map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha}));check("outside_prefix_literal:"+i,eq(filter(e.parent_route.route[i]),filter(e.source_route.route[i])));}
 check("actual_subtree",b.source_subtree===e.source_route.subtree&&b.source_subtree==="dacb2e4de4052d244ffe36306818ae8c9011a3c4");
 check("exact_eight_add_only",e.actual_delta.add.length===8&&e.actual_delta.modify.length===0&&e.actual_delta.delete.length===0&&eq(e.actual_delta,b.actual_delta));
 check("exact_added_paths",eq([...e.actual_delta.add].sort(),coreRefs.map(x=>x.path).sort()));
 const metaRef=d.references.find(x=>x.id==="bound:ACTUAL_GIT_METADATA.json"),pin=H(metaRef.content);
 check("metadata_whole_pin",b.actual_git_evidence.bytes===pin.bytes&&b.actual_git_evidence.sha256===pin.sha256&&b.actual_git_evidence.git_blob===pin.git_blob);
 check("metadata_path",b.actual_git_evidence.path===d.prefix+"/ACTUAL_GIT_METADATA.json");
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])check("bound_complete_map:"+key,eq(b[key],api[key]));
 check("bound_actual_callers",eq(b.audit_callers,api.calls)&&eq(api.audit_callers,api.calls));
 check("numeric_imported_one",b.explicit_imported_types===1&&api.explicit_imported_types===1);
 check("source_check_count",b.current_author_checks.source===129&&b.current_author_checks.actual_tree===14&&b.current_author_checks.failed===0);
 check("distinct_review_pending",b.independent_current_review_pending===true);
 check("source_only_no_native",b.status==="SOURCE_ONLY_UNCOMPILED"&&b.native_acceptance===false);
 check("all_author_execution_counters_zero",Object.values(b.operations).every(x=>x===0));
 return{schema:"p196-nine-fifteen-measured-repair-binding-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
module.exports={checkBinding};