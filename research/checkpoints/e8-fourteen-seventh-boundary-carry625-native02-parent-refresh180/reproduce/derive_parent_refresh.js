function deriveQ14Native02ParentRefresh(I,G) {
 const serial=x=>JSON.stringify(x,null,2)+"\n", clone=x=>JSON.parse(JSON.stringify(x));
 const parent={commit:I.parent.commit,tree:I.parent.tree}, qpin=G.textPin(I.qualificationText);
 const api=JSON.parse(I.oldAPIText), runtime=JSON.parse(I.oldRuntimeText), call=JSON.parse(I.oldCallText);
 runtime.parent=parent.commit; runtime.parent_tree=parent.tree;
 for(const e of runtime.entries) if(e.producer==="ROOT179"){
  const row=I.parentBinding.resolutions.find(x=>x.path===e.path);
  if(!row?.exists||row.leaf.sha!==e.pin.git_blob)throw Error("Inherited leaf mismatch: "+e.path);
  e.producer="ROOT180"; e.canonical_leaf=row.leaf; e.canonical_chain=row.chain;
 }
 const used=new Set(runtime.entries.filter(e=>e.producer==="ROOT180").flatMap(e=>e.canonical_chain));
 runtime.canonical_existing_nodes=I.parentBinding.nodes.filter(x=>used.has(x.sha));
 runtime.parent_refresh_qualification=qpin;
 runtime.exact_original_source_graft={...runtime.exact_original_source_graft,installation:"INHERITED_FROM_FIXED_ROOT180",parent_commit:parent.commit,parent_tree:parent.tree};
 call.fixed_author_parent=parent;call.parent_refresh_qualification=qpin;
 const callText=serial(call),runtimeText=serial(runtime);
 api.fixed_parent=parent;api.first_attempt_contract=G.textPin(callText);api.runtime_consumer_bindings=G.textPin(runtimeText);api.parent_refresh_qualification=qpin;
 return {api:serial(api),runtime:runtimeText,call_contract:callText};
}
