function resolveNineAliasPrerequisitePinOrder(root,full){
 const normalize=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const observed=normalize(root.dependency_boundary.pending_prerequisites[0].current_repair_source),expected=normalize(full.source);
 return{schema:"p196.nine_alias.prerequisite_selector_resolution.v1",id:"Prefix.accepted_source_repair_matches_historical_API",pass:JSON.stringify(observed)===JSON.stringify(expected),observed,expected,cause:"The original metadata comparison was sensitive to object key insertion order. All three source identity values were equal.",scope:"Only the one failed selector is normalized; 121 successful comparisons are retained without replay.",source_change:false,source_or_proof_calls:0};
}
return resolveNineAliasPrerequisitePinOrder;
