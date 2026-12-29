return function buildContexts(H,I){
 const J=JSON.stringify,clone=x=>JSON.parse(J(x)),checks=[],ck=(name,ok)=>{checks.push({check:name,pass:!!ok});if(!ok)throw Object.assign(new Error(name),{checks});},pinEq=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const C=JSON.parse(I.previousContexts),P=JSON.parse(I.plan),D=JSON.parse(I.DATA),O=JSON.parse(I.overlay),R=JSON.parse(I.routing);
 ck("exact accepted context predecessor",H.pin(I.previousContexts).git_blob==="2bbe70a80fced6d7092605aedc27b36ca26d121e");
 ck("exact accepted plan and DATA",H.pin(I.plan).git_blob==="b8c8a02b045e135168f856d0673d0d39b2b95b90"&&H.pin(I.DATA).git_blob==="9c8380a1512c317276e0c91e98ec9b67c7ed2368");
 ck("exact current physical overlay and routing",H.pin(I.overlay).git_blob==="4c99412d2b57d3fecb2a9785a579d15b9cb4353b"&&H.pin(I.routing).git_blob==="02c8ba17af88af08f5766f2e834ad9ac404130cb");
 ck("exact unchanged bootstrap",H.pin(I.bootstrap).git_blob==="66183ceacbfebc31171dde7939cc200c00aaafee");
 const predicate='if origin and origin["identity"]["git_blob"]!=entry["after"]["git_blob"] \\\n                   and entry.get("source_to_current") is None:';
 ck("literal complete implicit predicate",I.bootstrap.includes(predicate)&&I.bootstrap.includes('need(len(needed)<=512,"Finite selected original tuple count")'));
 ck("prior complete selected tuple enumeration",C.inherited_selected_implicit_tuples.length===222&&C.inherited_tuple_count===222&&C.current_bootstrap_fixed_commits.length===24&&new Set(C.current_bootstrap_fixed_commits).size===24&&C.bootstrap_context_limit===40&&C.selected_tuple_limit===512);
 const origins=new Map(),fallback=[],nav=O.operations.filter(x=>x.kind==="MODIFY");
 for(const [i,o] of O.operations.entries()){
  if(o.historical){
   ck("literal historical source "+i,o.origin&&o.immutable===true&&o.kind==="ADD"&&pinEq(o.origin,o.after)&&o.origin.mode===o.after.mode&&Array.isArray(o.source_to_current)&&o.source_to_current.length===0);
   const v=origins.get(o.origin.commit)||{commit:o.origin.commit,tree:o.origin.tree,new_literal_rows:0};
   ck("exact original tree per commit "+i,v.tree===o.origin.tree);v.new_literal_rows++;origins.set(v.commit,v);
  }
  if(o.origin&&o.origin.git_blob!==o.after.git_blob&&o.source_to_current==null)fallback.push({commit:o.origin.commit,path:o.origin.path,git_blob:o.origin.git_blob});
 }
 const contexts=[...origins.values()].sort((a,b)=>a.commit.localeCompare(b.commit));
 ck("exact three physical original contexts",contexts.length===3&&J(contexts.map(x=>x.commit))===J(R.selected_physical_origin_contexts)&&contexts.reduce((n,x)=>n+x.new_literal_rows,0)===646);
 ck("one complete explicit navigation transformation",nav.length===1&&nav[0].origin.commit===P.candidate.commit&&nav[0].origin.tree===P.candidate.tree&&nav[0].source_to_current.length===1&&nav[0].inverse.length===1);
 ck("zero new fallback selection",fallback.length===0);
 const doc={
  schema:"p196.accounting.C52.exact-source-context-domains.v1",status:"INERT_C52_SOURCE_PREPARATION_CANDIDATE_AND_COMPLETE_MAP_HISTORY_UNBOUND",author:"/root/union_lean_inputs",
  inputs:{previous_contexts:H.pin(I.previousContexts),accepted_plan:H.pin(I.plan),accepted_DATA:H.pin(I.DATA),accepted_Root:H.pin(I.baselineAdoption),physical_SOURCE:H.pin(I.source),physical_INDEX:H.pin(I.index),physical_overlay:H.pin(I.overlay),physical_routing:H.pin(I.routing),original_history_parts:H.pin(I.historyIndex),bootstrap:H.pin(I.bootstrap),sidecar_prerequisites:clone(C.inputs.sidecar_prerequisites),worker:clone(C.inputs.worker),checkpoint_helper:clone(C.inputs.checkpoint_helper),canonical_history_program:clone(C.inputs.canonical_history_program)},
  inherited_selected_implicit_tuples:clone(C.inherited_selected_implicit_tuples),inherited_tuple_count:222,inherited_tuple_commit_count:C.inherited_tuple_commit_count,
  prior_scope_reuse:"The complete 222-tuple enumeration and 24 fixed bootstrap contexts are reused at exact accepted C51v2 identities. No new whole-map or all-old-component scan is claimed.",
  current_bootstrap_fixed_commits:clone(C.current_bootstrap_fixed_commits),current_bootstrap_fixed_commit_count:24,bootstrap_candidate:null,bootstrap_conservative_context_count_with_one_new_candidate:25,bootstrap_context_limit:40,selected_tuple_limit:512,
  new_implicit_fallback_tuples:fallback,new_implicit_fallback_tuple_count:0,Main35_original_contexts:contexts,Main35_original_context_count:3,new_historical_original_rows:646,exact_existing_reuses:68,
  current_navigation_origin:{commit:nav[0].origin.commit,tree:nav[0].origin.tree,path:nav[0].path,complete_source_to_current:true,complete_inverse:true},
  body_fetch_rule:{literal_predicate:predicate,qualification:"All 646 historical additions preserve original bytes. The one changed current README has a complete explicit source_to_current array. The two authored additions have null origins. None enters the unchanged implicit-body-fetch predicate."},
  checkpoint_history:{predicate:clone(C.checkpoint_history.predicate),new_required_frozen_origin_commits:contexts.map(x=>x.commit),canonical_complete_list:null,canonical_complete_count:null,limit:C.checkpoint_history.limit,total_setup_seconds:C.checkpoint_history.total_setup_seconds,materialize_step_seconds:C.checkpoint_history.materialize_step_seconds,map_state_required:"Actual newly installed union map",qualification:"The three frozen original contexts are contributed to the later checkpoint/map-history domain. Their union with every earlier map and manifest source is not inferred from the separate 40-context bootstrap bound."},
  actual_map:null,actual_runtime:null,final_INPUT:null,authority:null,unchanged_limits:clone(C.unchanged_limits)
 };
 ck("separate domain limits remain literal",doc.checkpoint_history.limit===256&&doc.checkpoint_history.canonical_complete_list===null&&doc.bootstrap_candidate===null&&J(doc.unchanged_limits)===J(C.unchanged_limits));
 return{raw:J(doc,null,2)+"\n",doc,checks};
};
