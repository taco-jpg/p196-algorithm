function observationSemanticNegatives(base,H,check){
 const copy=x=>JSON.parse(JSON.stringify(x));
 const set=(o,path,value)=>{if(!path.length)return value;const q=Array.isArray(o)?o.slice():{...o};q[path[0]]=set(o[path[0]],path.slice(1),value);return q;};
 const mutations=[
 ["recursive continuation",["policy","recursive_continuation"],true],
 ["second continuation entitlement",["policy","maximum_continuation_claims_per_source"],2],
 ["more than one native entry",["policy","maximum_total_compiler_entries_per_source"],2],
 ["old global overwrite",["policy","old_global_file_overwrites"],true],
 ["original run retry",["policy","old_run_retry"],true],
 ["old Part03 parent falsely failed",["policy","source_contracts",1,"original_direct_parent_status"],"COMPILE_OR_INLINE_AUDIT_REJECTED"],
 ["Part03 parent falsely fresh",["policy","source_contracts",1,"current_parent_is_continued"],false],
 ["Part02 parent falsely continued",["policy","source_contracts",0,"current_parent_is_continued"],true],
 ["held Part02 index shifted",["policy","source_contracts",0,"original_target_index"],3],
 ["held Part03 current index shifted",["policy","source_contracts",1,"current_target_index"],2],
 ["held Part02 nonzero invocation",["policy","source_contracts",0,"original_native_entries"],1],
 ["held Part03 nonnull entry",["policy","source_contracts",1,"original_entry"],{}],
 ["held original global substituted",["policy","source_contracts",1,"original_global_path"],"research/checkpoints/invalid.json"],
 ["third continuation path",["policy","source_contracts",0,"current_continuation_path"],"research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations_2/32b4f270552a366c57055b65675080e4ad76c0b0.json"],
 ["old binding commit substituted",["policy","source_contracts",0,"original_binding_commit"],"0".repeat(40)],
 ["old full type count truncated",["policy","source_contracts",0,"imported_type_names"],[]],
 ["Part03 current parent planned copy",["policy","source_contracts",1,"current_dependency_plan",0,"kind"],"COPIED_EXACT_PROVIDER"],
 ["Part03 parent full-PASS removed",["policy","source_contracts",1,"current_dependency_plan",0,"required_status"],"COMPILE_PASS"],
 ["current Part02 ancestor source wrong",["policy","source_contracts",0,"ancestor_repair","source","git_blob"],"1".repeat(40)],
 ["repair peer replaced",["policy","source_contracts",1,"ancestor_repair","repair_peer","git_blob"],"2".repeat(40)],
 ["terminal metadata earlier state",["records","terminal_metadata","run","status"],"in_progress"],
 ["completed job belongs elsewhere",["records","terminal_metadata","jobs","jobs",0,"id"],1],
 ["terminal metadata says log recalled",["records","terminal_metadata","original_job_logs_refetched"],true],
 ["summary Part02 invocation consumed",["records","terminal_summary","targets",1,"invocations"],1],
 ["summary Part03 entry consumed",["records","terminal_summary","targets",2,"original_entry"],{}],
 ["summary Part03 direct blocker wrong",["records","terminal_summary","targets",2,"blocked_by"],["P196.VerticalStack.PrebadgeFixedObservationPart01"]],
 ["Root compact adoption wrong source",["records","adoption","blocked_unentered",0,"source","git_blob"],"3".repeat(40)],
 ["Root adoption invalid result credit",["records","adoption","established_mathematical_results"],1],
 ["original binding owner overwritten",["records","original_creation_custody_2","binding","owner_anchor"],8211901373],
 ["original binding is continuation",["records","original_creation_custody_3","binding","schema"],"FFBA_ROOT_CONNECTOR_ACTUAL17_ZERO_ENTRY_CONTINUATION_FILE_V1"],
 ["original create supplied sha",["records","original_creation_custody_2","arguments","sha"],"4".repeat(40)],
 ["original create failed",["records","original_creation_custody_3","original_response","isError"],true],
 ["original file modified",["records","original_creation_custody_2","full_creation_commit","files",0,"status"],"modified"],
 ["original readback corrupt",["records","original_creation_custody_3","full_file_readback","structuredContent","content"],"{}\n"],
 ["receipt source index wrongly one-based",["records","original_parent_receipt","source_catalog_index"],1],
 ["original failure gained object",["records","original_parent_receipt","object"],{git_blob:"5".repeat(40)}],
 ["original failure had two invocations",["records","original_parent_receipt","invocations"],2],
 ["original compile timed out",["records","original_parent_receipt","stages","compile","wall_timeout"],true],
 ["original compile artifact different",["records","original_parent_receipt","compile_carrier","artifact_id"],0],
 ["held source rewritten",["catalog","sources",1,"full_source_utf8"],base.catalog.sources[1].full_source_utf8+"\n"],
 ["held imported driver shortened",["catalog","sources",2,"imported_audit_source_utf8"],"import Std\n"],
 ["held source marked fresh",["catalog","sources",1,"entry_kind"],"FRESH_ORIGINAL_FIRST_COMPILATION"],
 ["held prior provenance fabricated",["catalog","sources",2,"predecessor","disposition"],"PART02_COMPILE_REJECTED"],
 ["ancestor exact edit changed",["records","parent_repair_delta","edits",1,"new"],"  have hq := True.intro"],
 ["accepted provider count expanded",["providers","count"],10],
 ["current source catalog pin substituted",["manifest","source_catalog","git_blob"],"6".repeat(40)],
 ["consumed original not excluded",["manifest","excluded_prior_source_ids"],base.manifest.excluded_prior_source_ids.filter(x=>x!==base.policy.source_contracts[0].ancestor_repair.old_rejected_source.git_blob)]
 ];
 const results=[];
 for(const [label,path,v]of mutations){
  let mutant=set(base,path,v);
  if(path[0]==="policy"){
   mutant={...mutant,manifest:{...mutant.manifest,zero_entry_continuation_policy:mutant.policy,zero_entry_continuation_policy_identity:H(JSON.stringify(mutant.policy,null,2)+"\n")}};
  }
  let rejection=null;try{check(mutant,H);}catch(e){rejection=String(e.message||e);}
  if(!rejection)throw Error("accepted semantic mutant: "+label);
  results.push({label,rejected:true,rejection});
 }
 return{schema:"ENV_OBSERVATION_CONTINUATION_SEMANTIC_NEGATIVES_V1",count:results.length,rejected:results.length,results,policy_mutants_rehash_current_manifest_join:true,Python_execution:"UNEXECUTED"};
}
