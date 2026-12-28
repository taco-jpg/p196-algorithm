return function appendPlan(H,U,load){
 const old=load("main21-22:C34-records"),p=JSON.parse(old.plan.complete_utf8),c=load("main21-22:C35-component-hosted").identity,s=load("main21-22:manifest-hosted").identity;
 const before=p.counts;
 const current={original_source_cut_files:before.original_source_cut_files,change_records:before.change_records+75,distinct_changed_paths:before.distinct_changed_paths+73,additions:before.additions+73,replacement_operations:before.replacement_operations+2,net_modified_paths:before.net_modified_paths,candidate_files:before.candidate_files+73};
 const candidate={commit:null,tree:"a47d7340e6a84ed54c8eade736556821c6c436a1"};
 p.status="INERT_MAIN21_MAIN22_C35_APPEND_ONLY_ACCOUNTING_SOURCE_PENDING_ACTUAL_ADOPTION";
 p.candidate=candidate;p.counts=current;p.parts.push(c);
 p.current_main21_main22_append={
  schema:"p196.accounting.main21-main22.current-append.v1",author:"/root/prior_migration_review",
  predecessor_plan:old.plan.identity,predecessor_DATA:old["input-data"].identity,predecessor_fit:old.fit.identity,predecessor_component34:old.component.identity,
  source_manifest:s,source_packet:load("main21-22:packet-hosted").identity,source_index:load("main21-22:index-hosted").identity,
  source_overlay:load("main21-22:overlay-hosted").identity,complete_source_correspondence:load("main21-22:correspondence-hosted").identity,
  prospective_candidate:candidate,required_parent_order:["ae68157994121046e1faf9b41e63f75a052850cc","cf12cdd87c210cee7f9439e8580b4aa20447c9d6"],
  actual_candidate:null,actual_physical_Root_adoption:null,actual_physical_independent_review:null,independent_SOURCE_review:null,
  component_slot:35,component_name:"C35-main21-main22-trace-monitor-refinements",component_part:c,
  preserved_prior_parts:31,preserved_prior_components:32,preserved_prior_rows:18011,
  added_operations:75,additions:73,replacements:2,deletions:0,current_executable_components:33,current_executable_rows:18086,
  reserved_native31:{actual:null,preserved:true},reserved_docs32:{actual:null,preserved:true},
  final_component_order:"C1..C30, native C31, documentation C32, exact C33, exact C34, exact C35; no reserved slot is populated or renumbered.",
  exact_count_derivation:{base:before,delta:{change_records:75,distinct_changed_paths:73,additions:73,replacement_operations:2,net_modified_paths:0,candidate_files:73},current,reason:"The two replacement paths are exact prior C34 additions relative to the original source cut; all73 new destinations are absent in the complete accepted project context. Current counts are finite derived proposal counts, not final census results."},
  source_origin_route:{...load("main21-22:C35-built").summary,complete_byte_coordinate_proof:load("main21-22:C35-byteproof-hosted").identity},
  operation_after_bytes:1955429,net_payload_bytes:1766823,new_canonical_lean_modules:0,new_registry_files:0,new_endpoints:0,
  active_context_rule:"Top-level candidate/counts/parts and this current_main21_main22_append describe the proposed C35 input. The null candidate commit intentionally blocks instantiation pending genuine physical adoption. All earlier component/source/approval/count metadata remain literal historical evidence.",
  worker_route_rule:"The prior selected64/256 account-and-render worker remains a literal proposed route only. Root must separately bind the current accepted capture/retention successor, physical adoption, native31/docs32, final INPUT, final output fit and authority. No execution is issued by this append.",
  authoritative_backlog:"docs/OPEN_PROBLEMS.md#authoritative-obligation-table",
  final_candidate:null,final_counts:null,actual_final_native:null,actual_final_accounting:null,actual_generated_map_identity:null,actual_generated_map_fit:null,actual_control:null,actual_authority:null,actual_runtime:null,
  qualification:"Original computational and conditional-template reports remain historical; frozen C_full native roots are unchanged. Generated catalog changes stay deferred. No original Action, compiler, replay or mathematical acceptance is inferred."
 };
 const allowed=new Set(["status","candidate","counts","parts","current_main21_main22_append"]);const checks=[];
 for(const [k,v] of Object.entries(old.plan.value))if(!allowed.has(k))checks.push({label:"literal predecessor plan field "+k,ok:U.canonical(v)===U.canonical(p[k])});
 checks.push({label:"all31 predecessor part descriptors exact ordered prefix",ok:U.canonical(p.parts.slice(0,-1))===U.canonical(old.plan.value.parts)});
 checks.push({label:"only new component35 descriptor appended",ok:p.parts.length===32&&p.parts.at(-1).git_blob===c.git_blob});
 checks.push({label:"exact derived C35 counts",ok:current.change_records===18086&&current.candidate_files===36613&&current.additions===17727&&current.replacement_operations===359&&current.distinct_changed_paths===18051});
 if(checks.some(x=>!x.ok))throw Error("C35 plan preservation");return {plan:p,checks};
};