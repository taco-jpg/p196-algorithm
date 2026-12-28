function buildGeneric17ZeroProgramsSource02(input,cfg,newSource,newInventory){
 const hash=eval("("+load("p196_hash_utf8_function")+")"),git=eval("("+load("n34:GIT_BLOB_SHA1_SOURCE")+")"),old=input.config,programs={},checks=[];
 const statusOld="BOUND_EXACT_REMAINING29_AFTER_PROFILE_SOURCE02_CALLER",statusNew="BOUND_EXACT_REMAINING29_GENERIC_SEVENTEEN_ZERO_SOURCE02_CALLER";
 for(const role of Object.keys(input.programs)){
  const baseline=input.programs[role].current,base=baseline.text;let text=base;const edits=[];
  const replace=(before,after,label)=>{if(before===after)return;let from=0;for(;;){const index=text.indexOf(before,from);if(index<0)break;edits.push({index,old:before,new:after,label});text=text.slice(0,index)+after+text.slice(index+before.length);from=index+after.length;}};
  replace(old.package,cfg.package,"fresh_package");
  replace(old.output_prefix,cfg.output_prefix,"fresh_output_branch_report_identity");
  replace(old.guard,cfg.guard,"fresh_native_guard");
  replace(old.copy_operation_id,cfg.copy_operation_id,"fresh_dual_operation");
  replace(old.adjacent_copy_operation_id,cfg.adjacent_copy_operation_id,"fresh_adjacent_operation");
  replace(statusOld,statusNew,"fresh_exact_caller_envelope_status");
  replace("remaining29 after profile source02","remaining29 generic seventeen zero source02","current_report_commit_label");
  if(role==="gate")replace("f6f09fd56326b41ce9e71e640a003e7afd4fccdd90b7659bb29bc018aac0c50a",newSource.sha256,"exact_repaired_first_source_sha256");
  if(role==="publication_helper"||role==="publication_preflight")replace("cf5bd4875be519f4fc7aa62088b607f11233420b",newInventory.blob,"actual_current_source_inventory_blob");
  if(role==="wrapper"){
   replace(input.programs.selected_hosted_helper.current.pin.sha256,programs.selected_hosted_helper.current.pin.sha256,"actual_current_dual_helper_sha256");
   replace(input.programs.selected_adjacent_helper.current.pin.sha256,programs.selected_adjacent_helper.current.pin.sha256,"actual_current_adjacent_helper_sha256");
  }
  if(programs.publication_helper)replace(input.programs.publication_helper.current.pin.sha256,programs.publication_helper.current.pin.sha256,"actual_current_publication_helper_sha256");
  const path=baseline.pin.path.replace(old.package,cfg.package),pin={blob:git(text),...hash(text),path};
  let f=base;for(const e of edits){if(f.slice(e.index,e.index+e.old.length)!==e.old)throw Error("Forward slice "+role);f=f.slice(0,e.index)+e.new+f.slice(e.index+e.old.length);}
  let b=text;for(const e of edits.slice().reverse()){if(b.slice(e.index,e.index+e.new.length)!==e.new)throw Error("Inverse slice "+role);b=b.slice(0,e.index)+e.old+b.slice(e.index+e.new.length);}
  if(f!==text||b!==base||hash(base).sha256!==baseline.pin.sha256||git(base)!==baseline.pin.blob)throw Error("Whole identity "+role);
  programs[role]={baseline,current:{pin,text},delta:{body:{schema:"p196.exact-text-forward-inverse-delta.v1",name:"REMAINING29_GENERIC17ZERO_SOURCE02_"+role.toUpperCase(),baseline:baseline.pin,current:pin,index_unit:"UTF-16 code units; each edit index is relative to the sequential forward state",edits,forward_exact:true,inverse_exact:true}}};
  checks.push({role,baseline_exact:true,current_exact:true,forward_exact:true,inverse_exact:true,regions:edits.length});
 }
 return{programs,checks};
}