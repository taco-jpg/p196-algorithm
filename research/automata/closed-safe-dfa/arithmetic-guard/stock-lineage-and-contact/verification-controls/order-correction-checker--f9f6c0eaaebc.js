function checkGuard35OrderCorrection(input,read,identity){
 const checks=[],norm=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(norm):Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])]))):v,same=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),pin=p=>p?{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}:null,ck=(id,ok)=>checks.push({id,ok:!!ok}),doc=p=>JSON.parse(read(p.git_blob));
 const d=doc(input.correction),oldInterface=doc(input.old_interface),currentInterface=doc(input.interface);
 const before='consumed["excluded_source_ids"]==sorted(previous["excluded_source_ids"]+\n            [r["source"]["git_blob"] for r in entered])',after='consumed["excluded_source_ids"]==previous["excluded_source_ids"]+\n            [r["source"]["git_blob"] for r in entered]';
 ck("correction.finding",same(pin(d.finding),pin(input.finding)));
 ck("correction.exact_three_code_rows",same(d.code.map(x=>x.name),["validate","controller","workflow"]));
 for(const row of d.code){
  ck(row.name+".one_region",row.regions.length===1);
  ck(row.name+".before_readback",read(row.before.git_blob)===row.before_utf8&&same(identity(row.before_utf8),pin(row.before)));
  ck(row.name+".after_readback",read(row.after.git_blob)===row.after_utf8&&same(identity(row.after_utf8),pin(row.after)));
  let a=row.before_utf8;
  for(const r of row.regions){ck(row.name+".region_exact",a.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before&&a.split(r.before).length===2);a=a.slice(0,r.start_utf16)+r.after+a.slice(r.start_utf16+r.before.length);}
  ck(row.name+".complete_forward",a===row.after_utf8);
  let b=row.after_utf8;
  for(const r of [...row.regions].reverse()){ck(row.name+".reverse_region",b.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);b=b.slice(0,r.start_utf16)+r.before+b.slice(r.start_utf16+r.after.length);}
  ck(row.name+".complete_reverse",b===row.before_utf8);
  if(row.name!=="workflow")ck(row.name+".sole_order_predicate",row.regions[0].before===before&&row.regions[0].after===after);
  else ck("workflow.sole_controller_pin",row.regions[0].before===JSON.stringify(pin(input.old_controller))&&row.regions[0].after===JSON.stringify(pin(input.controller)));
 }
 for(const [key,p] of Object.entries(input.unchanged))ck("unchanged."+key,same(pin(d.unchanged[key]),pin(p))&&same(identity(read(p.git_blob)),pin(p)));
 ck("current.controller_predicate",read(input.controller.git_blob).includes(after)&&!read(input.controller.git_blob).includes(before));
 ck("current.validate_predicate",read(input.validate.git_blob).includes(after)&&!read(input.validate.git_blob).includes(before));
 ck("current.authority_literal",same(currentInterface.artifacts.authority,oldInterface.artifacts.authority));
 for(const key of ["manifest","selection","bundle","types","graph","owner","main","finalizer","main_inverse","finalizer_inverse","data_inverse","data_inverse_codec"])ck("interface.unchanged."+key,same(currentInterface.artifacts[key],oldInterface.artifacts[key]));
 for(const key of ["counts","source_order","root_independent_target_binding","root_current77_qualification","saved58","actual34","actual_result_contract","source_qualifications","unchanged_sections","activation_publisher"])ck("interface.scope."+key,same(currentInterface[key],oldInterface[key]));
 for(const key of ["controller","workflow","validate"])ck("interface.current."+key,same(currentInterface.artifacts[key],input[key]));
 for(const [key,p]of Object.entries(input.parent_inverses)){
  const x=doc(p);let forward=x.before_utf8,valid=true;
  for(const r of x.regions){if(forward.slice(r.start_utf16,r.start_utf16+r.before.length)!==r.before)valid=false;forward=forward.slice(0,r.start_utf16)+r.after+forward.slice(r.start_utf16+r.before.length);}
  ck(key+".full_parent_forward",valid&&forward===x.after_utf8);
  let reverse=x.after_utf8;valid=true;
  for(const r of [...x.regions].reverse()){if(reverse.slice(r.start_utf16,r.start_utf16+r.after.length)!==r.after)valid=false;reverse=reverse.slice(0,r.start_utf16)+r.before+reverse.slice(r.start_utf16+r.after.length);}
  ck(key+".full_parent_reverse",valid&&reverse===x.before_utf8);
  ck(key+".before_identity",same(identity(x.before_utf8),pin(x.before)));
  ck(key+".after_identity",same(identity(x.after_utf8),pin(x.after))&&same(x.after,input[key]));
  ck(key+".current_full_read",read(input[key].git_blob)===x.after_utf8);
 }
 const context=doc(input.unchanged.current960),previous=doc(input.prior955),entered=context.entered_guard34.map(x=>x.source.git_blob);
 ck("context.exact_append",same(context.excluded_source_ids,[...previous.excluded_source_ids,...entered]));
 ck("context.old_sorted_false",!same(context.excluded_source_ids,[...previous.excluded_source_ids,...entered].sort()));
 ck("context.counts",previous.excluded_source_ids.length===955&&entered.length===5&&context.excluded_source_ids.length===960&&new Set(context.excluded_source_ids).size===960);
 const last=input.old_frozen_controller,now=input.frozen_controller;
 ck("frozen.controller_only_predicate",read(last.git_blob).replace(before,after)===read(now.git_blob));
 ck("frozen.workflow_only_controller_pin",read(input.old_frozen_workflow.git_blob).replace(JSON.stringify(pin(last)),JSON.stringify(pin(now)))===read(input.frozen_workflow.git_blob));
 ck("frozen.authority_unchanged",same(input.old_frozen_authority,input.frozen_authority));
 return{schema:"P196_GUARD35_DISTINCT_ORDER_CORRECTION_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),execution:{source:0,controller:0,helper:0,workflow:0,publisher:0,original_endpoint:0,ref:0}};
}
