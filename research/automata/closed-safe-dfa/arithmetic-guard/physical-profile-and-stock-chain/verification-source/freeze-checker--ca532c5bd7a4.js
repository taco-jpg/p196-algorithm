function reviewGuard24Freeze(input,H){
 const checks=[];const eq=(id,a,b)=>checks.push({id,pass:H.equal(a,b)});
 const inv=JSON.parse(input.freeze_inverse.raw),iface=JSON.parse(input.interface.raw);
 eq("five_declared_operations",inv.operations,iface.root_freeze_fields);eq("three_frozen_files",inv.files.length,3);
 for(const f of inv.files){
  const old=input[f.kind],cur=input["frozen_"+f.kind];
  eq(f.kind+":before_identity",H.textPin(old.raw),old.pin);eq(f.kind+":after_identity",H.textPin(cur.raw),cur.pin);
  eq(f.kind+":inverse_before_pin",f.before,old.pin);eq(f.kind+":inverse_after_pin",f.after,cur.pin);
  eq(f.kind+":whole_before",f.whole_before,old.raw);eq(f.kind+":whole_after",f.whole_after,cur.raw);
  let expected=old.raw;
  if(f.kind==="authority"){
   expected=expected.replace('"status": "DISABLED_AWAITING_ROOT_FREEZE"','"status": "ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"').replace('"execution_authorized": false','"execution_authorized": true');
  }else if(f.kind==="controller"){
   expected=expected.replace('PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"','PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"');
   expected=expected.replace(/^AUTHORITY_PIN=.*$/m,"AUTHORITY_PIN="+JSON.stringify(input.frozen_authority.pin));
  }else if(f.kind==="workflow"){
   expected=expected.replace(/^(\s*)CONTROLLER_PIN=.*$/m,(_,space)=>space+"CONTROLLER_PIN="+JSON.stringify(input.frozen_controller.pin));
  }else throw Error("Unexpected freeze file");
  eq(f.kind+":only_prescribed_fields_forward",expected,cur.raw);
  let reverse=cur.raw;
  if(f.kind==="authority")reverse=reverse.replace('"status": "ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"','"status": "DISABLED_AWAITING_ROOT_FREEZE"').replace('"execution_authorized": true','"execution_authorized": false');
  else if(f.kind==="controller")reverse=reverse.replace('PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"','PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"').replace(/^AUTHORITY_PIN=.*$/m,"AUTHORITY_PIN="+JSON.stringify(input.authority.pin));
  else reverse=reverse.replace(/^(\s*)CONTROLLER_PIN=.*$/m,(_,space)=>space+"CONTROLLER_PIN="+JSON.stringify(input.controller.pin));
  eq(f.kind+":whole_inverse",reverse,old.raw);
 }
 const a=JSON.parse(input.frozen_authority.raw),old=JSON.parse(input.authority.raw);
 eq("manifest_literal",a.manifest,old.manifest);eq("selection_literal",a.selection,old.selection);eq("counts_literal",a.counts,old.counts);
 return{schema:"P196_GUARD24_BOUNDED_ROOT_FREEZE_CHECKS_V1",comparisons:checks.length,passed:checks.filter(x=>x.pass).length,findings:checks.filter(x=>!x.pass),checks,subject_execution:0};
}
