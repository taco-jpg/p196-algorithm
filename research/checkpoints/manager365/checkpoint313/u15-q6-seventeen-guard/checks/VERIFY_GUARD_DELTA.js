function verifyGuard(I,H,Scanner){
 const checks=[]; const add=(id,pass,detail)=>checks.push({id,pass:!!pass,detail});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 add("original_source_identity",same(H.ident(I.original),I.inverse.original),I.inverse.original);
 add("selected_source_identity",same(H.ident(I.selected),I.inverse.selected),I.inverse.selected);
 add("span_count",I.inverse.spans.length===13,13);
 let forward=I.original;
 for(const e of I.inverse.spans){
  add("span_"+e.id+"_unique_original",I.original.split(e.before).length===2&&I.original.indexOf(e.before)===e.original_offset,e.original_line);
  add("span_"+e.id+"_guard_only",e.after===e.before.replace(/; decide$/," <;> decide").replace(/\n    decide$/," <;> decide"),e.owner);
  if(forward.split(e.before).length!==2)throw Error("forward "+e.id);
  forward=forward.replace(e.before,e.after);
 }
 add("whole_forward",forward===I.selected,null);
 let reverse=I.selected;
 for(const e of [...I.inverse.spans].reverse()){
  add("span_"+e.id+"_unique_selected",I.selected.split(e.after).length===2&&I.selected.indexOf(e.after)===e.selected_offset,e.selected_line);
  if(reverse.split(e.after).length!==2)throw Error("reverse "+e.id);
  reverse=reverse.replace(e.after,e.before);
 }
 add("whole_inverse",reverse===I.original,null);
 const before=Scanner.scan(I.original),after=Scanner.scan(I.selected);
 add("declaration_order",same(before.map(x=>[x.kind,x.name,x.private]),after.map(x=>[x.kind,x.name,x.private])),after.length);
 for(let i=0;i<before.length;i++){
  const a=before[i],b=after[i];
  add("header_"+a.name,a.header===b.header&&same(a.args,b.args),a.arity);
  if(a.kind==="def")add("definition_body_"+a.name,a.body===b.body,null);
  else add("proof_scope_"+a.name,a.body===b.body||["initial_hp_ports","eight_fifteen_seventeen_ports"].includes(a.name),null);
 }
 for(const regex of [/^import .+$/gm,/^set_option .+$/gm,/^#print axioms .+$/gm,/^namespace .+$/gm,/^end .+$/gm])
  add("control_surface_"+String(regex),same(I.original.match(regex),I.selected.match(regex)),null);
 add("unchanged_actual",same(H.ident(I.actual),I.inverse.unchanged_actual),I.inverse.unchanged_actual);
 for(const [name,body]of Object.entries(I.audits))
  add("unchanged_audit_"+name,same(H.ident(body),I.inverse.unchanged_audits[name]),I.inverse.unchanged_audits[name]);
 for(const group of ["public","private_helpers"]){
  for(const entry of I.newAPI[group]){
   const old=I.oldAPI[group].find(x=>x.name===entry.name);
   add("api_type_"+entry.name,old.header===entry.header&&old.type===entry.type&&old.binders===entry.binders&&same(old.args,entry.args),entry.arity);
   const source=entry.owner.git_blob===I.inverse.selected.git_blob?I.selected:I.actual;
   add("api_body_"+entry.name,source.slice(entry.offset,entry.end).trim()===entry.declaration&&entry.declaration.endsWith(entry.body),entry.owner.git_blob);
  }
 }
 const hp=I.newAPI.private_helpers.find(x=>x.name==="initial_hp_ports");
 add("helper_donor_qualification",!hp.exact_donor&&hp.donor_provenance.guard_span_ids.join(",")==="1,2,3,4,5,6,7",hp.donor_provenance.source);
 add("public_inventory",I.newAPI.public.length===6&&I.newAPI.public.reduce((s,x)=>s+x.arity,0)===57&&I.newAPI.public.filter(x=>x.kind==="def").length===3,I.newAPI.inventory);
 add("audit_inventory_unchanged",same(I.oldAPI.inventory,I.newAPI.inventory),I.newAPI.inventory);
 return {schema:"guard-correction-checks-v1",classification:"EXECUTED_JAVASCRIPT_TEXT_DATA_CHECKS_ONLY",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,native_runs:0};
}
return verifyGuard;