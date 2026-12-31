function checkNative61AuditRenewal(I,H){
 const checks=[];const c=(name,ok)=>checks.push({name,ok:!!ok});
 const copy=x=>JSON.parse(JSON.stringify(x));
 const names=I.naming.subjects.filter(s=>I.after.selection.subjects.some(t=>t.module===s.module&&t.source.git_blob===s.source.git_blob));
 c("Exactly two naming subjects in the selected cohort",names.length===2);
 for(const role of ["bundle","inventory","admission","selection"]){
  const expected=copy(I.before[role]);
  if(role==="bundle"||role==="inventory"||role==="selection"){
   const list=role==="bundle"?expected.sources:expected.subjects;
   for(const n of names){const target=list.find(s=>s.module===n.module);
    c(role+" old private display name "+n.module,target.audits[0]===n.audits[0].declaration_name);
    target.audits[0]=n.audits[0].expected_printed_name;
   }
  }
  if(role==="inventory")expected.source_bundle=I.pins.after.bundle;
  if(role==="admission"){expected.inventory=I.pins.after.inventory;expected.sources=I.pins.after.bundle;}
  if(role==="selection"){expected.candidate_inventory=I.pins.after.inventory;expected.source_selection_authority=I.pins.after.admission;}
  c(role+" exact reconstructed metadata",H.equal(expected,I.after[role]));
  c(role+" exact serialized successor",JSON.stringify(expected,null,2)+"\n"===I.raw.after[role]);
  c(role+" old full identity",H.equal(H.textPin(I.raw.before[role]),I.pins.before[role]));
  c(role+" new full identity",H.equal(H.textPin(I.raw.after[role]),I.pins.after[role]));
 }
 for(let i=0;i<76;i++){
  const old=I.before.selection.subjects[i],now=I.after.selection.subjects[i],src=I.after.bundle.sources[i];
  c("Source/order "+i,old.module===now.module&&H.equal(old.source,now.source)&&now.module===src.module);
  c("Imports/options/commands "+i,H.equal(old.imports,now.imports)&&H.equal(old.options,now.options)&&H.equal(old.literal_ordered_audits,now.literal_ordered_audits));
  c("Full source bytes "+i,I.before.bundle.sources[i].full_source===src.full_source&&H.equal(H.textPin(src.full_source),now.source));
  c("Inventory audit consistency "+i,H.equal(now.audits,I.after.inventory.subjects[i].audits)&&H.equal(now.audits,src.audits));
  if(i!==64&&i!==72)c("Unchanged ordered audit labels "+i,H.equal(old.audits,now.audits));
 }
 for(const n of names){const s=I.after.selection.subjects.find(x=>x.module===n.module);c("Whole output order "+n.module,H.equal(s.audits,n.audits.map(a=>a.expected_printed_name)));c("Whole literal order "+n.module,H.equal(s.literal_ordered_audits,n.audits.map(a=>a.command)));}
 c("76 exact subjects",I.after.selection.subjects.length===76&&I.after.bundle.sources.length===76);
 c("545 exact audits",I.after.selection.subjects.reduce((n,s)=>n+s.audits.length,0)===545);
 c("1065051 exact source bytes",I.after.selection.subjects.reduce((n,s)=>n+s.source.bytes,0)===1065051);
 c("1053 accepted registry unchanged",H.equal(I.before.selection.accepted_provider_registry,I.after.selection.accepted_provider_registry)&&I.after.selection.accepted_provider_count===1053);
 c("732 consumed identity binding unchanged",H.equal(I.before.selection.cumulative_consumption,I.after.selection.cumulative_consumption));
 return {schema:"P196_NATIVE61_ROOT_AUDIT_RENEWAL_CHECKS_V1",checks,findings:checks.filter(x=>!x.ok),count:checks.length,execution:{compiler:0,source:0,provider:0,controller:0,certificate:0}};
}
