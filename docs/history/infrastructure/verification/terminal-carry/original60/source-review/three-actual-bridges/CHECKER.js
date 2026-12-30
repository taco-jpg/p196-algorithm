function checkActual3(api,inverse,registry,consumption,canonical,overlay,pins,H){
 const checks=[],findings=[],eq=H.equal;
 const pinEq=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 function ck(name,ok){const r={name,pass:!!ok};checks.push(r);if(!ok)findings.push(r);}
 const current=new Map(api.whole_sources.map(s=>[s.module,s]));
 const original=new Map(api.original_sources.map(s=>[s.module,s]));
 const reg=new Map(registry.map(s=>[s.module,s]));
 const subj=new Map(api.subjects.map(s=>[s.module,s]));
 const consumed=new Set(consumption.consumed_source_ids);
 ck("three subjects",api.subjects.length===3);
 ck("51 whole sources",current.size===51&&api.whole_sources.length===51);
 ck("three exact original bodies",original.size===3);
 ck("current registry1038",registry.length===1038&&pinEq(overlay.registry,pins.registry));
 ck("current consumption710",consumed.size===710&&consumption.count===710&&pinEq(overlay.consumption,pins.consumption));
 for(const s of api.whole_sources){
   ck("whole-source identity "+s.module,pinEq(H.textPin(s.full_source),s.source));
   const imports=[...s.full_source.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
   ck("whole-source imports "+s.module,eq(imports,s.imports));
   if(!subj.has(s.module))ck("accepted whole-source identity "+s.module,pinEq(reg.get(s.module)?.source,s.source));
 }
 for(const s of api.original_sources)ck("original-source identity "+s.module,pinEq(H.textPin(s.full_source),s.source));
 const declSets=[["own",api.own_declarations,current],["original",api.original_declarations,original],["retained",api.retained_defining_contracts,current],["selected",api.selected_defining_contracts,current]];
 for(const [kind,ds,sourceMap] of declSets)for(const d of ds){
   const s=sourceMap.get(d.module),key=kind+" "+d.module+" "+d.qualified_name;
   ck("declaration source "+key,!!s&&pinEq(s.source,d.source));
   ck("declaration exact embedding "+key,!!s&&s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
   ck("declaration body identity "+key,pinEq(H.textPin(d.full_declaration),d.declaration_identity));
   ck("declaration full header "+key,d.full_declaration.startsWith(d.full_type));
 }
 const olds=new Map(api.original_declarations.map(d=>[d.module+"\n"+d.qualified_name,d]));
 const changed=[];
 for(const d of api.own_declarations){
  const o=olds.get(d.module+"\n"+d.qualified_name);
  ck("preserved declaration header "+d.qualified_name,!!o&&d.kind===o.kind&&d.visibility===o.visibility&&d.full_type===o.full_type);
  if(o&&o.full_declaration!==d.full_declaration)changed.push(d.qualified_name);
 }
 ck("40 preserved headers",api.own_declarations.length===40&&api.original_declarations.length===40);
 ck("five changed bodies",changed.length===5);
 ck("35 unchanged declarations",api.own_declarations.length-changed.length===35);
 ck("changed-body exact scope",eq(changed.slice().sort(),api.source_delta.flatMap(x=>x.changed_proof_bodies).sort()));
 let edits=0;
 for(const row of inverse.repair_rows){
  const s=subj.get(row.module),cur=current.get(row.module),old=original.get(row.module);
  ck("inverse old source "+row.index,!!old&&row.old_full_source===old.full_source&&pinEq(row.old_source,old.source));
  ck("inverse current source "+row.index,!!cur&&row.new_full_source===cur.full_source&&pinEq(row.new_source,cur.source)&&pinEq(s.source,cur.source));
  let forward=row.old_full_source;
  for(const [i,op] of row.operations.entries()){
   ck("forward edit exact "+row.index+":"+i,forward.slice(op.offset_utf16,op.offset_utf16+op.before.length)===op.before);
   forward=forward.slice(0,op.offset_utf16)+op.after+forward.slice(op.offset_utf16+op.before.length);edits++;
  }
  ck("forward restored exact current "+row.index,forward===row.new_full_source);
  let backward=row.new_full_source;
  for(const [i,op] of row.operations.map((x,i)=>[i,x]).reverse()){
   ck("inverse edit exact "+row.index+":"+i,backward.slice(op.offset_utf16,op.offset_utf16+op.after.length)===op.after);
   backward=backward.slice(0,op.offset_utf16)+op.before+backward.slice(op.offset_utf16+op.after.length);
  }
  ck("inverse restored exact original "+row.index,backward===row.old_full_source);
  const disp=canonical.dispositions.find(x=>x.index===row.index);
  ck("original rejected consumed "+row.index,!!disp&&disp.raw_status==="REJECTED"&&disp.invocations===1&&pinEq(disp.source,row.old_source)&&consumed.has(row.old_source.git_blob));
  ck("new source not consumed "+row.index,!consumed.has(row.new_source.git_blob)&&!reg.has(row.module));
  for(const [k,file] of [["receipt","RECEIPT.json"],["consumed","SOURCE_CONSUMED.json"],["stdout","STDOUT.txt"],["stderr","STDERR.txt"]]){
   ck("original evidence identity "+row.index+":"+k,pinEq(H.textPin(row[k].raw),row[k].pin)&&pinEq(row[k].pin,disp?.files?.[file]));
  }
  const c=cur.full_source,o=old.full_source;
  const audits=t=>[...t.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>"#print axioms "+m[1]);
  const options=t=>[...t.matchAll(/^set_option [^\n]+$/gm)].map(m=>m[0]);
  ck("unchanged audit sequence "+row.index,eq(audits(c),audits(o))&&eq(audits(c),s.literal_ordered_audits));
  ck("unchanged options "+row.index,eq(options(c),options(o))&&eq(options(c),s.options));
  ck("unchanged imports "+row.index,eq(cur.imports,old.imports)&&eq(cur.imports,s.imports));
  ck("no source proof escapes "+row.index,!/\b(sorry|admit|sorryAx|native_decide|unsafe)\b|^\s*axiom\s/m.test(c));
  ck("unchanged original limits "+row.index,eq(row.receipt.data.limits,{address_space_bytes:6442450944,jobs:1,timeout_seconds:1200}));
 }
 ck("11 proof-region edits",edits===11);
 ck("16 ordered audit targets",api.subjects.reduce((n,s)=>n+s.audits.length,0)===16);
 const allModules=new Map([...reg,...subj]),visited=new Set(),edges=[];
 function visit(m){
  if(visited.has(m))return;visited.add(m);
  const s=allModules.get(m);ck("closure module "+m,!!s);if(!s)return;
  for(const dep of s.imports){edges.push([m,dep]);if(dep.startsWith("P196."))visit(dep);}
 }
 for(const s of api.subjects)visit(s.module);
 ck("347 project modules",visited.size===347);
 ck("344 accepted dependencies",Array.from(visited).filter(m=>reg.has(m)).length===344);
 for(const b of api.private_helper_bindings){
  const u=current.get(b.use_module),d=current.get(b.defining_module),t=current.get(b.target_module),key=b.use_module+" "+b.local_alias;
  ck("private alias use "+key,!!u&&pinEq(u.source,b.use_source)&&u.full_source.includes(b.full_local_binding));
  ck("private alias elaborator "+key,!!d&&pinEq(d.source,b.defining_source)&&d.full_source.includes(b.full_elaborator));
  ck("private alias target "+key,!!t&&pinEq(t.source,b.target_source)&&t.full_source.includes(b.target_declaration.full_declaration));
  ck("private target name "+key,b.target_declaration.visibility==="private"&&b.full_elaborator.includes(String.fromCharCode(96)+b.target_module)&&b.full_elaborator.includes(String.fromCharCode(96)+b.target_declaration.qualified_name));
  for(const [label,route] of [["import",b.import_route],["target",b.target_route]]){
   ck("private "+label+" route endpoint "+key,route[0]===(label==="import"?b.use_module:b.defining_module)&&route[route.length-1]===(label==="import"?b.defining_module:b.target_module));
   for(let i=0;i+1<route.length;i++)ck("private "+label+" route edge "+key+":"+i,allModules.get(route[i])?.imports.includes(route[i+1]));
  }
 }
 ck("nine private-helper bindings",api.private_helper_bindings.length===9);
 ck("API current overlay literal",eq(api.current_qualification_body,overlay)&&pinEq(api.current_qualification_overlay,pins.overlay));
 return {schema:"P196_ROOT_ACTUAL3_INDEPENDENT_CHECKS_V1",checks,check_count:checks.length,findings,details:{changed_bodies:changed,project_modules:visited.size,accepted_dependencies:visited.size-3,project_edges:edges.filter(e=>e[1].startsWith("P196.")).length,sdk_edges:edges.filter(e=>!e[1].startsWith("P196.")).length,edits,audits:16}};
}
