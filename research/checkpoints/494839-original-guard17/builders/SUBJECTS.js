function buildGuard17Subjects(){
 const I=Function(load("io")+";return{H};")(),H=I.H(),clone=x=>JSON.parse(JSON.stringify(x));
 const targets=[],newModules=[],sourceRows=[],driverTexts=[];
 const keys=["nine","headboundary","headone","a9"];
 for(let i=0;i<keys.length;i++){
  const key=keys[i],a=load("guard17_"+key+"_api_data"),p=load("guard17_"+key+"_peer_data");
  const module=a.subject.module,source=a.subject.source,raw=a.subject.source_text||a.source_text;
  const d=a.imported_type_driver||a.public_type_audit,driverRaw=d.source_text;
  const decls=a.public_types||a.public_contracts||a.own_declarations.filter(x=>!x.private);
  const computed=H.textPin(raw),driverComputed=H.textPin(driverRaw);
  for(const f of ["git_blob","bytes","sha256"])if(computed[f]!==source[f]||driverComputed[f]!==d.source[f])throw Error(key+" text identity "+f);
  const peerSourcePath=key==="headone"?["subject","source"]:["source"];
  if(!H.equal(peerSourcePath.reduce((o,k)=>o[k],p),source)||!H.equal(p.driver,d.source))throw Error(key+" peer identity");
  const namespace=d.module||/^namespace\s+(\S+)/m.exec(driverRaw)[1];
  const descriptor={module:namespace,relative_source:namespace.replaceAll(".","/")+".lean",source:clone(d.source),audits:clone(a.ordered_audits),public_type_count:decls.length,literal_ordered_audits:driverRaw.split("\n").filter(x=>x.startsWith("#print axioms "))};
  const target={index:i,new_subject_index:i,module,relative_source:module.replaceAll(".","/")+".lean",source:clone(source),role:"new_guard_source",partition:"new_original_target_source",status:"FRESH_NEW_SOURCE_UNCOMPILED",imports:Array.from(raw.matchAll(/^import\s+(\S+)$/gm),m=>m[1]),options:raw.split("\n").filter(x=>x.startsWith("set_option ")),literal_ordered_audits:raw.split("\n").filter(x=>x.startsWith("#print axioms ")),audits:clone(a.ordered_audits),public_type_audit:descriptor,public_type_count:decls.length,author_api:load("guard17_"+key+"_api_pin"),independent_peer:load("guard17_"+key+"_peer_pin"),source_authority_binding:{api_source_path:["subject","source"],peer_source_path:peerSourcePath,peer_status:p.status},driver_authority:{independent_peer:load("guard17_"+key+"_peer_pin"),peer_driver_path:["driver"],peer_status:p.status},evidence_kind:"LEAN_THEOREM_AND_DEFINITION_SOURCE"};
  if(key==="headone")target.source_authority_binding.metadata_qualification=load("guard17_headone_qualification_pin");
  const starts=Array.from(driverRaw.matchAll(/^example\b/gm),m=>m.index);
  if(starts.length!==decls.length)throw Error(key+" example count");
  const rows=decls.map((decl,j)=>{
   const tail=driverRaw.slice(starts[j],starts[j+1]??driverRaw.length),end=tail.indexOf("\nend");
   const example=(end<0?tail:tail.slice(0,end)).trimEnd()+"\n",header=decl.full_header||decl.header;
   const name=decl.qualified_name||decl.full_name||module+"."+decl.name;
   if(!example.includes(name))throw Error("Driver name "+name);
   return{module,name,kind:decl.kind,full_type:decl.full_type||header,driver_full_type:decl.full_type||header,complete_type_header:header,full_type_representation:decl.full_type?"EXPLICIT_COMPLETE_TYPE":"COMPLETE_SOURCE_BINDERS_AND_RESULT",source_start_utf16:decl.source_start_utf16??decl.source_utf16_start??decl.start_utf16,example,author_declaration:clone(decl)};
  });
  targets.push(target);newModules.push({module,source:clone(source),rows});sourceRows.push({module,source:clone(source),role:"new_guard_source",full_source:raw});driverTexts.push({module:namespace,source:clone(d.source),full_source:driverRaw});
 }
 if(targets.reduce((s,x)=>s+x.source.bytes,0)!==43094||targets.reduce((s,x)=>s+x.audits.length,0)!==47||newModules.reduce((s,x)=>s+x.rows.length,0)!==61)throw Error("Fixed intake totals");
 const types=clone(load("guard16_types_data"));
 types.schema="P196_ORIGINAL_GUARD17_PUBLIC_TYPE_CONTRACTS_V1";
 types.prior_guard16_passed_modules=[0,2,3,4,5].map(i=>clone(load("guard16_types_data").new_modules[i]));
 types.new_modules=newModules;types.drivers=targets.map(t=>t.public_type_audit);
 Object.assign(types.counts,{current_public_types:61,prior_passed_public_types:520,current_drivers:4,new_source_public_types:61,new_source_drivers:4,prior_guard16_passed_types:53});
 types.scope="Retain all520 prior passed public types with exact original receipts, without reexecution. Four fresh proof sources have61 complete imported-type examples. Copy59 qualified original objects; no held audit, proof reentry, provider recompilation, or new #eval.";
 const bundle={schema:"P196_ORIGINAL_GUARD17_COMPLETE_SOURCE_BUNDLE_V1",status:"EXACT_FOUR_SOURCE_BYTES_DISABLED_PENDING_ROOT_FREEZE",rows:sourceRows,source_byte_total:43094,source_execution:0};
 store("guard17_targets",targets);store("guard17_current_type_modules",newModules);store("guard17_source_rows",sourceRows);store("guard17_driver_texts",driverTexts);store("guard17_types_data",types);store("guard17_source_bundle_data",bundle);
 return{targets:targets.map(x=>({module:x.module,source:x.source,types:x.public_type_count,audits:x.audits.length})),types:H.textPin(JSON.stringify(types,null,2)+"\n"),bundle:H.textPin(JSON.stringify(bundle,null,2)+"\n")};
}