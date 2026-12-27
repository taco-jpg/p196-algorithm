(function(input,G,P){
const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const c=(name,ok,detail)=>{checks.push({name,status:ok?"PASS":"FAIL",detail});if(!ok)throw Error(name);};
const {files,api,dependencies:d}=input;
for(const[role,f]of Object.entries(files))c("complete file "+role,eq(G.textPin(f.text),f.pin),f.pin);
const norm=x=>({...x,type_end_utf16:x.start_utf16+x.header.length});
function span(x,f,n){c(n+" complete header",f.text.slice(x.start_utf16,x.type_end_utf16)===x.header&&eq(G.textPin(x.header),x.header_pin),x.header_pin);c(n+" complete definition",f.text.slice(x.start_utf16,x.end_utf16)===x.definition&&eq(G.textPin(x.definition),x.definition_pin),x.definition_pin);}
const s=files.source.text,own=P.declarations(s).map(norm);
c("source API exact subject",eq(files.source.pin,api.source),api.source);
c("six entire own declarations",eq(own,api.declarations)&&own.length===6,own.map(x=>x.name));
for(const x of own)span(x,files.source,"own "+x.name);
const imports=[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),options=[...s.matchAll(/^set_option .+$/gm)].map(x=>x[0]);
c("one exact import",eq(imports,api.imports)&&imports.length===1,imports);
c("four unchanged strict source options",eq(options,api.options)&&eq(options,["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"]),options);
const pubs=own.filter(x=>!x.private).map(x=>({name:api.namespace+"."+x.name,header:x.header,header_pin:x.header_pin}));
c("two complete public types",eq(pubs,api.public_types)&&pubs.length===2,pubs.map(x=>x.name));
const prints=[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>api.namespace+"."+x[1]);
c("exact endpoint print order",eq(prints,api.printed_endpoints)&&eq(prints,pubs.map(x=>x.name)),prints);
c("single matching namespace and end",eq([...s.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]),[api.namespace])&&eq([...s.matchAll(/^end (.+)$/gm)].map(x=>x[1]),[api.namespace]),api.namespace);
c("all endpoint selectors inside declared namespace",s.lastIndexOf("#print axioms ")<s.lastIndexOf("end "+api.namespace),prints);
c("no proof bypass token",!/(^|[^A-Za-z_])(sorry|admit|axiom|native_decide|unsafe)([^A-Za-z_]|$)/m.test(P.mask(s).replace(/^#print axioms .*$/gm,"")),"Source only; no compilation performed");
for(const x of api.complete_supplier_declarations){c("supplier pin "+x.qualified_name,eq(files[x.role].pin,x.source),x.source);span(x,files[x.role],"supplier "+x.qualified_name);}
for(const x of api.private_aliases){c("own accessor "+x.name,s.slice(x.start_utf16,x.end_utf16)===x.definition&&eq(G.textPin(x.definition),x.definition_pin)&&x.supplier.private&&x.definition.includes("`"+x.supplier.qualified_name),x.definition_pin);span(x.supplier,files[x.supplier.role],"accessor target "+x.name);}
for(const x of api.inherited_private_aliases){c("inherited accessor "+x.name,eq(files[x.role].pin,x.source)&&files[x.role].text.slice(x.start_utf16,x.end_utf16)===x.definition&&eq(G.textPin(x.definition),x.definition_pin)&&x.supplier.private&&x.definition.includes("`"+x.supplier.qualified_name),x.definition_pin);span(x.supplier,files[x.supplier.role],"inherited target "+x.name);}
c("supplier inventory counts",api.private_aliases.length===6&&api.inherited_private_aliases.length===7&&api.complete_supplier_declarations.length===31,[6,7,31]);
for(const x of pubs){c("same positive return and width3 "+x.name,x.header.includes("(hk : 0<k)")&&x.header.includes("ReturningRightCaps (304*k) R")&&x.header.includes("(hw : 3≤(R 0).length)"),x.header_pin);c("no interval or Carry premise "+x.name,!/\b(n|r|hrun|hanchor|hleading|CarryRefinement)\b/.test(x.header),x.header_pin);}
const first=own.find(x=>x.name==="returning_phase_sixteen_through_twenty_two_first_profile"),second=own.find(x=>x.name==="returning_phase_fifteen_second_cap_correlated_profile");
c("first actual trace uses SAME arguments",first.definition.includes("existingLateCycleActualTrace k R hk h hw"),"unchanged existing actual trace");
c("second actual trace uses SAME arguments",second.definition.includes("existingLateCycleActualTrace k R hk h hw"),"unchanged existing actual trace");
c("direct accepted Crop call uses SAME arguments",second.definition.includes("returning_first_cap_before_crop_profile k R hk h (by omega)")&&second.definition.includes("first15 : A 15 8=7 := crop.1")&&second.definition.includes("port15 : H 15 9=1 := crop.2.1"),files.crop.pin);
c("three actual backward pairs",["have at20 :=","have at18 :=","have at16 :="].every(x=>first.definition.includes(x)),[20,18,16]);
c("actual odd entering ports retained",first.definition.includes("tr.odd_ports u hu")&&first.definition.includes("← tr.high u 8"),"H_u(8), not frame.highIn");
c("crop22 actual reverse recurrence retained",first.definition.includes("rw [tr.high 22 8")&&first.definition.includes("crop.symm"),"raw8 -> target7");
c("crop15 actual current and next scan retained",second.definition.includes("tr.high 15 9")&&second.definition.includes("existingLateCycleCrop15 A L H tr first15")&&second.definition.includes("(H 15 10)"),"raw9 -> target8, scan10");
c("two correlated predecessor pairs retained",second.header.includes("15) 9=12")&&second.header.includes("15).highIn 10=1")&&second.header.includes("15) 9=17")&&second.header.includes("15).highIn 10=0"),[[12,1],[17,0]]);
const old=JSON.parse(files.previous_dependencies.text);
for(const [name,r]of Object.entries(d.original622_records)){c("entire original record "+name,eq(r,old.original622_records[name]),G.textPin(JSON.stringify(r)+"\n"));c("original direct imports "+name,eq(r.imports,d.logical_modules[name].imports),r.imports);}
c("complete original set",d.original_count===100&&Object.keys(d.original622_records).length===100&&eq(d.original622_order,old.original622_order),100);
c("same separate accepted Crop dictionary",eq(d.accepted_crop,old.accepted_crop),d.accepted_crop.root_acceptance);
c("accepted Crop full text",d.accepted_crop.complete_record.source_sha256===files.crop.pin.sha256&&eq(d.accepted_crop.source,files.crop.pin)&&eq(d.accepted_crop.root_acceptance,files.crop_acceptance.pin),files.crop.pin);
const roleByModule=Object.fromEntries(api.supplier_source_files.map(x=>{const text=files[x.role].text;const ns=text.match(/^namespace (.+)$/m)?.[1];return ["P196."+ns,x.role];}));
for(const p of d.pending_suppliers){const r=roleByModule[p.module];c("pending complete source "+p.module,!!r&&eq(files[r].pin,p.source),p.source);c("pending exact imports "+p.module,eq([...files[r].text.matchAll(/^import (.+)$/gm)].map(x=>x[1]),p.imports)&&eq(p.imports,d.logical_modules[p.module].imports),p.imports);}
const seen=new Set(),active=new Set(),order=[];function visit(n){if(seen.has(n))return;if(active.has(n))throw Error("dependency cycle "+n);const v=d.logical_modules[n];if(!v){c("nonproject toolchain "+n,!n.startsWith("P196."),n);return;}active.add(n);for(const j of v.imports)visit(j);active.delete(n);seen.add(n);order.push(n);}visit(d.target.module);
c("exact transitive order",eq(order,d.logical_order),order);
c("no unvisited logical module",Object.keys(d.logical_modules).length===order.length&&order.length===105,105);
c("exact target and dependency scope",d.accepted_dependency_count===101&&d.pending_provider_count===3&&d.new_target_count===1&&d.logical_count===105&&eq(d.target.source,files.source.pin)&&eq(d.target.endpoints,prints),[101,3,1,105]);
c("live late source review exact",eq(d.live_source_review.late_461,files.late_genuine.pin)&&eq(JSON.parse(files.late_genuine.text).source,files.residue_one_source.pin),files.late_genuine.pin);
c("no runtime admission or accepted map union",d.runtime_input_map===null&&d.compile_plan===null&&d.accepted_object_union_created===false&&api.native_acceptance===null,"UNCOMPILED");
c("no compiler original binary or ref action",Object.values(d.actions).every(x=>x===false),d.actions);
return {schema:"e8-late-first-cycle-profile-static-checks-v1",status:"PASS_STATIC_SOURCE_API_DEPENDENCY_CHECKS_ONLY_UNCOMPILED",source:files.source.pin,pass_count:checks.length,fail_count:0,checks};
})
