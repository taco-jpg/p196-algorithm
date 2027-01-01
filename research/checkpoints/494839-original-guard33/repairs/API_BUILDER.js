function buildCurrentRepairAPI(k) {
 const H=new Function(load("hash")+";return{utf8,sha1,sha256,textPin};")();
 const clone=x=>JSON.parse(JSON.stringify(x));
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,pass,detail=null)=>{checks.push({name,pass,detail});if(!pass)throw Error(name);};
 const checks=[], old=load(k+"_guard32_api"), source=load(k+"_guard33_repair_source_raw"), sourcePin=load(k+"_guard33_repair_source_pin"), inverse=load(k+"_guard33_repair_source_inverse");
 const driver=load(k+"_guard33_driver_raw"), driverPin=load(k+"_guard33_driver_pin"), providers=load("g33_actual54_providers"), providerMap=new Map(providers.map(p=>[p.module,p])), suppliers=new Map(load("g33_repairs_supplier_reads").map(r=>[r.module,r]));
 const own=old.own_declarations.map((prior,i)=>{
  const d=clone(prior);let body=d.full_declaration;
  check("Old declaration "+i,old.whole_source_utf8.slice(d.source_start_utf16,d.source_end_utf16)===body);
  for(const r of inverse.regions){const at=body.indexOf(r.before);if(at>=0){check("Unique measured region "+i,body.indexOf(r.before,at+1)<0);body=body.slice(0,at)+r.after+body.slice(at+r.before.length);}}
  const start=source.indexOf(body);check("Current complete declaration "+i,start>=0&&source.indexOf(body,start+1)<0);
  check("Literal public/private header "+i,body.startsWith(prior.full_header));
  d.source=sourcePin;d.full_declaration=body;d.source_start_utf16=start;d.source_end_utf16=start+body.length;d.source_header_start_utf16=start;d.source_header_end_utf16=start+d.full_header.length;d.declaration_identity=H.textPin(body);
  check("Header identity "+i,same(H.textPin(d.full_header),prior.header_identity));
  return d;
 });
 const typeRows=old.public_types.map((prior,i)=>{
  const r=clone(prior),d=own[r.api_declaration_locator[1]];
  check("Public declaration type "+i,d.full_header===r.full_header&&d.full_type===r.full_type);
  check("Literal complete driver example "+i,driver.slice(r.driver_start_utf16,r.driver_end_utf16)===r.full_imported_example);
  r.source=sourcePin;r.driver=driverPin;r.source_start_utf16=d.source_start_utf16;r.source_end_utf16=d.source_end_utf16;r.source_header_start_utf16=d.source_start_utf16;r.source_header_end_utf16=d.source_start_utf16+d.full_header.length;
  r.historical_current32_API=load(k+"_guard32_api_pin");return r;
 });
 const currentApis=new Map([["P196.CarrySwitchStockLineage",{api:load("stock_lineage_guard32_api"),pin:load("stock_lineage_guard32_api_pin")}],["P196.CarrySwitchOriginalProfileGrowth",{api:load("g31_growth_api"),pin:load("g31_growth_api_pin")}]]);
 const contracts=old.direct_defining_contracts.contracts.map((prior,i)=>{
  const r=clone(prior),s=suppliers.get(r.module),p=providerMap.get(r.module);check("Current supplier available "+i,!!s&&!!p);
  let body=r.full_declaration,header=r.full_header;const ca=currentApis.get(r.module);
  if(s.raw.indexOf(body)<0){const d=ca?.api.own_declarations.find(d=>d.name===r.name);check("Current exact declaration donor "+i,!!d);body=d.full_declaration;header=d.full_header;}
  const start=s.raw.indexOf(body);check("Whole supplier declaration "+i,start>=0&&s.raw.indexOf(body,start+1)<0);
  check("Supplier public header unchanged "+i,header===prior.full_header);
  r.source=p.source;r.full_declaration=body;r.full_header=header;r.source_start_utf16=start;r.source_end_utf16=start+body.length;r.header_identity=H.textPin(header);r.declaration_identity=H.textPin(body);
  r.current_owner_status="ACTUAL54_PROVIDER_EXACT_PRIOR_QUALIFICATION_SCOPE_PRESERVED";
  r.current_qualification={document:load("g33_actual54_table_pin"),path:["providers",providers.findIndex(p=>p.module===r.module)]};
  r.historical_current32_contract={API:load(k+"_guard32_api_pin"),path:["direct_defining_contracts","contracts",i]};
  r.owner_or_extent_updated=prior.source.git_blob!==r.source.git_blob||prior.source_start_utf16!==start||prior.source_end_utf16!==r.source_end_utf16;
  r.supplier_header_updated_from_historical_API=false;
  if(ca)r.current_owner_API=ca.pin;
  return r;
 });
 const copies=old.literal_private_adapter_copies.map((prior,i)=>{
  const r=clone(prior),s=suppliers.get(r.current_parent_module),d=own.find(d=>d.name===r.name);check("Private copy owner "+i,!!s&&!!d);
  const at=s.raw.indexOf(d.full_declaration);check("Exact current parent private copy "+i,at>=0&&s.raw.indexOf(d.full_declaration,at+1)<0);
  r.current_parent_source=s.source;r.current_parent_span=[at,at+d.full_declaration.length];r.current_source=sourcePin;r.current_span=[d.source_start_utf16,d.source_end_utf16];r.full_declaration=d.full_declaration;r.identity=H.textPin(d.full_declaration);
  const ca=currentApis.get(r.current_parent_module);if(ca){r.current_parent_API=ca.pin;r.current_parent_declaration_locator=["own_declarations",ca.api.own_declarations.findIndex(d=>d.name===r.name)];}
  r.historical_current32_copy={API:load(k+"_guard32_api_pin"),path:["literal_private_adapter_copies",i]};
  return r;
 });
 const imports=Array.from(source.matchAll(/^import\s+([^\n]+)$/gm)).flatMap(m=>m[1].trim().split(/\s+/));
 const nodes=new Map(providers.map((p,i)=>[p.module,{module:p.module,source:p.source,object:p.object,imports:p.imports,status:"ACTUAL_QUALIFIED_PRIOR_SCOPE_PRESERVED",qualification_locator:{document:load("g33_actual54_table_pin"),path:["providers",i]}}]));
 nodes.set(old.subject.module,{module:old.subject.module,source:sourcePin,object:null,imports,status:"MEASURED_REPAIR_SOURCE_ONLY_UNCOMPILED",qualification_locator:{document:load(k+"_guard33_repair_source_inverse_pin"),path:["after"]}});
 const order=[],visiting=new Set(),seen=new Set();
 function visit(m){if(m==="Std"||m.startsWith("Std.")||m==="Init"||m.startsWith("Init.")||m==="Lean"||m.startsWith("Lean."))return;if(seen.has(m))return;check("Acyclic current closure "+m,!visiting.has(m));const n=nodes.get(m);check("Current closure owner "+m,!!n);visiting.add(m);for(const im of n.imports)visit(im);visiting.delete(m);seen.add(m);order.push(m);}
 visit(old.subject.module);
 const closure={reference:load("g33_actual54_table_pin"),root:old.subject.module,topological_order:order,modules:order.map(m=>nodes.get(m))};
 check("No pending imported suppliers",closure.modules.filter(n=>!n.object).length===1);
 check("Source body complete",same(H.textPin(source),sourcePin));
 check("Driver bytes complete",same(H.textPin(driver),{git_blob:driverPin.git_blob,bytes:driverPin.bytes,sha256:driverPin.sha256}));
 check("Exactly one changed own body",own.filter((d,i)=>d.full_declaration!==old.own_declarations[i].full_declaration).length===1);
 check("No changed own headers",own.every((d,i)=>d.full_header===old.own_declarations[i].full_header));
 const a=clone(old);
 a.schema="P196_CURRENT_MEASURED_GUARD33_REPAIR_SOURCE_API_V1";a.status="SOURCE_ONLY_UNCOMPILED_MEASURED_ORIGINAL32_REPAIR_CURRENT54_BOUND";
 a.subject.source=sourcePin;a.subject.driver=driverPin;a.whole_source_utf8=source;a.own_declarations=own;a.public_types=typeRows;
 a.complete_public_type_driver.whole_utf8=driver;
 a.direct_defining_contracts.contracts=contracts;a.direct_defining_contracts.count=contracts.length;a.literal_private_adapter_copies=copies;a.complete_source_closure=closure;
 a.counts={...old.counts,source_modules:order.length,artifact_available_rows:order.length-1,source_only_rows:1};
 a.historical_API=load(k+"_guard32_api_pin");
 a.historical_prior_current_authority=old.current_authority;
 a.current_authority={guard32_adoption:load("g32_adoption_pin"),current953:load("g33_consumption_context_pin"),qualified54:load("g33_actual54_table_pin"),physical_checkpoint:load("cp613_commit"),full_readback:load("cp613_readback_pin"),qualification:"Only the own source is uncompiled. Every imported provider is copied from its exact existing qualification. Original definitions and checker stay unchanged; named-audit-only affine Guards scope is preserved."};
 a.historical_prior_proof_delta=old.proof_delta;
 a.proof_delta={source_changed:true,sites:1,private_sites:0,public_body_sites:1,public_headers_changed:0,driver_bytes_changed:0,whole_inverse:load(k+"_guard33_repair_source_inverse_pin"),complete_initial_source:old.subject.source,measured_original32_stdout:load(k+"_guard32_stdout_pin"),repair:"Normalize concrete phase arithmetic before unfolding actualStock; use canonical Nat-to-Int casts for the unchanged omega consumer."};
 a.independent_source_review={prior_source_peer:load("g32_manifest").build_order.find(t=>t.module===old.subject.module).independent_peer,prior_source:old.subject.source,current_body_peer:load("g33_repairs_body_peer_pin"),current_API_join:"PENDING_DISTINCT_FRONTIER_JOIN",native_admission:false};
 a.static={comparisons:checks.length,findings:[],whole_supplier_files:suppliers.size,scope:"Exact full declaration/type/driver binding; current provider/import ownership; not a Lean compilation."};
 a.execution={source:false,driver:false,provider:false,native:false,original_endpoints:false,archives:false,refs:false};
 return{api:a,checks};
}