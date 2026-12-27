(function(){
const source=load(A+"source_text"), api=load(A+"api_json"), packet=load(A+"packet_json"), dep=load(A+"dependencies_json"), prior=load(A+"prior_json"), original=load(A+"original_map_json"), manifest=load(A+"manifest_json");
check("source.complete_exact_pin",R.eq(G.textPin(source),api.source),api.source);
check("source.raw_gate_tokens",!(/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(source)),{scope:"Complete raw source including comments"});
const imports=[...source.matchAll(/^import\s+([^\n]+)$/gm)].map(x=>x[1]);
check("source.imports",R.eq(imports,api.imports)&&R.eq(imports,dep.direct_imports),imports);
const options=[...source.matchAll(/^set_option[^\n]+/gm)].map(x=>x[0]);
check("source.options",R.eq(options,api.options)&&R.eq(options,["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"]),options);
check("source.namespace",source.includes("namespace "+api.namespace+"\n")&&source.endsWith("end "+api.namespace+"\n"),api.namespace);
const starts=[...source.matchAll(/^(?:(private|protected) )?(theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z0-9_'.]+)/gm)];
check("source.seven_complete_declarations",starts.length===7&&api.declarations.length===7&&api.declaration_count===7,{count:starts.length});
for(const [i,span] of api.declarations.entries()){
  const name=span.name, prefix="declaration."+name;
  check(prefix+".independent_start",starts[i].index===span.start_utf16&&starts[i][3]===name,{index:starts[i].index,kind:starts[i][2]});
  check(prefix+".full_header",source.slice(span.start_utf16,span.type_end_utf16)===span.header&&R.eq(G.textPin(span.header),span.header_pin),span.header_pin);
  check(prefix+".full_body",source.slice(span.start_utf16,span.end_utf16)===span.definition&&R.eq(G.textPin(span.definition),span.definition_pin),span.definition_pin);
  const after=source.slice(span.end_utf16);
  check(prefix+".boundary",/^(?:\s|--[^\n]*\n|\/-(?:[^]*?)-\/)*(?:(?:private |protected )?(?:theorem|lemma|def|abbrev|structure|inductive)|#print|end)\b/.test(after),{end:span.end_utf16});
}
const ownPublic=api.declarations.filter(x=>!x.private);
check("source.three_public_types",ownPublic.length===3&&api.public_types.length===3&&api.public_endpoint_count===3,{count:3});
for(const t of api.public_types){
 const s=ownPublic.find(x=>api.namespace+"."+x.name===t.name);
 check("public."+t.name+".complete_type",!!s&&t.type===s.header&&R.eq(t.type_pin,s.header_pin),t.type_pin);
 check("public."+t.name+".whole_definition",!!s&&R.eq(t.definition_pin,s.definition_pin)&&t.start_utf16===s.start_utf16&&t.end_utf16===s.end_utf16,t.definition_pin);
}
const prints=[...source.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>api.namespace+"."+x[1]);
check("source.prints_exact",R.eq(prints,api.printed_endpoints)&&R.eq(prints,api.public_types.map(x=>x.name)),prints);
check("api.packet_source_api_dependencies",R.eq(packet.source,api.source)&&R.eq(packet.source_api,load(A+"api_pin"))&&R.eq(packet.dependencies,load(A+"dependencies_pin")),{source:packet.source,api:packet.source_api,dependencies:packet.dependencies});
check("supplier.count",api.complete_supplier_declarations.length===48&&api.supplier_source_files.length===10,{declarations:48,files:10});
for(const f of api.supplier_source_files){
 const t=load(A+"body_"+f.git_blob);
 check("supplier.file."+f.role,typeof t==="string"&&R.eq(G.textPin(t),R.pin(f)),R.pin(f));
}
for(const s of api.complete_supplier_declarations){
 const t=load(A+"body_"+s.source.git_blob), k="supplier."+s.qualified_name;
 check(k+".header",t.slice(s.start_utf16,s.type_end_utf16)===s.header&&R.eq(G.textPin(s.header),s.header_pin),s.header_pin);
 check(k+".definition",t.slice(s.start_utf16,s.end_utf16)===s.definition&&R.eq(G.textPin(s.definition),s.definition_pin),s.definition_pin);
 check(k+".top_level",s.start_utf16===0||t[s.start_utf16-1]==="\n",{start:s.start_utf16,end:s.end_utf16});
}
const macros=[...source.matchAll(/^macro "([^"]+)" : term =>\s*\n\s*pure \(Lean\.mkIdent \(Lean\.mkPrivateNameCore\s*\n\s*`([^\s]+)\s*\n\s*`([^\s)]+)\)\)/gm)];
check("aliases.seven_exact",macros.length===7&&api.private_aliases.length===7,{count:macros.length});
for(const a of api.private_aliases){
 const m=macros.find(x=>x[1]===a.token),s=api.complete_supplier_declarations.find(x=>x.qualified_name===a.target);
 check("alias."+a.token+".resolution",!!m&&m[2]===a.module&&m[3]===a.target&&!!s&&s.private,{module:a.module,target:a.target});
 check("alias."+a.token+".supplier",!!s&&R.eq(a.source,s.source)&&a.header===s.header&&R.eq(a.header_pin,s.header_pin)&&R.eq(a.complete_definition_pin,s.definition_pin),a.complete_definition_pin);
 check("alias."+a.token+".recorded_full_slice",source.slice(a.start_utf16,a.end_utf16)===a.definition&&R.eq(G.textPin(a.definition),a.definition_pin),{span_convention:"Exact macro-to-next-nonmacro slice; the individual macro was matched separately",pin:a.definition_pin});
}
check("dependency.original_authority",Object.keys(original).length===622&&R.eq(G.textPin(load(A+"body_"+dep.original622_authority.git_blob)),dep.original622_authority),{records:622,pin:dep.original622_authority});
check("dependency.selected_counts",Object.keys(dep.original622_records).length===100&&dep.original622_count===100&&dep.accepted_original_count===100&&dep.pending_provider_count===2&&dep.logical_module_count===103,{accepted:100,pending:2,target:1,logical:103});
check("dependency.prior_complete_set",R.eq(dep.original622_records,prior.original622_records)&&R.eq(dep.original622_order,prior.original622_order),dep.previous_closed_record_authority);
for(const [name,record] of Object.entries(dep.original622_records)){
 check("record."+name+".whole_original",R.eq(record,original[name]),{record_pin:G.textPin(JSON.stringify(record)),original_map:dep.original622_authority.git_blob});
 check("record."+name+".whole_prior",R.eq(record,prior.original622_records[name]),{prior:dep.previous_closed_record_authority.git_blob});
 check("record."+name+".logical_imports",R.eq(record.imports,dep.logical_modules[name]?.imports)&&dep.logical_modules[name]?.kind==="ACCEPTED_ORIGINAL622",{imports:record.imports});
}
const names=Object.keys(dep.logical_modules),seen=new Set(),order=[];
function visit(name){if(seen.has(name))return;seen.add(name);const node=dep.logical_modules[name];if(!node){if(dep.toolchain_imports.includes(name))return;throw Error("missing logical supplier "+name);}for(const x of node.imports)visit(x);order.push(name);}
visit(api.module);
check("dependency.transitive_closure",order.length===103&&R.eq([...order].sort(),[...names].sort()),{module_count:order.length});
const positions=new Map(dep.logical_order.map((x,i)=>[x,i]));
check("dependency.order_complete",dep.logical_order.length===103&&new Set(dep.logical_order).size===103&&R.eq([...positions.keys()].sort(),names.sort()),{count:103});
for(const name of dep.logical_order){
 const node=dep.logical_modules[name];
 for(const imp of node.imports)check("dependency.edge."+name+"<-"+imp,positions.has(imp)?positions.get(imp)<positions.get(name):dep.toolchain_imports.includes(imp),{source:name,import:imp});
}
for(const [name,node] of Object.entries(dep.pending_suppliers)){
 const t=load(A+"body_"+node.source.git_blob);
 const actualImports=[...t.matchAll(/^import\s+([^\n]+)$/gm)].map(x=>x[1]);
 check("pending."+name+".source",R.eq(G.textPin(t),node.source),node.source);
 check("pending."+name+".imports",R.eq(actualImports,node.imports)&&R.eq(dep.logical_modules[name].imports,node.imports),node.imports);
 check("pending."+name+".not_accepted",!(name in original)&&!(name in dep.original622_records),{status:node.status});
}
for(const f of api.supplier_source_files.filter(x=>!["left","seam"].includes(x.role))){
 const ns=api.complete_supplier_declarations.find(x=>x.role===f.role)?.namespace;
 const matches=Object.entries(dep.original622_records).filter(([n,r])=>r.source_sha256===f.sha256);
 check("supplier.accepted_pair."+f.role,matches.length===1,{pin:R.pin(f),record:matches[0]?.[0],namespace:ns});
}
check("dependency.no_runtime_union",dep.runtime_input_admission===null&&dep.runtime_input_map===null&&dep.accepted_object_union_created===false&&dep.compile_plan===null&&dep.source_only===true,{runtime_input_map:null,compiled:false});
check("packet.no_native_claim",packet.lean_acceptance===null&&packet.runtime_input_map===null&&api.native_acceptance===false,{compiled:false});
for(const a of manifest.artifacts)check("payload.complete_git."+a.role,R.eq(G.textPin(load(A+"body_"+a.pin.git_blob)),a.pin),a.pin);
const seam=load(A+"seam_peer_review_json");
check("reused.seam_genuine",R.eq(seam.source,dep.pending_suppliers["P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam"].source)&&seam.check_counts.total===952&&seam.compiled===false,{review:load(A+"seam_peer_review_pin"),custody:load(A+"subject").seam_peer_custody});
const left=JSON.parse(load(A+"body_99b81a95500adc1a7ab79fcc6c6a39ddb12d30a6"));
store(A+"left_peer_review_json",left);
return {checks:(load(A+"checks_rows")||[]).length,decls:starts.length,aliases:macros.length,closure:order.length};
})()
