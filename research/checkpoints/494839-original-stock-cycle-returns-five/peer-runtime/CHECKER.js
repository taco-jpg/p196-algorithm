function reviewStockCycleCurrent(x,H){
const checks=[];const eq=(id,a,b)=>checks.push({id,pass:H.equal(a,b)});const ok=(id,p)=>checks.push({id,pass:Boolean(p)});
const a=JSON.parse(x.api.raw),cl=JSON.parse(x.closure.raw),iv=JSON.parse(x.inverse.raw),idx=JSON.parse(x.index.raw),s=x.source.raw,d=x.driver.raw;
const ws=t=>t.replace(/\s+/g," ").trim(),imports=t=>(t.match(/^import .+$/gm)||[]).map(z=>z.slice(7));
for(const k of ["source","driver","api","closure","inverse","index"])eq("whole_text:"+k,H.textPin(x[k].raw),x[k].pin);
eq("api_source_identity",a.subject.source,x.source.pin);eq("api_driver_identity",a.subject.driver,x.driver.pin);
eq("api_whole_source",a.whole_source_utf8,s);eq("api_whole_driver",a.complete_public_type_driver.text,d);
eq("whole_inverse_old_identity",H.textPin(iv.before_utf8),iv.before);eq("whole_inverse_new_identity",H.textPin(iv.after_utf8),iv.after);
eq("whole_inverse_current",iv.after_utf8,s);eq("two_exact_edits",iv.edits.length,2);
let f=iv.before_utf8;iv.edits.forEach((e,i)=>{eq("forward_region:"+i,f.slice(e.offset_utf16,e.offset_utf16+e.before.length),e.before);f=f.slice(0,e.offset_utf16)+e.after+f.slice(e.offset_utf16+e.before.length);});eq("whole_forward",f,s);
let r=s;[...iv.edits].reverse().forEach((e,i)=>{eq("reverse_region:"+i,r.slice(e.offset_utf16,e.offset_utf16+e.after.length),e.after);r=r.slice(0,e.offset_utf16)+e.before+r.slice(e.offset_utf16+e.after.length);});eq("whole_reverse",r,iv.before_utf8);
const declNames=[...s.matchAll(/^(?:(?:private|noncomputable)\s+)*(?:def|theorem|lemma|abbrev|structure|inductive|axiom)\s+([^\s(]+)/gm)].map(z=>z[1]);
eq("nine_complete_declarations",a.own_declarations.length,9);eq("all_lexical_declarations",declNames,a.own_declarations.map(z=>z.name));
eq("private_helpers",a.own_declarations.filter(z=>z.visibility==="private").length,2);
for(const [i,z]of a.own_declarations.entries()){
 eq("own_source:"+z.name,z.source,x.source.pin);eq("own_extent:"+z.name,s.slice(z.source_start_utf16,z.source_end_utf16),z.full_declaration);
 eq("own_header:"+z.name,z.full_declaration.slice(0,z.full_declaration.indexOf(":=")).trimEnd(),z.full_header);
 eq("own_header_identity:"+z.name,H.textPin(z.full_header),z.header_identity);
 eq("own_declaration_identity:"+z.name,H.textPin(z.full_declaration),z.declaration_identity);
 const old=x.old_api.own_declarations.find(q=>q.name===z.name);
 eq("header_preserved:"+z.name,z.full_header,old.full_header);
 if(z.name!=="cycle_prefix_formula")eq("unchanged_complete_body:"+z.name,z.full_declaration,old.full_declaration);
}
eq("public_type_count",a.public_types.length,7);eq("driver_example_count",(d.match(/^example\b/gm)||[]).length,7);
for(const [i,t]of a.public_types.entries()){
 const own=a.own_declarations[t.source_declaration_index];eq("public_visibility:"+i,own.visibility,"public");
 eq("public_name:"+i,t.name,own.qualified_name);eq("public_header:"+i,t.full_header,own.full_header);eq("public_type:"+i,t.full_type,own.full_type);
 eq("driver_literal_example:"+i,d.slice(t.driver_locator.source_start_utf16,t.driver_locator.source_end_utf16),t.full_example);
 eq("driver_example_identity:"+i,H.textPin(t.full_example),t.example_identity);
 eq("complete_expected_type:"+i,ws(t.full_example.slice(0,t.full_example.indexOf(":="))),ws("example "+own.binders+" : "+own.return_type));
 eq("exact_qualified_term:"+i,ws(t.full_example.slice(t.full_example.indexOf(":=")+2)),ws(own.qualified_name+" "+own.explicit_arguments.join(" ")));
 eq("driver_pin:"+i,t.driver_locator.document,x.driver.pin);
}
const sourceAudits=(s.match(/^#print axioms .+$/gm)||[]).map(z=>a.subject.namespace+"."+z.slice(14));
const driverAudits=(d.match(/^#print axioms .+$/gm)||[]).map(z=>z.slice(14));
eq("source_audit_order",sourceAudits,a.ordered_audits);eq("driver_audit_order",driverAudits,a.ordered_audits);eq("audit_count",driverAudits.length,4);
eq("unchanged_driver",x.driver.pin,x.old_api.subject.driver);eq("unchanged_seven_public_headers",a.public_types.map(z=>z.full_header),x.old_api.public_types.map(z=>z.full_header));
ok("noncomputable_driver_scope",d.includes("noncomputable section"));ok("no_proof_admission",!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(s));


const contracts=a.direct_defining_contracts.contracts;eq("contract_count",contracts.length,33);
for(const [i,z]of contracts.entries()){
 const owner=x.owners[z.source.git_blob];ok("contract_owner_present:"+i,!!owner);
 eq("contract_owner_identity:"+i,owner.pin,z.source);
 eq("contract_extent:"+i,owner.raw.slice(z.source_start_utf16,z.source_end_utf16),z.full_declaration);
 eq("contract_header_identity:"+i,H.textPin(z.full_header),z.header_identity);
 eq("contract_declaration_identity:"+i,H.textPin(z.full_declaration),z.declaration_identity);
 ok("contract_header_prefix:"+i,z.full_declaration.startsWith(z.full_header));
}
for(const [hash,owner]of Object.entries(x.owners))eq("whole_owner_text:"+hash,H.textPin(owner.raw),owner.pin);
eq("closure_document",a.complete_source_closure.document,x.closure.pin);
eq("closure_rows_literal_metadata",a.complete_source_closure.modules,cl.modules.map(({full_source_utf8,...row})=>row));
for(const row of cl.modules)if(row.full_source_utf8!==undefined)eq("closure_embedded_whole_source:"+row.module,H.textPin(row.full_source_utf8),row.source);
eq("closure_order_literal",a.complete_source_closure.topological_order,cl.topological_order);
eq("closure_count",cl.modules.length,51);eq("closure_unique",new Set(cl.modules.map(z=>z.module)).size,51);
eq("closure_order_complete",[...cl.topological_order].sort(),cl.modules.map(z=>z.module).sort());
const modules=new Map(cl.modules.map(z=>[z.module,z])),positions=new Map(cl.topological_order.map((z,i)=>[z,i]));
for(const [i,e]of cl.project_edges.entries())ok("dependency_first_edge:"+i,positions.has(e.from)&&positions.has(e.to)&&positions.get(e.to)<positions.get(e.from));
const expectedEdges=cl.modules.flatMap(z=>z.imports.filter(k=>k.startsWith("P196.")).map(k=>z.module+"->"+k)).sort();
eq("complete_project_edges",cl.project_edges.map(z=>z.from+"->"+z.to).sort(),expectedEdges);eq("project_edge_count",expectedEdges.length,68);
for(const z of cl.modules){const owner=x.owners[z.source.git_blob];if(owner)eq("literal_provider_imports:"+z.module,imports(owner.raw),z.imports);}
eq("own_direct_imports",imports(s),["P196.CarrySwitchStockLineage","P196.PaperAffineDynamics.Guards"]);
eq("own_closure_source",modules.get(a.subject.module).source,x.source.pin);


const lineage=modules.get("P196.CarrySwitchStockLineage");
eq("lineage_closed_peer_source",lineage.source,x.lineage_peer.subject.source);
eq("lineage_peer_status",x.lineage_peer.status,"CLOSED_SOURCE_ONLY_UNCHANGED");
eq("same_lineage_type_contract",contracts.find(z=>z.name==="original_common_window_signed_steps").source,lineage.source);
eq("affine_provider_count",a.current_authority.affine_five.length,5);
eq("affine_original_object_hashes",a.current_authority.affine_five.filter(z=>z.object!==null).length,4);
eq("affine_unresolved_object_count",a.current_authority.affine_five.filter(z=>z.object===null).length,1);
for(const z of a.current_authority.affine_five){
 const row=x.custody.modules.find(t=>t.legacy_module===z.module);
 ok("affine_custody_row:"+z.module,!!row);eq("affine_exact_legacy_source:"+z.module,z.source,row.legacy_source);
 eq("affine_closure_source:"+z.module,modules.get(z.module).source,z.source);
 eq("affine_literal_imports:"+z.module,imports(x.owners[z.source.git_blob].raw),z.imports);
 eq("affine_no_retained_carrier:"+z.module,z.retained_raw_or_compressed_carrier,null);
 eq("affine_no_new_credit:"+z.module,z.new_native_or_full_type_credit,0);
 eq("affine_ledger_preserved:"+z.module,z.original_ledger,row.original_native_object_binding);
 if(z.object)eq("affine_object_hash:"+z.module,z.object.sha256,row.original_native_object_binding.object_sha256);
 else eq("affine_unknown_object_explicit:"+z.module,z.module,"P196.PaperAffineDynamics.Guards");
}
const norm=modules.get("P196.CarrySwitchRunNormalize");eq("normalize_source",norm.source.git_blob,x.adoption.normalize_original_object_now_saved.source);
eq("normalize_saved_object",(norm.current_saved_object||norm.object).git_blob,x.adoption.normalize_original_object_now_saved.object);
eq("fresh_chain_parent_source",modules.get("P196.CarrySwitchRunPairing").source.git_blob,"29a36608790869d914fd6686a69acd08446f3852");
eq("historical_affine17_replaced",cl.modules.filter(z=>z.module.startsWith("P196.AffineReturnDynamics.")).length,0);
for(const row of x.map.files){const v=x.delivery[row.git_blob];ok("delivery_present:"+row.path,!!v);eq("delivery_identity:"+row.path,H.textPin(v.raw),{git_blob:row.git_blob,bytes:row.bytes,sha256:row.sha256});}
eq("ten_author_leaves",x.map.files.length,10);
eq("index_source",idx.source,x.source.pin);eq("index_driver",idx.driver,x.driver.pin);eq("index_API",idx.API,x.api.pin);eq("index_closure",idx.closure,x.closure.pin);
return{schema:"P196_STOCK_CYCLE_RETURNS_DISTINCT_STATIC_CHECKS_V1",comparisons:checks.length,passed:checks.filter(z=>z.pass).length,findings:checks.filter(z=>!z.pass),checks,source_execution:0,provider_execution:0,original_endpoint_requests:0};
}
