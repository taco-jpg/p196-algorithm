function checkHeadPacket(source,sourcePin,driver,driverPin,decls,audits,closure,contracts,adoption,cache,H){
const checks=[],C=(n,p)=>checks.push({name:n,pass:!!p}),eq=H.equal,pin=H.textPin,id=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
const module="P196.OriginalArithmeticGuard.OriginalFlatHeadBoundary";
C("source_identity",eq(pin(source),sourcePin));C("driver_identity",eq(pin(driver),driverPin));
C("seven_public_declarations",decls.length===7&&decls.every(d=>d.visibility==="public"));
const examples=[...driver.matchAll(/example\s*:\s*([\s\S]*?)\s*:=\s*\n\s*(P196\.[A-Za-z0-9_.]+)\s*(?=\n)/g)].map(m=>({type:m[1].trim(),target:m[2]}));
C("seven_full_type_examples",examples.length===7);
decls.forEach((d,i)=>{
 C(d.name+".literal_header",source.startsWith(d.full_header,d.source_start_utf16));
 C(d.name+".literal_body",source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
 C(d.name+".header_hash",eq(pin(d.full_header),d.header_identity));
 C(d.name+".body_hash",eq(pin(d.full_declaration),d.declaration_identity));
 C(d.name+".type_driver",examples[i]?.type===d.full_type&&examples[i]?.target===d.qualified_name);
});
const labs=r=>[...r.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
C("source_audit_order",eq(labs(source).map(n=>module+"."+n),audits)&&audits.length===7);
C("driver_audit_order",eq(labs(driver),audits));C("child_driver_scope",driver.includes("namespace "+module+".ImportedPublicTypes\n")&&driver.includes("noncomputable section"));
C("no_unchecked_or_evaluated_source",!/\b(sorry|admit|native_decide|unsafe)\b|#eval/.test(source));
const ms=new Map(closure.modules.map(m=>[m.module,m])),es=[];
C("ten_whole_modules",ms.size===10);
let providers=0;
for(const m of closure.modules){
 C(m.module+".whole_source_pin",eq(pin(m.source_text),id(m.source)));
 const imports=[...m.source_text.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);C(m.module+".exact_imports",eq(imports,m.imports));
 for(const to of imports){const kind=to.startsWith("P196.")?"project":"sdk";es.push({from:m.module,to,kind});C(m.module+".import."+to,kind==="sdk"||ms.has(to));}
 if(m.module!==module){providers++;const row=adoption.accepted.find(r=>r.module===m.module)||cache.restored_rows.find(r=>r.module===m.module);
 C(m.module+".actual_source",!!row&&eq(id(row.source),id(m.source)));C(m.module+".actual_object",!!row&&eq(row.object,m.object));}
}
C("nine_actual_providers",providers===9);C("exact_graph",eq(es,closure.edges));C("ten_project_edges",es.filter(e=>e.kind==="project").length===10);C("one_sdk_edge",es.filter(e=>e.kind==="sdk").length===1);
const active=new Set(),done=new Set();function visit(n){if(active.has(n))return false;if(done.has(n))return true;active.add(n);for(const e of es.filter(e=>e.from===n&&e.kind==="project"))if(!visit(e.to))return false;active.delete(n);done.add(n);return true;}
C("acyclic_graph",visit(module));C("whole_cone_reachable",done.size===10);
C("23_direct_contracts",contracts.length===23);
for(const d of contracts){const m=ms.get(d.module);
 C(d.qualified_name+".source",!!m&&eq(id(m.source),id(d.source)));
 C(d.qualified_name+".header",!!m&&m.source_text.startsWith(d.full_header,d.source_start_utf16));
 C(d.qualified_name+".body",!!m&&m.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
 C(d.qualified_name+".header_pin",eq(pin(d.full_header),d.header_identity));
 C(d.qualified_name+".body_pin",eq(pin(d.full_declaration),d.declaration_identity));
 C(d.qualified_name+".full_type",d.full_type.length>0);
 C(d.qualified_name+".actual_object",!!m&&eq(m.object,d.provider_object));
}
C("original_positive_first_cell",source.includes("have hpos : 0 < q := ht.2.1 rfl"));
C("accepted_actual_contracts_reused",source.includes("actual_transition L q ha 0 hi")&&source.includes("actual_initial L q ha")&&source.includes("actual_emit L q ha 0 hi"));
C("width_internal_to_ready_wrapper",decls.find(d=>d.name==="ready_flat_pair_head_lower").full_header.includes("(hpairs : (stepWord w).pairs ≠ [])")&&!decls.find(d=>d.name==="ready_flat_pair_head_lower").full_header.includes("(hL"));
C("same_first_image_retained",decls.find(d=>d.name==="same_pair_head_one_growing").full_header.includes("(himage : stepWord z = stepWord w)"));
C("two_literal_even_caps",decls.find(d=>d.name==="even_caps_force_growing").full_header.includes("collarWord 1 7 12 (2 * k)")&&decls.find(d=>d.name==="even_caps_force_growing").full_header.includes("collarWord 1 8 14 (2 * k)"));
return {schema:"p196-original-flat-head-static-checks-v1",scope:"Static source/type/contract/identity/import comparisons only; no source/provider/certificate execution.",comparison_count:checks.length,findings:checks.filter(x=>!x.pass),checks};}