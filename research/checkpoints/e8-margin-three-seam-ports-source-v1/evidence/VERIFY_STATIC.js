(function(input,G,P){
const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),c=(name,ok,detail)=>{checks.push({name,status:ok?"PASS":"FAIL",detail});if(!ok)throw Error(name);},files=input.files;
const norm=d=>({...d,type_end_utf16:d.start_utf16+d.header.length});
function span(d,f,n){c(n+" exact complete header",f.text.slice(d.start_utf16,d.type_end_utf16)===d.header&&eq(G.textPin(d.header),d.header_pin),d.header_pin);c(n+" exact complete definition",f.text.slice(d.start_utf16,d.end_utf16)===d.definition&&eq(G.textPin(d.definition),d.definition_pin),d.definition_pin);}
for(const[r,f]of Object.entries(files))c("complete file "+r,eq(G.textPin(f.text),f.pin),f.pin);
for(const[role,api,count]of [["source",input.api,3],["composition_source",input.composition_api,1]]){
const f=files[role],ds=P.declarations(f.text).map(norm);c(role+" exact subject",eq(f.pin,api.source),f.pin);c(role+" declarations",eq(ds,api.declarations)&&ds.length===count,ds.map(d=>d.name));
for(const d of ds){span(d,f,role+" "+d.name);c(role+" SAME positive return "+d.name,d.header.includes("(hk : 0<k)")&&d.header.includes("ReturningRightCaps (304*k) R"),d.header_pin);}
const imports=[...f.text.matchAll(/^import (.+)$/gm)].map(x=>x[1]),options=[...f.text.matchAll(/^set_option .+$/gm)].map(x=>x[0]);
c(role+" complete imports",eq(imports,api.imports),imports);c(role+" exact options",eq(options,api.options)&&eq(options,["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"]),options);
const pubs=ds.filter(d=>!d.private).map(d=>({name:api.namespace+"."+d.name,header:d.header,header_pin:d.header_pin})),prints=[...f.text.matchAll(/^#print axioms (.+)$/gm)].map(x=>api.namespace+"."+x[1]);
c(role+" entire public types",eq(pubs,api.public_types)&&pubs.length===count,pubs.map(x=>x.name));c(role+" exact ordered selectors",eq(prints,api.printed_endpoints)&&eq(prints,pubs.map(x=>x.name)),prints);
c(role+" one namespace",eq([...f.text.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]),[api.namespace])&&eq([...f.text.matchAll(/^end (.+)$/gm)].map(x=>x[1]),[api.namespace]),api.namespace);
c(role+" selectors inside namespace",f.text.lastIndexOf("#print axioms")<f.text.lastIndexOf("end "+api.namespace),api.namespace);
c(role+" no proof bypass",!/(^|[^A-Za-z_])(sorry|admit|axiom|native_decide|unsafe)([^A-Za-z_]|$)/m.test(P.mask(f.text).replace(/^#print axioms .*$/gm,"")),"No compiler invoked");
for(const d of api.complete_supplier_declarations){c(role+" supplier subject "+d.qualified_name,eq(files[d.role].pin,d.source),d.source);span(d,files[d.role],role+" supplier "+d.qualified_name);}
for(const d of api.private_aliases){c(role+" private accessor "+d.name,f.text.slice(d.start_utf16,d.end_utf16)===d.definition&&eq(G.textPin(d.definition),d.definition_pin)&&d.supplier.private&&d.definition.includes("`"+d.supplier.qualified_name),d.definition_pin);span(d.supplier,files[d.supplier.role],role+" accessor target "+d.name);}
for(const d of api.inherited_private_aliases){c(role+" inherited accessor "+d.name,eq(files[d.role].pin,d.source)&&files[d.role].text.slice(d.start_utf16,d.end_utf16)===d.definition&&eq(G.textPin(d.definition),d.definition_pin)&&d.supplier.private&&d.definition.includes("`"+d.supplier.qualified_name),d.definition_pin);span(d.supplier,files[d.supplier.role],role+" inherited target "+d.name);}
}
const own=input.api.declarations,correlated=own.find(d=>d.name==="returning_phase_eight_three_cell_correlated_ports"),clamp=own[0],comp=input.composition_api.declarations[0];
c("first clamp only width2",clamp.header.includes("(hw : 2≤(R 0).length)")&&!clamp.header.includes("hnine"),clamp.header_pin);
c("direct SAME accepted Crop range",clamp.definition.includes("returning_phase_eight_first_cap_range k R hk h (by omega)"),files.crop.pin);
c("actual width5 current12 and terminal scan13",correlated.header.includes("(hw : 5≤(R 0).length)")&&correlated.header.includes("7) 12=9")&&correlated.header.includes("8) 11=18")&&correlated.definition.includes("existingMarginThreeSevenCell k R hk h 12")&&correlated.definition.includes("H 7 13"),correlated.header_pin);
c("one actual low/high synchronization",correlated.definition.includes("sync : L 7 11=H 7 10 := low_exit.trans high_exit.symm"),"Actual SAME scans");
c("complete shared bit formulas",correlated.header.includes("2*cell (fullRow k R 7) 9+1+")&&correlated.header.includes("2*(cell (fullRow k R 7) 10%10)")&&correlated.header.includes("2*cell (fullRow k R 7) 11+"),correlated.header_pin);
c("same r3 profile and actual i0 interval",comp.definition.includes("k R hk h 3 n hn hanchor hrun")&&comp.definition.includes("profile.1 0")&&comp.definition.includes("hrun 0"),comp.header_pin);
c("explicit supplied n>=3 anchored interval",comp.header.includes("(hn : 3≤n)")&&comp.header.includes("3+n+3=(R 0).length")&&comp.header.includes("∀ i, i<n → cell (fullRow k R 8) (8+3+i)=18"),comp.header_pin);
const old=JSON.parse(files.previous_dependencies.text);
for(const [label,d,ap,originals,accepted,pending,total]of [["foundation",input.dependencies,input.api,100,101,3,105],["composition",input.composition_dependencies,input.composition_api,102,108,6,115]]){
c(label+" exact subject",eq(d.target.source,ap.source)&&eq(d.target.imports,ap.imports)&&eq(d.target.endpoints,ap.printed_endpoints),d.target);
for(const[n,r]of Object.entries(d.original622_records)){c(label+" complete original record "+n,eq(r,old.original622_records[n]),G.textPin(JSON.stringify(r)+"\n"));c(label+" original imports "+n,eq(r.imports,d.logical_modules[n].imports),r.imports);}
c(label+" accepted Crop full record",eq(d.separate_crop,old.separate_crop)&&d.separate_crop.complete_record.source_sha256===files.crop.pin.sha256&&eq(d.separate_crop.root_acceptance,files.crop_acceptance.pin),d.separate_crop.root_acceptance);
for(const field of ["separate_native9","separate_profile","separate_phase8"])if(d[field])c(label+" exact separate authority "+field,eq(d[field],old[field]),field);
const seen=new Set(),active=new Set(),order=[];function visit(n){if(seen.has(n))return;if(active.has(n))throw Error("cycle "+n);const v=d.logical_modules[n];if(!v){c(label+" toolchain "+n,!n.startsWith("P196."),n);return;}active.add(n);for(const x of v.imports)visit(x);active.delete(n);seen.add(n);order.push(n);}visit(d.target.module);
c(label+" exact transitive order",eq(order,d.logical_order)&&order.length===total&&Object.keys(d.logical_modules).length===total,order);
c(label+" complete scope counts",Object.keys(d.original622_records).length===originals&&d.original_count===originals&&d.accepted_dependency_count===accepted&&d.pending_provider_count===pending&&d.pending_suppliers.length===pending&&d.logical_count===total,[originals,accepted,pending,total]);
for(const p of d.pending_suppliers){const f=Object.values(files).find(f=>f.pin.git_blob===p.source.git_blob);c(label+" complete pending source "+p.module,!!f&&eq(f.pin,p.source),p.source);c(label+" pending exact imports "+p.module,eq([...f.text.matchAll(/^import (.+)$/gm)].map(x=>x[1]),p.imports),p.imports);}
c(label+" no accepted input union",d.runtime_input_map===null&&d.compile_plan===null&&d.accepted_object_union_created===false&&Object.values(d.actions).every(x=>x===false),"Source only");
}
return{schema:"e8-margin-three-seam-ports-static-checks-v1",status:"PASS_STATIC_SOURCE_API_DEPENDENCY_ONLY_UNCOMPILED",sources:[files.source.pin,files.composition_source.pin],pass_count:checks.length,fail_count:0,checks};
})
