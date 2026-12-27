(function(input,G,P,H){
const checks=[],same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
function check(name,ok,detail){checks.push({name,status:ok?"PASS":"FAIL",detail});if(!ok)throw Error(name);}
const {files,api,dependencies:d,derivation:v}=input;
for(const[role,f]of Object.entries(files))check("complete text hash "+role,same(G.textPin(f.text),f.pin),f.pin);
function span(x,label){const f=files[x.role];check(label+" source",same(f.pin,x.source),x.source);check(label+" header",f.text.slice(x.start_utf16,x.type_end_utf16)===x.header&&x.type_end_utf16===x.start_utf16+x.header.length&&same(G.textPin(x.header),x.header_pin),x.header_pin);check(label+" complete declaration",f.text.slice(x.start_utf16,x.end_utf16)===x.definition&&same(G.textPin(x.definition),x.definition_pin),x.definition_pin);}
const options=["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 4000000","set_option maxRecDepth 1000"];
for(const[i,t]of api.targets.entries()){
 const f=files[t.role],ds=P.declarations(f.text);
 check("new source "+t.module,same(f.pin,t.source),t.source);
 check("all own declarations "+t.module,same(ds,t.declarations)&&ds.length===[3,11,8][i],ds.map(x=>x.name));
 ds.forEach(x=>span({...x,role:t.role,source:f.pin},t.module+"."+x.name));
 check("direct imports "+t.module,same([...f.text.matchAll(/^import (.+)$/gm)].map(m=>m[1]),t.imports)&&same(t.imports,d.logical_modules[t.module].imports),t.imports);
 check("exact strict options "+t.module,same([...f.text.matchAll(/^set_option .+$/gm)].map(m=>m[0]),options)&&same(t.options,options),options);
 check("single namespace and end "+t.module,same([...f.text.matchAll(/^namespace (.+)$/gm)].map(m=>m[1]),[t.namespace])&&same([...f.text.matchAll(/^end (.+)$/gm)].map(m=>m[1]),[t.namespace]),t.namespace);
 const pubs=ds.filter(x=>!x.private).map(x=>({name:t.namespace+"."+x.name,header:x.header,header_pin:x.header_pin}));
 check("complete public types "+t.module,same(pubs,t.public_types)&&pubs.length===[1,1,3][i],pubs.map(x=>x.name));
 const prints=[...f.text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].includes(".")?m[1]:t.namespace+"."+m[1]);
 check("complete exact print order "+t.module,same(prints,pubs.map(x=>x.name))&&same(prints,t.printed_endpoints),prints);
 check("prints in exact namespace "+t.module,f.text.lastIndexOf("#print axioms")<f.text.lastIndexOf("end "+t.namespace),t.namespace);
 check("no proof bypass "+t.module,!/(^|[^A-Za-z_])(sorry|admit|axiom|native_decide|unsafe)([^A-Za-z_]|$)/m.test(P.mask(f.text).replace(/^#print axioms .*$/gm,"")),"UNCOMPILED");
 for(const p of pubs)check("same positive return "+p.name,p.header.includes("(hk : 0<k)")&&p.header.includes("ReturningRightCaps (304*k) R"),p.header_pin);
}
check("three modules five endpoints twenty-two declarations",api.module_count===3&&api.endpoint_count===5&&api.own_declaration_count===22,[3,5,22]);
for(const x of api.complete_supplier_declarations)span(x,"supplier "+x.qualified_name);
check("complete supplier count",api.complete_supplier_count===57&&api.complete_supplier_declarations.length===57,57);
for(const x of [...api.private_aliases,...api.inherited_private_aliases]){
 const f=files[x.role],tick=String.fromCharCode(96);
 check("exact private alias "+x.name+" "+(x.consumer_role??x.role),same(f.pin,x.source)&&f.text.slice(x.start_utf16,x.end_utf16)===x.definition&&same(G.textPin(x.definition),x.definition_pin),x.definition_pin);
 check("exact private alias supplier "+x.name,x.supplier.private&&x.definition.includes(tick+x.supplier.qualified_name),x.supplier.qualified_name);
 span(x.supplier,"alias supplier "+x.name);
}
check("six own and eighteen inherited macro bindings",api.private_aliases.length===6&&api.inherited_private_aliases.length===18,[6,18]);
const inv=JSON.parse(files.early_projection_inverse.text),before=files.early_initial_source.text,after=files.early_source.text;
check("exact one private projection region",inv.regions.length===1&&same(inv.old_source,files.early_initial_source.pin)&&same(inv.new_source,files.early_source.pin),inv);
const reg=inv.regions[0];
check("projection inverse forward",before.split(reg.before).length===2&&before.replace(reg.before,reg.after)===after,reg);
check("projection inverse reverse",after.split(reg.after).length===2&&after.replace(reg.after,reg.before)===before,reg);
check("early headers unchanged",same(P.declarations(before).map(x=>x.header),P.declarations(after).map(x=>x.header)),11);
const old=JSON.parse(files.odd_margin_three_dependencies.text);
for(const[name,record]of Object.entries(d.original622_records)){
 check("full original622 record "+name,same(record,old.original622_records[name]),G.textPin(JSON.stringify(record)+"\n"));
 check("original imports "+name,same(record.imports,d.logical_modules[name].imports),record.imports);
}
check("102 full original records",d.original622_count===102&&Object.keys(d.original622_records).length===102&&same(Object.keys(d.original622_records).sort(),Object.keys(old.original622_records).sort()),102);
for(const key of["separate_native9","separate_crop","separate_core","separate_profile","separate_phase8"])check("retained separate history "+key,same(d[key],old[key]),key);
for(const x of d.complete_source_files){
 check("complete current logical source "+x.module,same(files[x.role].pin,x.source)&&same(d.logical_modules[x.module].source,x.source),x.source);
 check("current logical imports "+x.module,same([...files[x.role].text.matchAll(/^import (.+)$/gm)].map(m=>m[1]),d.logical_modules[x.module].imports),d.logical_modules[x.module].imports);
}
const targetSet=new Set(d.cohort_order),counts=[];
for(const t of d.targets){
 const active=new Set(),seen=new Set(),order=[];
 function visit(n){if(!n.startsWith("P196."))return;if(seen.has(n))return;if(active.has(n))throw Error("cycle "+n);const node=d.logical_modules[n];if(!node)throw Error("missing "+n);active.add(n);node.imports.forEach(visit);active.delete(n);seen.add(n);order.push(n);}visit(t.module);
 check("computed transitive closure "+t.module,same(order,t.logical_order)&&order.length===t.logical_count,order);
 const orig=order.filter(n=>d.original622_records[n]).length,sep=order.filter(n=>!d.original622_records[n]&&d.logical_modules[n].kind.startsWith("ACCEPTED")).length,pend=order.filter(n=>!d.original622_records[n]&&!d.logical_modules[n].kind.startsWith("ACCEPTED")&&!targetSet.has(n)).length,cohort=order.filter(n=>targetSet.has(n));
 check("exact prerequisite partition "+t.module,orig===t.original622_count&&sep===t.separate_accepted_count&&pend===t.external_pending_count&&same(cohort.filter(n=>n!==t.module),t.same_cohort_predecessors),[orig,sep,pend,cohort.length]);
 counts.push([orig,sep,pend,cohort.length,order.length]);
}
check("exact three closure sizes",same(counts,[[100,1,5,1,107],[100,0,3,1,104],[102,8,36,3,149]]),counts);
const leftOld=P.declarations(files.left_legacy.text),leftNow=P.declarations(files.left.text);
check("LEFT exact21 theorem headers",leftOld.length===21&&same(leftOld.map(x=>x.header),leftNow.map(x=>x.header)),files.left.pin);
check("LEFT five public declarations exact",same(leftOld.filter(x=>!x.private).map(x=>x.definition),leftNow.filter(x=>!x.private).map(x=>x.definition)),5);
check("LEFT exactlytwo private proof changes",leftOld.filter((x,i)=>x.definition!==leftNow[i].definition).length===2,files.left_repair_inverse.pin);
check("LEFT reviewed but uncompiled",d.explicit_unresolved_source_prerequisite.status==="REVIEWED_TWO_NIL_BRANCH_REPAIR_UNCOMPILED"&&same(d.explicit_unresolved_source_prerequisite.selected_source,files.left.pin),files.left_repair_genuine.pin);
const accepted=JSON.parse(files.fouredge_actual_acceptance.text);
check("FourEdge actual source and object acceptance",same(accepted.source,files.fouredge_repair.pin)&&accepted.status==="ACCEPTED_EXACT_FIRST_MODULE_ONLY"&&same(accepted.proof.exit_codes,[0,0,0])&&accepted.proof.same_object&&accepted.endpoints.length===2,accepted.object);
check("no accepted map union",d.runtime_input_map===null&&d.runtime_input_admission===null&&d.accepted_object_union_created===false&&d.compile_plan===null,"LOGICAL PROVENANCE ONLY");
check("late profile genuine exact",JSON.parse(files.late_profile_genuine.text).status.includes("PASS"),files.late_profile_genuine.pin);
check("new source endpoints uncompiled",api.native_acceptance===null&&d.source_only===true&&api.runtime_input_map===null,"UNCOMPILED");
for(const c of v.early.bounded_scalar_checks)check("bounded early scalar "+c.name,c.pass&&c.counterexamples.length===0,{tested:c.tested,applicable:c.applicable});
check("bounded even second coefficient",v.even_margin.bounded_even_scalar.bad.length===0&&v.even_margin.bounded_even_scalar.applicable===8,v.even_margin.bounded_even_scalar);
check("same actual two outputs no residue identification",v.even_margin.no_independent_residue_witness_identification===true&&files.source.text.includes("actual_two_successors_impossible")&&files.source.text.includes("tr.high 9 10"),"actual scans");
check("width-four current and successor distinction",files.early_source.text.includes("j≤11")&&files.early_source.text.includes("tr.bits 5 12")&&files.phase11_source.text.includes("(hw : 4≤(R 0).length)"),[11,12]);
check("explicit full supplied interval",api.targets[2].public_types.every(x=>x.header.includes("(hn : 3≤n)")&&x.header.includes("hrun")&&x.header.includes("=18")&&x.header.includes("8=3")),api.targets[2].public_types.map(x=>x.name));
check("parity-free main does not assume parity",!api.targets[2].public_types[1].header.includes("n%2")&&api.targets[2].public_types[0].header.includes("n%2=0"),"split is in proof");
check("no new runtime or originals",Object.values(d.actions).every(x=>x===false),d.actions);
return{schema:"e8-margin-three-head-three-complete-static-checks-v1",status:"PASS_STATIC_SOURCE_API_DEPENDENCY_ONLY_UNCOMPILED",sources:api.targets.map(x=>x.source),pass_count:checks.length,fail_count:0,checks};
})
