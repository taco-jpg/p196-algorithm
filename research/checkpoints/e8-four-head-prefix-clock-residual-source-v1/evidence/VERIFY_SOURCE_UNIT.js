(function verifyJoint(input,G,P){
 const {source,composition_source,api,composition_api,dependencies:d,composition_dependencies:cd,providers,evidence,phase_steps,bounded}=input;
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),files={source,composition_source,...providers,...evidence};
 function check(name,ok,detail){checks.push({name,status:ok?"PASS":"FAIL",detail});if(!ok)throw Error(name);}
 for(const[role,f]of Object.entries(files))check("complete text identity "+role,eq(G.textPin(f.text),f.pin),f.pin);
 function span(x,file,label){check(label+" header",file.text.slice(x.start_utf16,x.type_end_utf16)===x.header&&eq(G.textPin(x.header),x.header_pin),x.header_pin);check(label+" definition",file.text.slice(x.start_utf16,x.end_utf16)===x.definition&&eq(G.textPin(x.definition),x.definition_pin),x.definition_pin);}
 for(const[s,a,label,count,publicCount]of[[source,api,"foundation",49,1],[composition_source,composition_api,"composition",5,3]]){
  const own=P.declarations(s.text);check(label+" exact declaration inventory",eq(own,a.declarations)&&own.length===count,own.map(x=>x.name));
  check(label+" source binding",eq(a.source,s.pin),s.pin);
  check(label+" exact imports",eq([...s.text.matchAll(/^import (.+)$/gm)].map(x=>x[1]),a.imports),a.imports);
  check(label+" exact options",eq([...s.text.matchAll(/^set_option .+$/gm)].map(x=>x[0]),a.options)&&a.options.length===4,a.options);
  const pub=own.filter(x=>!x.private&&x.kind==="theorem").map(x=>({name:a.namespace+"."+x.name,header:x.header,header_pin:x.header_pin}));
  check(label+" exact public types",eq(pub,a.public_types)&&pub.length===publicCount,pub.map(x=>x.name));
  check(label+" exact print order",eq([...s.text.matchAll(/^#print axioms (.+)$/gm)].map(x=>a.namespace+"."+x[1]),a.printed_endpoints)&&eq(pub.map(x=>x.name),a.printed_endpoints),a.printed_endpoints);
  check(label+" one namespace",s.text.match(/^namespace /gm).length===1&&s.text.trimEnd().endsWith("end "+a.namespace),a.namespace);
  check(label+" no bypass",!/(^|[^A-Za-z_])(sorry|admit|axiom|native_decide|unsafe)([^A-Za-z_]|$)/m.test(P.mask(s.text).replace(/^#print axioms .*$/gm,"")),"No proof bypass");
  for(const x of own)span(x,s,label+" own "+x.name);
  for(const x of a.complete_supplier_declarations){const f=files[x.role];check(label+" supplier complete source "+x.qualified_name,eq(f.pin,x.source),x.source);span(x,f,label+" supplier "+x.qualified_name);}
  for(const x of a.private_aliases){check(label+" own macro "+x.name,s.text.slice(x.start_utf16,x.end_utf16)===x.definition&&eq(G.textPin(x.definition),x.definition_pin),x.definition_pin);check(label+" private macro target "+x.name,x.supplier.private&&x.definition.includes("`"+x.supplier.qualified_name),x.supplier.qualified_name);span(x.supplier,files[x.supplier.role],label+" alias target "+x.name);}
  for(const x of a.imported_aliases){const f=Object.values(files).find(f=>eq(f.pin,x.source));check(label+" imported macro "+x.name,!!f&&f.text.slice(x.start_utf16,x.end_utf16)===x.definition&&eq(G.textPin(x.definition),x.definition_pin),x.definition_pin);span(x.supplier,files[x.supplier.role],label+" imported target "+x.name);}
 }
 const oldD=JSON.parse(evidence.foundation_dependencies.text),oldCD=JSON.parse(evidence.four_heads_dependencies.text),crop=JSON.parse(evidence.crop_acceptance.text);
 check("foundation exact100 original record count",Object.keys(d.original622_records).length===100&&d.original_count===100,100);
 for(const[m,r]of Object.entries(d.original622_records))check("foundation unchanged complete original "+m,eq(r,oldD.original622_records[m]),r.source_sha256);
 check("foundation exact accepted Crop record",eq(d.accepted_crop,oldD.accepted_crop),d.accepted_crop.source);
 check("actual Crop acceptance source/object",eq(crop.source,d.accepted_crop.source)&&eq(crop.object,d.accepted_crop.object)&&crop.status==="LEAN_VERIFIED_FIVE_CONDITIONAL_CROP_CLOCK_ENDPOINTS",crop.status);
 check("foundation101 accepted and zero pending",d.accepted_dependency_count===101&&d.pending_provider_count===0&&d.logical_order.length===102&&d.logical_count===102,102);
 const pos=Object.fromEntries(d.logical_order.map((m,i)=>[m,i]));
 const drecs={...d.original622_records,[d.logical_order.at(-2)]:d.accepted_crop.complete_record,[d.target.module]:{imports:api.imports}};
 for(const[m,r]of Object.entries(drecs))for(const child of r.imports){if(d.toolchain_imports.includes(child))continue;check("foundation dependency "+m+" -> "+child,pos[child]!==undefined&&pos[child]<pos[m],{from:pos[m],to:pos[child]});}
 check("composition exact102 original records",Object.keys(cd.original622_records).length===102&&cd.original622_count===102,102);
 for(const[m,r]of Object.entries(cd.original622_records))check("composition unchanged complete original "+m,eq(r,oldCD.original622_records[m]),r.source_sha256);
 check("composition exact138 logical nodes",Object.keys(cd.logical_modules).length===138&&cd.logical_order.length===138&&new Set(cd.logical_order).size===138,138);
 check("composition28 pending provider descriptors",cd.pending_suppliers.length===28&&cd.pending_provider_count===28,28);
 const cp=Object.fromEntries(cd.logical_order.map((m,i)=>[m,i]));
 for(const[m,r]of Object.entries(cd.logical_modules))for(const child of r.imports){if(cd.toolchain_imports.includes(child))continue;check("composition dependency "+m+" -> "+child,cp[child]!==undefined&&cp[child]<cp[m],{from:cp[m],to:cp[child]});}
 for(const r of cd.pending_suppliers){const f=Object.values(files).find(f=>eq(f.pin,r.source));check("complete pending provider "+r.module,!!f,r.source);check("pending source exact imports "+r.module,eq([...f.text.matchAll(/^import (.+)$/gm)].map(x=>x[1]),r.imports),r.imports);}
 for(const key of["separate_native9","separate_crop","separate_core","separate_profile","separate_phase8"])check("separate accepted history unchanged "+key,eq(cd[key],oldCD[key]),key);
 check("reviewed FourEdge API repair exact",eq(cd.selected_fouredge_repair,oldCD.selected_fouredge_repair)&&eq(cd.source_interface_compatibility,oldCD.source_interface_compatibility),cd.selected_fouredge_repair);
 check("no runtime map union",d.runtime_input_map===null&&cd.runtime_input_map===null&&d.accepted_object_union_created===false&&cd.accepted_object_union_created===false,"No merged accepted map");
 check("foundation exact SAME-row current cell bounds",source.text.includes("(hw : 4≤(R 0).length)")&&source.text.includes("j≤11")&&source.text.includes("j (by rw [length]; omega)"),"Current cells 8..11; scan through12");
 check("foundation trace low ports exact",source.text.includes("L u 8=u%2")&&source.text.includes("A u 7=0"),"Bulk overwritten inlets");
 const sd=P.declarations(source.text),steps=phase_steps.records.flatMap(x=>x.steps);
 check("39 complete bounded row steps",steps.length===39&&sd.filter(x=>x.name.startsWith("step_")).length===39,39);
 for(const s of steps){const own=sd.find(x=>x.name===s.name);check("row-step exact header "+s.name,own&&eq(own.header_pin,s.header_pin),s.header_pin);}
 check("seven complete clock chains",phase_steps.records.length===7&&sd.filter(x=>/^prefix_.*_port_zero$/.test(x.name)).length===7,phase_steps.records.map(x=>[x.a,x.b,x.stop]));
 check("bounded new arithmetic checks pass",bounded.failures.length===0&&bounded.row_checks.length===39&&bounded.checked_row_assignments===126&&bounded.fiber_domain_size===128,bounded.status);
 for(const row of bounded.row_checks)check("bounded equations "+row.name,row.status==="PASS",row.checked_assignments);
 for(const fiber of bounded.fibers)check("bounded correlated fiber "+[fiber.v,fiber.t,fiber.d].join("/"),fiber.status==="PASS",{a:fiber.a,b:fiber.b,d:fiber.d});
 check("composition exact anchor and interval",composition_source.text.includes("(hanchor : 2+n+3=(R 0).length)")&&composition_source.text.includes("(hrun : ∀ i, i<n → cell (fullRow k R 8) (8+2+i)=18)"),"Same actual supplied interval");
 check("actual first profile lift retained",composition_source.text.includes("have sync : H 6 10=L 6 11 := lifted.1")&&composition_source.text.includes("have cformula : A 6 10=d+9*H 6 10"),"No existential unbound residue");
 check("same phase7 shifted scan12 retained",composition_source.text.includes("have h712 : H 7 12=0")&&composition_source.text.includes("existingResidualSevenCell k R hk h 11"),"Raw11 -> target10 after crop1");
 check("third supplied18 used for second-not18",composition_source.text.includes("run10 run11 run12")&&composition_source.text.includes("existingResidualSecondNotEighteen"),"No dropped physical hypothesis");
 check("remaining profile explicit",composition_api.scope.remaining_prefix[0]===5&&composition_api.scope.remaining_prefix[1]===14&&composition_api.scope.remaining_parity===1,"Necessary profile only");
 check("no source acceptance or occurrence claim",api.native_acceptance===null&&composition_api.native_acceptance===null&&composition_api.scope.interval_occurrence===false&&composition_api.scope.realization===false,"UNCOMPILED");
 return{schema:"e8-seven-prefix-clock-joint-author-static-checks-v1",status:"PASS_SOURCE_API_DEPENDENCY_AND_BOUNDED_EQUATION_CHECKS_ONLY_UNCOMPILED",pass_count:checks.length,fail_count:0,checks,compiler_invoked:false,original_acquired:false,binary_read:false,ref_written:false};
})
