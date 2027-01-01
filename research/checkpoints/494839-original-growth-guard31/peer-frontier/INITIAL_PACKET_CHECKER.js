function checkGrowthPacket(i,H){
 const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass});const eq=(a,b)=>H.canonical(a)===H.canonical(b),id=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const a=i.api,o=i.old,c=i.closure,t=i.types,s=i.source.raw,d=i.driver.raw;
 ck("current API source",eq(id(a.subject.source),id(i.source.pin))&&a.subject.full_source===s);ck("current API unchanged driver",eq(id(a.subject.driver),id(i.driver.pin))&&a.complete_public_type_driver.full_source===d);
 ck("15 declarations/13 types/11 audits",a.counts.complete_declarations===15&&a.counts.public_types===13&&a.counts.source_audits===11&&a.counts.driver_audits===11);
 ck("exact inherited 41-contract reference",a.direct_defining_contracts.contract_count===41&&eq(id(a.direct_defining_contracts.inherited_complete_API),id(i.old_file.pin))&&eq(a.direct_defining_contracts.path,["direct_defining_contracts"]));
 ck("exact current closure reference",eq(id(a.complete_source_closure.document),id(i.closure_file.pin)));
 ck("exact current type reference",eq(id(a.full_type_packet),id(i.types_file.pin)));
 ck("exact whole inverse reference",eq(id(a.complete_inverse),id(i.inverse_file.pin)));
 ck("source-only qualification",a.execution.lean===0||a.execution.native===0||a.status.includes("SOURCE"));
 for(let j=0;j<a.own_declarations.length;j++){
  const r=a.own_declarations[j],p=o.own_declarations[j];
  ck(r.name+" current source pin",eq(id(r.source),id(i.source.pin)));
  ck(r.name+" exact extent",s.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ck(r.name+" full unchanged header/type",r.name===p.name&&r.full_header===p.full_header&&r.full_type===p.full_type);
  ck(r.name+" header/declaration hashes",eq(H.textPin(r.full_header),id(r.header_identity))&&eq(H.textPin(r.full_declaration),id(r.declaration_identity)));
  if(r.name!=="center_length")ck(r.name+" literal other body",r.full_declaration===p.full_declaration);
 }
 ck("type packet source/driver",eq(id(t.source),id(i.source.pin))&&eq(id(t.driver),id(i.driver.pin)));
 ck("complete thirteen-type packet",t.public_type_count===13&&t.types.length===13);
 ck("API/type packet literal examples",eq(t.types,a.complete_public_type_driver.types));
 for(let j=0;j<t.types.length;j++){const r=t.types[j],p=o.complete_public_type_driver.types[j],decl=a.own_declarations.find(x=>x.qualified_name===r.name);
  ck(r.name+" literal full imported type",r.full_type===p.full_type&&r.imported_example===p.imported_example);
  ck(r.name+" source/header extent",r.source_start_utf16===decl.source_start_utf16&&r.source_end_utf16===decl.source_end_utf16&&r.full_header===decl.full_header);
  ck(r.name+" imported driver exact span",d.slice(r.driver_start_utf16,r.driver_end_utf16)===r.imported_example);
 }
 ck("literal public type order",eq(a.public_type_order,o.public_type_order));ck("literal eleven qualified audits",eq(a.ordered_audits,o.ordered_audits)&&eq(a.ordered_audits,t.ordered_audits));
 ck("45 modules/44 qualified parents",c.modules.length===45&&c.selected_qualified_parent_count===44&&c.current_provider_count===49);
 ck("unique closure/topological lists",new Set(c.modules.map(r=>r.module)).size===45&&new Set(c.topological_order).size===45);
 ck("full topo labels",eq([...c.modules.map(r=>r.module)].sort(),[...c.topological_order].sort()));
 const roots=c.modules.filter(r=>r.module===a.subject.module);ck("one fresh subject/root",roots.length===1&&roots[0].source.git_blob===i.source.pin.git_blob&&!roots[0].object);
 const all=new Map(i.graph.providers.map(r=>[r.module,r]));
 for(const r of i.adoption.source_and_type_admissions){const q=i.graph.selected.find(x=>x.module===r.module);all.set(r.module,{...r,imports:q.imports});}
 for(const r of c.modules.filter(x=>x.module!==a.subject.module)){const p=all.get(r.module);
  ck(r.module+" original authority exists",!!p);
  ck(r.module+" exact qualified source/object",!!p&&eq(id(r.source),id(p.source))&&eq(id(r.object),id(p.object)));
  ck(r.module+" literal imports",!!p&&eq(r.imports,p.imports));
  ck(r.module+" qualified scope retained",r.status==="ACTUAL_ORIGINAL_QUALIFICATION_PRESERVED");
 }
 for(const r of c.modules){for(const dep of r.imports.filter(x=>x.startsWith("P196.")))ck(r.module+" topological edge "+dep,c.topological_order.indexOf(dep)>=0&&c.topological_order.indexOf(dep)<c.topological_order.indexOf(r.module));}
 ck("no artifact-only Guards inclusion",!c.modules.some(r=>r.module==="P196.CarrySwitchAffineStockGuards"));
 ck("actual30 reference",eq(id(c.actual30_adoption),id(i.adoption_file.pin))&&eq(id(a.measured_original30.adoption),id(i.adoption_file.pin)));
 ck("exact measured original stdout/receipt",eq(id(a.measured_original30.stdout),id(i.stdout.pin))&&eq(id(a.measured_original30.receipt),id(i.receipt.pin)));
 ck("rejected source retained",eq(id(a.measured_original30.rejected_source),id(i.parent_source.pin)));
 ck("9 publication placements plus type packet",i.readback.length===10);
 for(const r of i.readback){ck(r.path+" full readback",!!r.pin&&!r.error);if(r.expected.bytes!==undefined)ck(r.path+" bytes/hash",eq(id(r.pin),id(r.expected)));}
 ck("author126 checks bound",i.author_checks.comparisons===126&&i.author_checks.findings.length===0);
 ck("handoff exact current source/API/driver",eq(id(i.handoff.source),id(i.source.pin))&&eq(id(i.handoff.api),id(i.api_file.pin))&&eq(id(i.handoff.driver),id(i.driver.pin)));
 return {schema:"P196_GROWTH_GUARD31_API_CLOSURE_PEER_CHECKS_V1",comparisons:checks.length,findings:checks.filter(r=>!r.pass),checks,execution:{source:0,provider:0,driver:0,original_endpoint:0,ref:0}};
}