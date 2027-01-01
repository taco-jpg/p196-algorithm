function checkLineagePacket(i,H){
 const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass});const eq=(a,b)=>H.canonical(a)===H.canonical(b),id=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const a=i.api,o=i.old,t=i.target,c=i.closure,q=i.authority;
 ck("declaration carrier literal",eq(i.declarations.declarations,a.own_declarations)&&eq(id(i.declarations.source),id(i.source.pin)));
 ck("public type carrier literal",eq(i.public_types.public_types,a.public_types)&&eq(i.public_types.ordered_audits,a.ordered_audits));
 ck("contract carrier literal",eq(i.contracts,a.direct_defining_contracts));ck("closure carrier literal",eq(c,a.complete_source_closure));
 ck("target current source/driver/API",eq(id(t.source),id(i.source.pin))&&eq(id(t.driver),id(i.driver.pin))&&eq(id(t.API),id(i.api_file.pin)));
 ck("target full source/driver",t.source_utf8===i.source.raw&&t.driver_utf8===i.driver.raw);
 ck("target exact declaration locator",eq(id(t.complete_declarations.document),id(i.api_file.pin))&&eq(t.complete_declarations.path,["own_declarations"]));
 ck("target exact fifteen-type locator",eq(id(t.public_types.document),id(i.api_file.pin))&&eq(t.public_types.path,["public_types"])&&t.public_type_count===15);
 ck("target eleven ordered audits",eq(t.ordered_audits,a.ordered_audits)&&t.ordered_audit_count===11);
 ck("target inverse/closure/authority refs",eq(id(t.inverse),id(i.inverse.pin))&&eq(id(t.closure),id(i.closure_file.pin))&&eq(id(t.actual_qualification),id(i.authority_file.pin)));
 ck("77 complete contracts retained",a.direct_defining_contracts.contracts.length===77);
 const byModule=new Map(c.modules.map(r=>[r.module,r]));
 for(let j=0;j<a.direct_defining_contracts.contracts.length;j++){const r=a.direct_defining_contracts.contracts[j],p=o.direct_defining_contracts.contracts[j],owner=byModule.get(r.module);
  ck(r.qualified_name+" exact prior header/body",r.qualified_name===p.qualified_name&&r.full_header===p.full_header&&r.full_declaration===p.full_declaration);
  ck(r.qualified_name+" complete header/declaration identities",eq(H.textPin(r.full_header),id(r.header_identity))&&eq(H.textPin(r.full_declaration),id(r.declaration_identity)));
  ck(r.qualified_name+" current owner in qualified closure",!!owner&&eq(id(r.source),id(owner.source)));
  if(r.source.git_blob===i.accepted.pin.git_blob)ck(r.qualified_name+" exact admitted parent extent",i.accepted.raw.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
 }
 ck("45 modules/44 actual original providers",c.modules.length===45&&c.counts.qualified_original_objects===44&&c.counts.own_fresh_source===1);
 ck("unique module and topological order",new Set(c.modules.map(r=>r.module)).size===45&&new Set(c.topological_order).size===45);
 ck("complete topological labels",eq([...c.modules.map(r=>r.module)].sort(),[...c.topological_order].sort()));
 const all=new Map(i.graph.providers.map(r=>[r.module,r]));for(const r of i.adoption.source_and_type_admissions){const p=i.graph.selected.find(x=>x.module===r.module);all.set(r.module,{...r,imports:p.imports});}
 let qualified=0;for(const r of c.modules){if(r.module===a.subject.module){ck("root source-only no object",r.source.git_blob===i.source.pin.git_blob&&r.object===null&&r.status==="FRESH_MEASURED_GUARD30_REPAIR_SOURCE_ONLY");continue;}
  const p=all.get(r.module);qualified++;ck(r.module+" exact original source/object",!!p&&eq(id(r.source),id(p.source))&&eq(id(r.object),id(p.object)));
  ck(r.module+" literal import set",!!p&&eq(r.imports,p.imports));const oldScope=o.complete_source_closure.modules.find(z=>z.module===r.module);const newlyAdmitted=i.adoption.source_and_type_admissions.some(z=>z.module===r.module);ck(r.module+" original scope retained",newlyAdmitted?r.status==="ACTUAL_GUARD30_SOURCE_AND_EXACT_IMPORTED_TYPES_PASS":r.status===oldScope.status);
 }
 ck("44 exact qualified providers",qualified===44);
 for(const r of c.modules)for(const dep of r.imports.filter(x=>x.startsWith("P196.")))ck(r.module+" earlier imported module "+dep,c.topological_order.indexOf(dep)>=0&&c.topological_order.indexOf(dep)<c.topological_order.indexOf(r.module));
 ck("authority original30 bound",eq(id(q.adoption),id(i.adoption_file.pin))&&eq(id(a.current_authority.guard30_adoption),id(i.adoption_file.pin)));
 ck("authority exact two admitted parent rows",eq(q.accepted_direct_parent_rows,i.adoption.source_and_type_admissions));
 ck("authority exact rejected subject row",eq(q.original_rejected_subject,i.adoption.rejected_sources.find(r=>r.module===a.subject.module)));
 ck("authority fresh source and scope",eq(id(q.fresh_source),id(i.source.pin))&&q.fresh_status==="SOURCE_ONLY_UNCOMPILED"&&q.new_source_provider_type_executions===0&&q.prior_47_provider_scopes_unchanged);
 ck("current49 pool and44 cone",q.current_available_provider_count===49&&q.exact_subject_closure_objects===44);
 ck("API standard Int document",eq(id(a.standard_library_dependencies),id(i.standard_file.pin)));
 ck("historical whole source peer retained",i.prior_peer.status==="CLOSED_SOURCE_ONLY_UNCHANGED"&&i.prior_peer.subject.source.git_blob==="88f9d6a5d45a4beba81e1ff46380cb8cc68f4b2f");
 ck("prior b709 adapter delta retained",i.prior_delta.subjects.some(r=>JSON.stringify(r).includes(i.parent.pin.git_blob)));
 ck("21 publication placements",i.readback.length===21&&new Set(i.readback.map(r=>r.path)).size===21);
 for(const r of i.readback){ck(r.path+" complete readback",!!r.pin&&!r.error);ck(r.path+" full identity",!!r.pin&&eq(id(r.pin),id(r.expected)));}
 ck("author589/0 bound",i.author_checks.comparisons===589&&i.author_checks.findings.length===0);
 ck("index current subject/API/inverse",eq(id(i.index.api),id(i.api_file.pin))&&eq(id(i.index.whole_inverse),id(i.inverse.pin)));
 ck("handoff source/driver exact",eq(id(i.handoff.source),id(i.source.pin))&&eq(id(i.handoff.driver),id(i.driver.pin)));
 return {schema:"P196_STOCK_LINEAGE_GUARD31_API_CLOSURE_DELIVERY_PEER_CHECKS_V1",comparisons:checks.length,findings:checks.filter(r=>!r.pass),checks,execution:{source:0,provider:0,driver:0,observer:0,native:0,original_endpoint:0,ref:0}};
}