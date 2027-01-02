function reviewCellFinal(I,A,P,H,authority){
 const C=[],eq=H.equal,t=(n,b)=>C.push({name:n,ok:!!b}),a=JSON.parse(A.raw),d=JSON.parse(I.declarations.raw),z=JSON.parse(I.types.raw),k=JSON.parse(I.SDK.raw),l=JSON.parse(I.closure.raw),b=JSON.parse(I.body_peer.raw);
 t("whole API identity",eq(H.textPin(A.raw),A.pin));
 t("complete primary subject",eq(P.subject,{module:I.module,source:I.source.pin,driver:I.driver.pin,API:A.pin}));
 t("complete source and driver",a.full_source_utf8===I.source.raw&&a.complete_public_type_driver.full_source_utf8===I.driver.raw);
 t("complete declaration and type arrays",eq(a.own_declarations,d.declarations)&&eq(a.public_types,z.types));
 t("complete ordered audits",eq(a.ordered_axiom_audits,z.ordered_axiom_audits)&&eq(a.source_axiom_commands,z.source_axiom_commands)&&eq(a.driver_axiom_commands,z.driver_axiom_commands));
 t("retained exact body peer",eq(b.subject.source,I.source.pin)&&eq(b.subject.driver,I.driver.pin)&&b.findings.length===0&&eq(a.distinct_peer.body,I.body_peer.pin));
 t("source-only state",a.status==="SOURCE_ONLY_COMPLETE_API_PENDING_DISTINCT_API_REVIEW_AND_NATIVE"&&a.native_invocations===0&&a.source_compiler_invocations===0&&a.imported_driver_invocations===0&&a.ref_mutations===0);
 t("literal historical peer field",a.distinct_peer.full_API===null);
 t("exact current233 authority",["providers","current","adoption","ratification"].every(x=>eq(I.authority[x],authority[x]))&&I.authority.actual_qualified_provider_count===233&&eq(a.current_authority,I.authority));
 t("no project qualification inferred",l.counts.actual_qualified_project_imports===0&&a.current_qualification.qualified.length===0&&a.current_qualification.own.status==="OWN_SOURCE_PENDING_NATIVE");
 for(const [i,r]of a.public_types.entries()){
  t("complete current source header "+i,eq(r.source,I.source.pin)&&I.source.raw.slice(r.source_start_utf16,r.source_end_utf16)===r.full_header&&eq(H.utf8(I.source.raw).slice(r.source_start_byte,r.source_end_byte),H.utf8(r.full_header))&&eq(H.textPin(r.full_header),r.header_identity));
  t("complete current driver type and audits "+i,I.driver.raw.slice(r.driver_example.start_utf16,r.driver_example.end_utf16)===r.driver_example.full_example_utf8&&r.driver_example.constant===r.qualified_name&&r.source_axiom_command.qualified_name===r.qualified_name&&r.driver_axiom_command.qualified_name===r.qualified_name);
 }
 t("exact SDK dimensions",eq(a.standard_library_contracts.pin,I.SDK.pin)&&k.contracts.length===20&&k.whole_sources.length===4&&k.generated_declaration_bindings.length===14);
 for(const o of k.whole_sources)t("whole SDK owner "+o.module,eq(H.textPin(o.full_source_utf8),o.source));
 for(const r of k.contracts){const o=k.whole_sources.find(o=>o.module===r.module);t("complete SDK declaration "+r.index,!!o&&eq(r.source,o.source)&&o.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration&&eq(H.textPin(r.full_declaration),r.declaration_identity)&&r.full_declaration.startsWith(r.full_header));}
 for(const g of k.generated_declaration_bindings){const r=k.contracts[g.contract_index];t("exact generated parent "+g.name,!!r&&r.qualified_name===g.parent&&r.module===g.module&&eq(r.source,g.source));}
 t("complete closure source owners",l.nodes.every(n=>eq(H.textPin(n.full_source_utf8),n.source)));
 t("exact closure and qualification",eq(P.closure,I.closure.pin)&&eq(a.dependency_closure.pin,I.closure.pin)&&eq(a.current_qualification.pin,I.qualification.pin));
 t("literal source authorship",a.authorship.Lean_source==="/root"&&a.authorship.API_packager==="/root/semantic_review"&&a.authorship.distinct_body_reviewer==="/root/frontier_audit"&&a.literal_reuse.local_donor_copies.length===0);
 if(I.parent){
  t("one exact pending parent",l.counts.reviewed_pending_project_imports===1&&l.nodes.length===2&&eq(l.topological_order,[I.parent.module,I.module]));
  t("complete three imported declarations",a.direct_defining_contracts.length===3&&a.direct_defining_contracts.every(r=>eq(r.source,I.parent.source.pin)&&eq(r.owner_API,I.parent.API.pin)&&!r.private&&I.parent.source.raw.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration));
  t("exact frozen pending parent tuple",eq(a.parents[0].source,I.parent.source.pin)&&eq(a.parents[0].driver,I.parent.driver.pin)&&eq(a.parents[0].API,I.parent.API.pin)&&eq(a.parents[0].closure,I.parent.closure.pin)&&a.parents[0].status==="PENDING_NATIVE");
 }else t("Std only",l.counts.reviewed_pending_project_imports===0&&l.nodes.length===1&&a.parents.length===0&&a.direct_defining_contracts.length===0&&eq(l.standard_edges,[{from:I.module,to:"Std",status:"STANDARD_LIBRARY_IMPORT"}]));
 return{schema:"P196_SATURATED_CELL_DISTINCT_FULL_API_JOIN_V1",subject:{module:I.module,source:I.source.pin,driver:I.driver.pin,API:A.pin},comparisons:C.length,checks:C,findings:C.filter(x=>!x.ok),execution:{source:0,type:0,native:0,graph:0,original_endpoints:0,refs:0}};
}
