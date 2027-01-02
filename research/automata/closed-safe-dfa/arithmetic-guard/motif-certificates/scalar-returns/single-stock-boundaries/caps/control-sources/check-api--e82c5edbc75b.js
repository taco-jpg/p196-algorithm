function checkOriginalMotifScalarSingleStockCapsAPI(A,I,H) {
 const c=[];const ck=(name,ok)=>c.push({name,ok:!!ok}),eq=H.equal,P=I.document_pins,D=I.documents;
 ck("API source pin",eq(A.subject.source,I.subject.source));ck("API driver pin",eq(A.subject.driver,I.subject.driver));
 ck("API full source",A.subject.full_source_utf8===I.source);ck("API full driver",A.subject.full_driver_utf8===I.driver);
 ck("declaration document",eq(A.complete_declarations.document,P.DECLARATIONS));ck("all eight declarations",eq(A.own_declarations,D.DECLARATIONS.declarations));
 ck("full type document",eq(A.full_type_packet,P.TYPES));ck("all complete public type records",eq(A.public_types,D.TYPES.types));
 ck("complete driver bytes",A.complete_public_type_driver.full_driver_utf8===I.driver);ck("complete driver source",eq(A.complete_public_type_driver.source,I.subject.driver));
 ck("complete driver type records",eq(A.complete_public_type_driver.types,D.TYPES.types));ck("ordered audits",eq(A.ordered_axiom_audits,D.TYPES.ordered_axiom_audits));
 ck("source audit commands",eq(A.source_axiom_commands,D.TYPES.source_axiom_commands));ck("contract document",eq(A.used_defining_contracts.document,P.CONTRACTS));
 ck("all exact direct contracts",eq(A.direct_defining_contracts,D.CONTRACTS.contracts));ck("SDK document",eq(A.standard_library_contracts.document,P.SDK));
 ck("whole closure",eq(A.dependency_closure,P.CLOSURE));ck("authority literal",eq(A.current_authority,I.authority));
 ck("qualified row document",eq(A.current_qualification,P.QUALIFICATION));ck("reviewed pending parents literal",eq(A.parents,I.parents.map(p=>p.binding)));
 ck("header projection document",eq(A.public_header_presentation.document,P.HEADER_PROJECTION));
 ck("complete let header presentations",eq(A.public_header_presentation.presentations,D.HEADER_PROJECTION.presentations));
 ck("native type gate unchanged",A.public_header_presentation.native_gate_changed===false);
 ck("whole source addition",eq(A.whole_addition,P.ADDITION));ck("public reuse",eq(A.literal_reuse,P.REUSE));
 ck("work",eq(A.WORK,P.WORK));ck("source packet",eq(A.source_packet,P.SOURCE_PACKET));
 ck("source-only current state",A.status==="SOURCE_ONLY_UNCOMPILED"&&A.native_invocations===0&&A.source_compiler_invocations===0&&A.imported_driver_invocations===0);
 ck("counts",A.counts.declarations===8&&A.counts.full_public_types===2&&A.counts.axiom_audits===2&&A.counts.qualified_parents===41&&A.counts.pending_parents===3);
 for(const t of A.public_types){
  const end=I.source.indexOf(" := by\n",t.source_start_utf16);
  ck(t.name+" final proof delimiter complete type",end===t.source_end_utf16&&I.source.slice(t.source_start_utf16,end)===t.complete_source_type);
  ck(t.name+" exact imported complete let-type",H.typeFromHeader(t.complete_source_type)===t.complete_imported_type);
 }
 return {schema:"P196_FINAL_API_JOIN_CHECKS_V1",status:"STATIC_ONLY_NO_LEAN_EXECUTION",subject:{module:A.subject.module,source:A.subject.source,driver:A.subject.driver},comparisons:c.length,checks:c,findings:c.filter(x=>!x.ok)};
}