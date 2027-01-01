function checkNineLongCapFinalBinding(d,H){
 const records=[];const ck=(topic,pass)=>records.push({index:records.length,topic,pass:!!pass});const eq=(a,b)=>H.equal(a,b);
 const a=d.API;
 ck("exact source and driver subject",eq(a.subject.source,d.source.pin)&&eq(a.subject.driver,d.driver.pin));
 ck("complete source literal",a.subject.full_source_utf8===d.source.raw);
 ck("complete driver literal",a.subject.full_driver_utf8===d.driver.raw&&a.complete_public_type_driver===d.driver.raw);
 ck("namespace exact",a.subject.module===d.module&&a.subject.namespace===d.module);
 ck("all own declarations exact",eq(a.own_declarations,d.declarations.declarations));
 ck("all full imported types exact",eq(a.public_types,d.types.types));
 ck("all qualified audit names exact",eq(a.ordered_axiom_audits,d.types.ordered_axiom_audits)&&a.ordered_axiom_audits.every(x=>x.startsWith(d.module+".")));
 ck("all source audit commands exact",eq(a.source_axiom_commands,d.types.ordered_axiom_audits.map(n=>"#print axioms "+n)));
 for(const [k,t,path] of [["complete_declarations","DECLARATIONS",["declarations"]],["used_defining_contracts","CONTRACTS",["contracts"]],["standard_library_contracts","SDK",["contracts"]],["dependency_closure","CLOSURE",["nodes"]]])ck("complete artifact locator "+k,eq(a[k],{document:d.pins[t],path}));
 for(const [k,t]of [["full_type_packet","TYPES"],["current_qualification","QUALIFICATION"],["whole_addition","ADDITION"],["literal_reuse","REUSE"],["source_packet","SOURCE_PACKET"],["WORK","WORK"]])ck("exact artifact pin "+k,eq(a[k],d.pins[t]));
 for(let i=0;i<d.contracts.contracts.length;i++){const c=d.contracts.contracts[i],r=a.direct_defining_contracts[i];ck("exact used contract locator "+c.qualified_name,r&&r.qualified_name===c.qualified_name&&r.module===c.module&&eq(r.source,c.source)&&eq(r.contract,{document:d.pins.CONTRACTS,path:["contracts",i]}));}
 ck("exact current authority",eq(a.current_authority,d.authority));
 ck("sixteen current-qualified parents",d.closure.nodes.filter(n=>n.qualification).length===16&&a.counts.qualified_parents===16&&a.counts.pending_parents===0);
 ck("single current direct parent",a.parents.length===1&&a.parents[0].module==="P196.OriginalMotifCarryCoefficient");
 const p=a.parents[0],q=d.closure.nodes.find(n=>n.module===p.module);
 ck("direct parent complete scope",eq(p.source,q.source)&&eq(p.object,q.object)&&eq(p.qualification,q.qualification)&&eq(p.API,q.qualification.complete_original_scope.source_API)&&eq(p.source_peer,q.qualification.complete_original_scope.source_peer));
 ck("full static evidence exact",eq(a.static_checks.checker,d.pins.CHECKER)&&eq(a.static_checks.input,d.pins.INPUTS)&&eq(a.static_checks.result,d.pins.CHECKS)&&a.static_checks.comparisons===d.staticChecks.comparisons&&d.staticChecks.findings.length===0);
 ck("retained distinct body review",eq(a.distinct_peer.review,d.pins.BODY_REVIEW)&&a.distinct_peer.comparisons===118&&d.bodyReview.findings.length===0);
 ck("source authorship retained",a.credit.source_author==="/root"&&a.credit.metadata_packager_and_distinct_reviewer==="/root/frontier_audit");
 ck("new source remains uncompiled",a.status==="SOURCE_ONLY_UNCOMPILED"&&a.native_invocations===0&&a.source_compiler_invocations===0&&a.imported_driver_invocations===0);
 ck("no executable or endpoint action",a.grid_evaluations===0&&a.original_endpoint_requests===0&&a.ref_mutations===0);
 ck("full declared counts",a.counts.declarations===30&&a.counts.private_declarations===26&&a.counts.full_public_types===4&&a.counts.axiom_audits===4&&a.counts.project_contracts===27&&a.counts.SDK_contracts===45);
 return{schema:"P196_NINE_LONG_CAP_FINAL_BINDING_CHECKS_V1",status:records.every(r=>r.pass)?"CLOSED":"FINDINGS",comparisons:records.length,records,findings:records.filter(r=>!r.pass)};
}
