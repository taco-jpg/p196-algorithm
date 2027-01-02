function checkLiftDriverAuditCompanion(I,H){
 const checks=[],ck=(name,ok)=>checks.push({name,ok:ok===true}),eq=H.equal;
 for(const[k,w]of Object.entries(I.documents))ck("whole_document."+k,eq(H.textPin(w.raw),w.pin));
 const get=k=>JSON.parse(I.documents[k].raw),old=get("old_API"),nw=get("current_API_core"),ot=get("old_TYPES"),nt=get("current_TYPES"),inv=get("driver_inverse"),peer=get("retained_peer"),od=I.documents.old_driver.raw,nd=I.documents.current_driver.raw;
 const prefix=old.subject.namespace+".";
 ck("exact_fourteen_prefixes",od.replace(/^#print axioms (\S+)$/gm,(_,n)=>"#print axioms "+prefix+n)===nd);
 ck("fourteen_audits",(od.match(/^#print axioms /gm)||[]).length===14&&(nd.match(/^#print axioms /gm)||[]).length===14);
 ck("whole_source_literal",nw.subject.full_source_utf8===old.subject.full_source_utf8&&eq(nw.subject.source,old.subject.source));
 ck("driver_current_identity",eq(nw.subject.driver,I.documents.current_driver.pin)&&nw.subject.full_driver_utf8===nd&&eq(nw.complete_public_type_driver.source,I.documents.current_driver.pin)&&nw.complete_public_type_driver.full_driver_utf8===nd);
 ck("driver_inverse_whole_before_after",inv.full_before_utf8===od&&inv.full_after_utf8===nd&&eq(inv.before,I.documents.old_driver.pin)&&eq(inv.after,I.documents.current_driver.pin));
 ck("inverse_fourteen",inv.edits.length===14);
 let rebuilt=od;for(const e of inv.edits){ck("one_old_audit."+e.name,rebuilt.split(e.before).length===2);rebuilt=rebuilt.replace(e.before,e.after);}ck("whole_forward",rebuilt===nd);
 let back=nd;for(const e of [...inv.edits].reverse())back=back.replace(e.after,e.before);ck("whole_reverse",back===od);
 const normalize=r=>{const t={...r};delete t.driver_start_utf16;delete t.driver_end_utf16;delete t.driver_presentation;return t;};
 ck("types_count",nt.types.length===14&&ot.types.length===14);
 for(let i=0;i<14;i++){const x=nt.types[i],y=ot.types[i];ck("full_type_literal."+i,eq(normalize(x),normalize(y)));ck("complete_example_literal."+i,nd.slice(x.driver_start_utf16,x.driver_end_utf16)===y.complete_imported_example);ck("driver_audit_literal_name."+i,nt.driver_axiom_commands[i]==="#print axioms "+x.qualified_name);ck("source_type_extent_literal."+i,old.subject.full_source_utf8.slice(x.source_start_utf16,x.source_end_utf16)===x.complete_source_type);}
 ck("all_driver_commands_match",eq(nd.split("\n").filter(x=>x.startsWith("#print axioms ")),nt.driver_axiom_commands));
 ck("driver_no_other_difference",od.replace(/^#print axioms .*\n/gm,"")===nd.replace(/^#print axioms .*\n/gm,""));
 ck("type_packet_current_subject",eq(nt.subject.driver,I.documents.current_driver.pin)&&nt.full_driver_utf8===nd);
 ck("API_types_current",eq(nw.public_types,nt.types)&&eq(nw.full_type_packet,I.documents.current_TYPES.pin)&&eq(nw.driver_axiom_commands,nt.driver_axiom_commands));
 ck("source_audits_literal",eq(nw.source_axiom_commands,old.source_axiom_commands)&&eq(nt.source_axiom_commands,ot.source_axiom_commands));
 ck("ordered_audits_literal",eq(nw.ordered_axiom_audits,old.ordered_axiom_audits)&&eq(nt.ordered_axiom_audits,ot.ordered_axiom_audits));
 for(const k of ["complete_declarations","own_declarations","used_defining_contracts","direct_defining_contracts","standard_library_contracts","dependency_closure","current_authority","current_qualification","parents","direct_parents","whole_addition","literal_reuse","source_packet","WORK","mathematical_scope","proof_interfaces","open_obligations"])ck("retained_full_API."+k,eq(nw[k],old[k]));
 const cnt={...nw.counts};cnt.driver_bytes=old.counts.driver_bytes;ck("all_other_counts_literal",eq(cnt,old.counts));
 ck("retained_peer_source_driver_API",eq(peer.subject.source,old.subject.source)&&eq(peer.subject.driver,I.documents.old_driver.pin)&&eq(peer.subject.API,I.documents.old_API.pin));
 ck("retained_full_peer_closed",peer.status==="CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"&&peer.findings.length===0);
 for(const k of ["native_invocations","source_compiler_invocations","imported_driver_invocations","grid_evaluations","original_endpoint_requests","ref_mutations"])ck("no_execution."+k,nw[k]===0&&old[k]===0);
 return{schema:"P196_LIFT_DRIVER_AUDIT_COMPANION_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),scope:"Pure exact driver/API/type/provenance delta checks; original mathematical review retained. No compiler or actual helper call."};
}
