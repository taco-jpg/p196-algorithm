
function buildAPI47(c){
 const d=Object.fromEntries(Object.entries(c.docs).map(([k,w])=>[k,JSON.parse(w.raw)])),a=JSON.parse(c.old_API.raw),audit=s=>[...s.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)/gm)].map(x=>x[1]),qual=n=>n.includes(".")?n:c.module+"."+n;
 Object.assign(a,{schema:"P196_NATIVE47_MEASURED_REPAIR_FULL_API_V1",status:"SOURCE_ONLY_UNCOMPILED_MEASURED_REPAIR",subject:{module:c.module,source:c.source.pin,driver:c.driver.pin},module:c.module,namespace:c.module,source:c.source.pin,driver:c.driver.pin,full_source_utf8:c.source.raw,
 complete_declarations:c.docs.DECLARATIONS.pin,own_declarations:d.DECLARATIONS.declarations,public_types:d.TYPES.types,full_type_packet:c.docs.TYPES.pin,complete_public_type_driver:{source:c.driver.pin,full_driver_utf8:c.driver.raw,types:d.TYPES.types},ordered_axiom_audits:audit(c.source.raw).map(qual),source_axiom_commands:audit(c.source.raw),driver_axiom_commands:audit(c.driver.raw),
 used_defining_contracts:{document:c.docs.CONTRACTS.pin,path:["contracts"]},direct_defining_contracts:d.CONTRACTS.contracts,standard_library_contracts:{document:c.docs.SDK.pin,release:d.SDK.release,counts:d.SDK.counts,complete_contracts:d.SDK.contracts,generated_declaration_bindings:d.SDK.generated_declaration_bindings},
 dependency_closure:c.docs.CLOSURE.pin,current_authority:d.CLOSURE.current_authority,current_qualification:c.docs.QUALIFICATION.pin,parents:d.CLOSURE.reviewed_pending_parents,direct_parents:d.CLOSURE.nodes.filter(n=>d.CLOSURE.nodes.at(-1).imports.includes(n.module)).map(n=>({module:n.module,source:n.source,status:n.status,qualification:n.qualification})),
 whole_addition:c.docs.ADDITION.pin,literal_reuse:{document:c.docs.REUSE.pin,donors:d.REUSE.donors},source_packet:c.docs.ADDITION.pin,WORK:c.docs.WORK.pin,authorship:d.WORK.authorship,
 open_obligations:["Fresh repaired source and unchanged complete imported driver await Lean verification.","Actual229 is the current authority; Root-reported Native47 passes remain pending adoption."],
 counts:{declarations:d.DECLARATIONS.declarations.length,private_declarations:d.DECLARATIONS.declarations.filter(x=>x.private).length,full_types:d.TYPES.types.length,source_audits:audit(c.source.raw).length,driver_audits:audit(c.driver.raw).length,project_contracts:d.CONTRACTS.contracts.length,SDK_contracts:d.SDK.contracts.length,qualified_suppliers:d.CLOSURE.counts.qualified,pending_suppliers:d.CLOSURE.counts.pending,literal_private_donors:d.REUSE.donors.length},
 static_checks:{checker:c.checker.pin,entry:"checkMeasuredNative47Repair(I,H)",helper:c.helper.pin,input:c.input,input_parts:c.parts.pin,checks:c.checks.pin,comparisons:c.comparisons,findings:[],scope:"Pure exact source/type/SDK/closure/current229 and immutable original diagnostic checks; no Lean execution."},
 distinct_peer:{status:"CURRENT_REPAIR_FULL_PEER_PENDING",retained_whole_review:c.old_peer.pin,current_body_peer:c.body_peer||null},
 history:{retained_API:c.old_API.pin,actual_rejected_source:c.old_source.pin,unchanged_driver:c.driver.pin,source_inverse:c.inverse.pin,measured_diagnostic:c.diagnostic.pin,original_failure:c.docs.MEASURED_EVIDENCE.pin,complete_component_history:c.docs.HISTORY.pin,author_checker_history:c.checker_history.pin,repair_kind:"MEASURED_NATIVE47_PROOF_REPAIR"},
 native_invocations:0,source_compiler_invocations:0,imported_driver_invocations:0,grid_evaluations:0,original_endpoint_requests:0,ref_mutations:0,findings:[]});
 return a;
}
function joinAPI47(a,c,H){
 const expected=buildAPI47(c),checks=Object.keys(expected).map(k=>({name:"complete_API_field."+k,pass:H.equal(a[k],expected[k])})),findings=checks.filter(x=>!x.pass);
 return{schema:"P196_NATIVE47_FINAL_API_JOIN_V1",status:findings.length?"FINDINGS":"PASS",subject:a.subject,comparisons:checks.length,findings,checks,native_invocations:0};
}
